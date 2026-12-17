import * as vscode from 'vscode';
import { CloseAction, ErrorAction, LanguageClient, RevealOutputChannelOn } from 'vscode-languageclient/node';
import { registerPreviews } from './preview';

// Missing binaries and older installations should leave TextMate usable.
class AirRClient extends LanguageClient {
    override error(message: string, data?: unknown) {
        super.error(message, data, false);
    }
}

let client: AirRClient | undefined;
let pending = Promise.resolve();

async function toggleInlayHints() {
    const doc = vscode.window.activeTextEditor?.document;
    if (doc?.languageId !== 'airr' || !vscode.workspace.isTrusted) return;
    const target = vscode.workspace.workspaceFolders || vscode.workspace.workspaceFile
        ? vscode.ConfigurationTarget.Workspace : vscode.ConfigurationTarget.Global;
    const hints = vscode.workspace.getConfiguration('airr.inlayHints');
    const editor = vscode.workspace.getConfiguration('editor', doc);
    const mode = editor.get<string>('inlayHints.enabled', 'on');
    const hidden = mode === 'off' || mode === 'offUnlessPressed';
    const enabled = hints.get('enabled', true);
    const hasKinds = hints.get('types', true) || hints.get('parameters', true);
    const show = hidden || !enabled || !hasKinds;

    if (!hasKinds) {
        const kind = await vscode.window.showQuickPick([
            { label: 'Types', key: 'types' },
            { label: 'Parameter names', key: 'parameters' }
        ], { placeHolder: 'Both AirR hint kinds are disabled. Choose one to show.' });
        if (!kind) return;
        await hints.update(kind.key, true, target);
    }
    if (hidden) {
        // VS Code does not request hints when the editor hides them. Override
        // only [airr], including a folder override in a multi-root workspace.
        const folder = editor.inspect('inlayHints.enabled')?.workspaceFolderLanguageValue;
        await editor.update('inlayHints.enabled', 'on',
            folder === undefined ? target : vscode.ConfigurationTarget.WorkspaceFolder, true);
    }
    if (enabled !== show) await hints.update('enabled', show, target);
    vscode.window.setStatusBarMessage(`AirR inlay hints ${show ? 'on' : 'off'}`, 2000);
}

export function activate(context: vscode.ExtensionContext) {
    const output = vscode.window.createOutputChannel('AirR');
    const status = vscode.languages.createLanguageStatusItem('airr.server', { language: 'airr', scheme: 'file' });
    status.name = 'AirR';
    status.command = { command: 'airr.showLog', title: 'Show AirR Log' };
    const files = vscode.workspace.createFileSystemWatcher('**/*.{airr,toml}');
    context.subscriptions.push(files);
    const connect = async () => {
        await stop();
        status.text = 'AirR syntax highlighting';
        if (!vscode.workspace.isTrusted) return;
        const config = vscode.workspace.getConfiguration('airr');
        const command = config.get<string>('server.path', 'airr');
        const server = new AirRClient('airr', 'AirR', { command, args: ['lsp'] }, {
            documentSelector: [{ language: 'airr', scheme: 'file' }],
            outputChannel: output,
            revealOutputChannelOn: RevealOutputChannelOn.Never,
            initializationOptions: { inlayHints: config.get('inlayHints'), cacheSizeMB: config.get('server.cacheSizeMB') },
            synchronize: { configurationSection: ['airr.inlayHints', 'airr.server.cacheSizeMB'], fileEvents: files },
            initializationFailedHandler: () => false,
            errorHandler: {
                error: () => ({ action: ErrorAction.Shutdown, handled: true }),
                closed: () => {
                    status.text = 'AirR syntax highlighting';
                    return { action: CloseAction.DoNotRestart, handled: true };
                }
            }
        });
        client = server;
        try {
            await server.start();
            status.text = 'AirR language server';
        } catch (error) {
            output.appendLine(`Could not start ${command} lsp. Check airr.server.path. ${error}`);
            await stop();
        }
    };
    const reconnect = () => {
        pending = pending.then(connect).catch(error => output.appendLine(String(error)));
        return pending;
    };
    context.subscriptions.push(output, status,
        vscode.commands.registerCommand('airr.showLog', () => output.show()),
        vscode.commands.registerCommand('airr.toggleInlayHints', toggleInlayHints),
        vscode.workspace.onDidGrantWorkspaceTrust(reconnect),
        vscode.workspace.onDidChangeConfiguration(event => {
            if (event.affectsConfiguration('airr.server.path')) void reconnect();
        }));
    registerPreviews(context, files, async () => {
        await pending;
        if (client?.isRunning() && client.initializeResult?.capabilities.experimental?.airrPreviewRust) return client;
        output.appendLine('Rust previews require a trusted workspace and an AirR compiler with preview support.');
        output.show(true);
    });
    return reconnect();
}

async function stop() {
    const old = client;
    client = undefined;
    if (old) await old.dispose();
}

export async function deactivate() {
    await pending;
    await stop();
}
