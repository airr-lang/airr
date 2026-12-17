import * as vs from 'vscode';
import type { LanguageClient } from 'vscode-languageclient/node';

type Options = {
    lowering: 'auto' | 'structured' | 'checked';
    module: boolean;
    release: boolean;
    rewrite?: 'direct' | 'known' | 'search';
    compact: boolean;
};
type Mapping = [generated: number, line: number, column: number];
type Result = { version: number; dependencies?: string[]; actual?: string; rust?: string; error?: string; mappings?: Mapping[] };
type Page = {
    source: vs.TextDocument;
    uri: vs.Uri;
    options: Options;
    result?: Result;
    cancel?: vs.CancellationTokenSource;
    timer?: NodeJS.Timeout;
    live: boolean;
};
const scheme = 'airr-rust';
const defaults: Options = { lowering: 'auto', module: false, release: false, compact: false };
const names: Record<string, string> = { auto: 'Auto', structured: 'Structured', checked: 'Checked IR', module: 'Rust Module', empty: 'Empty program' };

function label(options: Options) {
    const mode = names[options.module ? 'module' : options.lowering];
    const rewrite = options.release && options.lowering !== 'checked' ? ' / ' + (options.rewrite ?? 'known') : '';
    return mode + (options.release ? ' / Release' : ' / Debug') + rewrite + (options.compact ? ' / Compact' : '');
}

function buildCommand(source: vs.TextDocument, options: Options) {
    const quote = (s: string) => "'" + s.replaceAll("'", "'\\''") + "'";
    return [
        quote(vs.workspace.getConfiguration('airr').get('server.path', 'airr')), 'build', quote(source.fileName), '--offline',
        options.module ? '--emit=rust-module' : '--emit=rust --lower=' + options.lowering,
        options.release ? '--release' : '', options.rewrite ? '--rewrite=' + options.rewrite : '',
        options.compact ? '--compact' : '--no-compact'
    ].filter(Boolean).join(' ');
}

async function pick(current: Options, module: boolean, title: string) {
    const next = { ...current };
    const modes = [
        { label: 'Auto', detail: 'Keep source structure when possible, otherwise use checked IR.', lowering: 'auto' },
        { label: 'Structured', detail: 'Keep control flow and names. Report unsupported operations.', lowering: 'structured' },
        { label: 'Checked IR', detail: 'Show checked operations and blocks.', lowering: 'checked' },
        ...(module ? [{ label: 'Rust Module', detail: 'Export public functions.', lowering: 'auto' as const }] : [])
    ] as const;
    for (;;) {
        const choices: vs.QuickPickItem[] = [
            ...modes, { label: 'Build options', kind: vs.QuickPickItemKind.Separator },
            { label: next.release ? 'Switch to Debug' : 'Switch to Release' },
            { label: next.compact ? 'Show location comments' : 'Hide location comments' }
        ];
        if (next.release) choices.push({ label: 'Choose integer rewrites', description: 'Structured code only' });
        const choice = await vs.window.showQuickPick(choices, { title, placeHolder: label(next) + ' • Select a lowering to open' });
        if (!choice) return;
        const mode = modes.find(item => item.label === choice.label);
        if (mode) {
            next.lowering = mode.lowering;
            next.module = mode.label === 'Rust Module';
            if (!next.release || next.lowering === 'checked') delete next.rewrite;
            return next;
        }
        if (choice.label.startsWith('Switch')) next.release = !next.release;
        else if (choice.label.startsWith('Choose')) {
            const rewrite = await vs.window.showQuickPick([
                { label: 'direct' as const, description: 'Keep integer expressions' },
                { label: 'known' as const, description: 'Apply known identities' },
                { label: 'search' as const, description: 'Search and verify equivalent expressions' }
            ], { title: 'Release integer rewrites' });
            if (rewrite) next.rewrite = rewrite.label;
        } else next.compact = !next.compact;
    }
}

function reveal(editor: vs.TextEditor, pos: vs.Position) {
    const point = editor.document.validatePosition(pos);
    editor.selection = new vs.Selection(point, point);
    editor.revealRange(editor.selection, vs.TextEditorRevealType.InCenterIfOutsideViewport);
}

export function registerPreviews(context: vs.ExtensionContext, files: vs.FileSystemWatcher, getClient: () => Promise<LanguageClient | undefined>) {
    const pages = new Map<string, Page>();
    const changed = new vs.EventEmitter<vs.Uri>();
    const status = vs.window.createStatusBarItem(vs.StatusBarAlignment.Right, 30);
    status.command = 'airr.selectLowering';
    status.tooltip = 'Select Rust lowering';
    const pageFor = (doc: vs.TextDocument) => pages.get(doc.uri.toString());
    const updateStatus = () => {
        const doc = vs.window.activeTextEditor?.document;
        const page = doc && pageFor(doc);
        if (!page) return status.hide();
        const actual = page.result?.actual;
        status.text = label(page.options) + (actual ? ' → ' + names[actual] : '');
        status.show();
    };
    const stop = (page: Page) => {
        clearTimeout(page.timer);
        page.cancel?.cancel();
        page.cancel?.dispose();
        page.cancel = undefined;
    };
    async function render(client: LanguageClient, page: Page, version: number) {
        stop(page);
        const cancel = page.cancel = new vs.CancellationTokenSource();
        const textDocument = { uri: page.source.uri.toString(), version };
        let result: Result;
        try {
            result = await client.sendRequest<Result>('airr/previewRust', { textDocument, options: page.options }, cancel.token);
        } catch (error) {
            result = { version, error: String(error) };
        }
        if (page.cancel !== cancel || page.source.version !== version || result.version !== version) return false;
        page.result = result;
        changed.fire(page.uri);
        updateStatus();
        return true;
    }
    function create(source: vs.TextDocument, options: Options, side = ''): Page {
        const uri = source.uri.with({ scheme, path: source.uri.path + side + '.rs' });
        return { source, uri, options, live: !side };
    }
    async function command(action: string) {
        const active = vs.window.activeTextEditor;
        if (!active) return;
        const page = pageFor(active.document);
        const source = page?.source ?? active.document;
        if (source.languageId !== 'airr' || source.uri.scheme !== 'file') return;
        const line = active.selection.active.line + 1;
        if (page && action === 'copyBuildCommand') {
            return vs.env.clipboard.writeText(buildCommand(source, page.options));
        }
        if (page && action === 'revealSource') {
            const maps = page.result?.mappings ?? [];
            const loc = maps.find(m => m[0] >= line) ?? maps.at(-1);
            const existing = vs.window.visibleTextEditors.find(e => e.document.uri.toString() === source.uri.toString());
            const editor = await vs.window.showTextDocument(source.uri, {viewColumn: existing?.viewColumn ?? vs.ViewColumn.Beside});
            if (loc && editor.document.version === page.result?.version) {
                const col = [...editor.document.lineAt(loc[1]-1).text].slice(0, loc[2]-1).join('').length;
                reveal(editor, new vs.Position(loc[1]-1, col));
            }
            return;
        }
        const client = await getClient();
        if (!client || source.isClosed) return;
        const live = create(source, defaults);
        const previous = pages.get(live.uri.toString());
        let options = page?.options ?? previous?.options ?? defaults;
        if (action !== 'previewRust') {
            const textDocument = { uri: source.uri.toString(), version: source.version };
            const available = await client.sendRequest<{module: boolean}>('airr/previewOptions', { textDocument });
            const selected = await pick(options, available.module, action === 'compareLowerings' ? 'Left lowering' : 'Select Rust Lowering');
            if (!selected) return;
            options = selected;
            if (action === 'compareLowerings') {
                const right = await pick(options, available.module, 'Right lowering');
                if (!right) return;
                const version = source.version;
                const pair = [create(source, options, '.left'), create(source, right, '.right')];
                const ready = await Promise.all(pair.map(p => render(client, p, version)));
                if (!ready.every(Boolean) || source.version !== version) return;
                for (const p of pair) { pages.set(p.uri.toString(), p); changed.fire(p.uri); }
                return vs.commands.executeCommand('vscode.diff', pair[0].uri, pair[1].uri,
                    label(options) + ' ↔ ' + label(right), { preview: true });
            }
        }
        const target = previous ?? live;
        target.options = options;
        pages.set(target.uri.toString(), target);
        if (!await render(client, target, source.version)) return;
        const existing = vs.window.visibleTextEditors.find(e => pageFor(e.document) === target);
        const doc = await vs.workspace.openTextDocument(target.uri);
        const editor = await vs.window.showTextDocument(doc, { viewColumn: existing?.viewColumn ?? vs.ViewColumn.Beside, preview: true });
        const map = !page && target.result?.mappings?.find(m => m[1] === line);
        if (map) reveal(editor, new vs.Position(map[0]-1, 0));
    }

    function refresh(uri: vs.Uri) {
        for (const page of pages.values()) {
            if (!page.live || page.source.isClosed) continue;
            if (page.source.uri.fsPath !== uri.fsPath && !page.result?.dependencies?.includes(uri.fsPath)) continue;
            stop(page);
            page.timer = setTimeout(async () => {
                const client = await getClient();
                if (client && pageForUri(page)) await render(client, page, page.source.version);
            }, 300);
        }
    }

    context.subscriptions.push(changed, status,
        files.onDidCreate(refresh), files.onDidChange(refresh), files.onDidDelete(refresh), vs.window.onDidChangeActiveTextEditor(updateStatus),
        vs.workspace.registerTextDocumentContentProvider(scheme, {
            onDidChange: changed.event,
            provideTextDocumentContent(uri) {
                const page = pages.get(uri.toString());
                const result = page?.result;
                if (result?.rust !== undefined) return result.rust;
                const message = result?.error ?? 'No preview available.';
                return `// Rust preview unavailable for version ${result?.version}.\n// ${message.replaceAll('\n', '\n// ')}\n// AirR: Copy Rust Build Command checks the saved file.\n`;
            }
        }),
        vs.workspace.onDidChangeTextDocument(({ document }) => {
            if (document.languageId === 'airr') refresh(document.uri);
        }),
        vs.workspace.onDidOpenTextDocument(doc => {
            if (doc.languageId === 'airr') refresh(doc.uri);
        }),
        vs.workspace.onDidCloseTextDocument(doc => {
            if (doc.languageId === 'airr') refresh(doc.uri);
            const page = pageFor(doc);
            if (page) { stop(page); pages.delete(doc.uri.toString()); }
        }),
        { dispose() { pages.forEach(stop); pages.clear(); } });
    function pageForUri(page: Page) { return pages.get(page.uri.toString()) === page; }
    for (const action of ['previewRust', 'selectLowering', 'compareLowerings', 'revealSource', 'copyBuildCommand']) {
        context.subscriptions.push(vs.commands.registerCommand('airr.' + action, () => command(action)));
    }
}
