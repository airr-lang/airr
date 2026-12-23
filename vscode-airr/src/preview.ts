import * as vs from 'vscode';
import type { LanguageClient } from 'vscode-languageclient/node';
import { cpp } from './previewCpp';

type Settings = Record<string, string | boolean | undefined>;
export interface Backend {
    id: string;
    label: string;
    extension: string;
    feature?: string;
    detail: string;
    languages: Record<string, string>;
    describe?(settings: Settings, actual?: string): string;
    flags?(settings: Settings, actual?: string): string[];
    configure?(settings: Settings): Promise<Settings | undefined>;
}

const rust: Backend = {
    id: 'Rust', label: 'Rust', extension: 'rs', languages: { rs: 'rust' },
    detail: 'Structured, checked IR or a Rust module'
};
const ts: Backend = {
    id: 'Ts', label: 'TypeScript', extension: 'ts', feature: '--ts',
    languages: { ts: 'typescript', 'd.ts': 'typescript' },
    detail: 'Script or module with type declarations',
    describe: (opts, actual) => [actual ?? 'auto', opts.runtime ?? 'portable'].join(' / '),
    flags: (opts, actual) => [
        (opts.module ?? (actual === 'module')) ? '--emit=ts-module' : '--emit=ts',
        ...(opts.runtime && opts.runtime !== 'portable' ? ['--backend=' + opts.runtime] : [])
    ],
    configure: async opts => {
        const mode = await vs.window.showQuickPick([
            { label: 'Auto', detail: 'Preview exports as a module when there is no script or main.', module: undefined },
            { label: 'Script', detail: '--emit=ts', module: false },
            { label: 'Module', detail: '--emit=ts-module', module: true }
        ], { title: 'TypeScript output', placeHolder: 'Choose a script or module' });
        if (!mode) return;
        const runtime = await vs.window.showQuickPick([
            { label: 'Portable', runtime: 'portable' }, { label: 'Browser', runtime: 'browser' },
            { label: 'Bun', runtime: 'bun' }
        ], { title: 'TypeScript runtime', placeHolder: 'Current target is ' + (opts.runtime ?? 'portable') });
        if (runtime) return { module: mode.module, runtime: runtime.runtime };
    }
};
const backends = [rust, ts, cpp];

type Options = {
    lowering: 'auto' | 'structured' | 'checked';
    module: boolean;
    release: boolean;
    rewrite?: 'direct' | 'known' | 'search';
    compact: boolean;
};
type Mapping = [generated: number, line: number, column: number, sourceFile?: string];
type File = { source: string; mappings?: Mapping[] };
type Result = {
    version: number; dependencies?: string[]; actual?: string; error?: string;
    files?: Record<string, File>; output?: string;
    // The Rust response also works with older language servers.
    rust?: string; mappings?: Mapping[];
};
type Preview = {
    source: vs.TextDocument;
    backend: Backend;
    options: Options;
    settings: Settings;
    result?: Result;
    cancel?: vs.CancellationTokenSource;
    timer?: NodeJS.Timeout;
    openAt?: number;
    side: string;
};
type Page = { preview: Preview; uri: vs.Uri; ext: string; changingLanguage?: boolean };
const defaults: Options = { lowering: 'auto', module: false, release: false, compact: false };
const names: Record<string, string> = { auto: 'Auto', structured: 'Structured', checked: 'Checked IR', module: 'Rust Module', empty: 'Empty program' };

function label(options: Options) {
    const mode = names[options.module ? 'module' : options.lowering];
    const rewrite = options.release && options.lowering !== 'checked' ? ' / ' + (options.rewrite ?? 'known') : '';
    return mode + (options.release ? ' / Release' : ' / Debug') + rewrite + (options.compact ? ' / Compact' : '');
}

function buildCommand({source, backend, options, settings, result}: Preview) {
    const quote = (s: string) => "'" + s.replaceAll("'", "'\\''") + "'";
    const executable = vs.workspace.getConfiguration('airr').get('server.path', 'airr');
    const command = [quote(executable), 'build', quote(source.fileName), '--offline'];
    if (backend.flags) {
        const output = result?.output ?? source.fileName.replace(/\.airr$/, '') + '.' + backend.extension;
        const flags = backend.flags(settings, result?.actual);
        return [...command, ...flags.map(flag => /^--[a-z-]+(=[a-z-]+)?$/.test(flag) ? flag : quote(flag)), '-o', quote(output)].join(' ');
    }
    return [
        ...command,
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

function create(source: vs.TextDocument, backend: Backend, options = defaults, side = ''): Preview {
    return { source, backend, options, settings: {}, side };
}

function fileFor(page: Page) {
    return page.preview.result?.files?.[page.ext];
}

function languageFor(backend: Backend, ext: string) {
    return backend.languages[ext] ?? backend.languages[ext.slice(ext.lastIndexOf('.') + 1)];
}

function supported(client: LanguageClient, backend: Backend) {
    return client.initializeResult?.capabilities.experimental?.['airrPreview' + backend.id] === true;
}

export function registerPreviews(context: vs.ExtensionContext, files: vs.FileSystemWatcher, getClient: () => Promise<LanguageClient | undefined>) {
    // All open artifacts from one build share a version and a cancellation token.
    const pages = new Map<string, Page>();
    const changes = new Map(['airr-rust', 'airr-source'].map(scheme => [scheme, new vs.EventEmitter<vs.Uri>()]));
    const changed = (page: Page) => changes.get(page.uri.scheme)?.fire(page.uri);
    const status = vs.window.createStatusBarItem(vs.StatusBarAlignment.Right, 30);
    const pageFor = (doc: vs.TextDocument) => pages.get(doc.uri.toString());
    const statusFor = ({ backend, settings, result, options }: Preview) => {
        if (backend === rust) {
            const actual = result?.actual;
            return label(options) + (actual ? ' → ' + (names[actual] ?? actual) : '');
        }
        return backend.label + ' / ' + backend.describe?.(settings, result?.actual);
    };
    function updateStatus() {
        const doc = vs.window.activeTextEditor?.document;
        const page = doc && pageFor(doc);
        if (!page) return status.hide();
        const isRust = page.preview.backend === rust;
        status.command = isRust ? 'airr.selectLowering' : 'airr.selectPreviewFile';
        status.tooltip = isRust ? 'Select Rust lowering' : 'Select generated file or preview options';
        status.text = statusFor(page.preview) + (isRust ? '' : ' / .' + page.ext);
        status.show();
    }
    function stop(preview: Preview) {
        clearTimeout(preview.timer);
        preview.cancel?.cancel();
        preview.cancel?.dispose();
        preview.cancel = undefined;
    }
    function live() {
        return new Set([...pages.values()].map(p => p.preview).filter(p => !p.side));
    }
    function register(preview: Preview, ext = preview.backend.extension): Page {
        const scheme = preview.backend === rust ? 'airr-rust' : 'airr-source';
        const uri = preview.source.uri.with({ scheme, path: preview.source.uri.path + preview.side + '.' + ext });
        const page = { preview, uri, ext };
        pages.set(uri.toString(), page);
        return page;
    }
    async function render(client: LanguageClient, preview: Preview, version: number) {
        stop(preview);
        const cancel = preview.cancel = new vs.CancellationTokenSource();
        const textDocument = { uri: preview.source.uri.toString(), version };
        const options = preview.backend === rust ? preview.options : preview.settings;
        let result: Result;
        try {
            result = await client.sendRequest<Result>('airr/preview' + preview.backend.id, { textDocument, options }, cancel.token);
        } catch (error) {
            result = { version, error: String(error) };
        }
        if (preview.cancel !== cancel) return false;
        cancel.dispose();
        preview.cancel = undefined;
        if (preview.source.isClosed || preview.source.version !== version || result.version !== version) return false;
        if (result.rust !== undefined) result.files = { rs: { source: result.rust, mappings: result.mappings } };
        preview.result = result;
        for (const page of pages.values()) {
            if (page.preview === preview) changed(page);
        }
        updateStatus();
        // A keystroke can cancel the first request before a tab exists.
        // The next successful refresh still needs to open the requested file.
        if (preview.openAt !== undefined) {
            const line = preview.openAt;
            preview.openAt = undefined;
            await show(register(preview), line);
        }
        return true;
    }
    async function open(client: LanguageClient, preview: Preview, line = 0) {
        register(preview);
        preview.openAt = line;
        await render(client, preview, preview.source.version);
    }
    async function show(page: Page, line?: number) {
        const existing = vs.window.visibleTextEditors.find(e => pageFor(e.document)?.preview === page.preview);
        let doc = await vs.workspace.openTextDocument(page.uri);
        const lang = languageFor(page.preview.backend, page.ext);
        if (lang && doc.languageId !== lang && (await vs.languages.getLanguages()).includes(lang)) {
            // Changing the language closes and reopens the same virtual URI.
            page.changingLanguage = true;
            try { doc = await vs.languages.setTextDocumentLanguage(doc, lang); }
            finally { page.changingLanguage = false; }
        }
        const editor = await vs.window.showTextDocument(doc, { viewColumn: existing?.viewColumn ?? vs.ViewColumn.Beside, preview: true });
        const map = line && fileFor(page)?.mappings?.find(m => !m[3] && m[1] === line);
        if (map) reveal(editor, new vs.Position(map[0]-1, 0));
        updateStatus();
    }
    async function selectFile(preview: Preview, client: LanguageClient) {
        const { backend, result } = preview;
        const choices = Object.keys(result?.files ?? {}).map(ext => ({
            label: '.' + ext, description: languageFor(backend, ext), ext
        }));
        const choice = await vs.window.showQuickPick([
            ...choices, { label: 'Preview options…', description: statusFor(preview), ext: '' }
        ], { title: backend.label + ' preview' });
        if (!choice) return;
        if (choice.ext) return show(register(preview, choice.ext));
        const settings = await backend.configure?.(preview.settings);
        if (!settings || preview.source.isClosed) return;
        preview.settings = settings;
        await open(client, preview);
    }
    async function command(action: string) {
        const active = vs.window.activeTextEditor;
        if (!active || !vs.workspace.isTrusted) return;
        const page = pageFor(active.document);
        const source = page?.preview.source ?? active.document;
        if (source.languageId !== 'airr' || source.uri.scheme !== 'file') return;
        const line = active.selection.active.line + 1;
        if (page && action === 'copyBuildCommand') {
            await vs.env.clipboard.writeText(buildCommand(page.preview));
            vs.window.setStatusBarMessage('AirR build command copied. Save inputs before running it.', 3000);
            return;
        }
        if (page && action === 'revealSource') {
            const maps = fileFor(page)?.mappings ?? [];
            const loc = maps.find(m => m[0] >= line) ?? maps.at(-1);
            const target = loc?.[3] ? vs.Uri.file(loc[3]) : source.uri;
            const existing = vs.window.visibleTextEditors.find(e => e.document.uri.toString() === target.toString());
            const editor = await vs.window.showTextDocument(target, {viewColumn: existing?.viewColumn ?? vs.ViewColumn.Beside});
            if (loc && source.version === page.preview.result?.version && loc[1] <= editor.document.lineCount) {
                const col = [...editor.document.lineAt(loc[1]-1).text].slice(0, loc[2]-1).join('').length;
                reveal(editor, new vs.Position(loc[1]-1, col));
            }
            return;
        }
        const client = await getClient();
        if (!client || source.isClosed) return;
        if (page && action === 'selectPreviewFile') return selectFile(page.preview, client);
        let backend = backends.find(b => action === 'preview' + b.id) ?? rust;
        if (action === 'preview') {
            const choice = await vs.window.showQuickPick(backends.map(b => ({
                label: b.label, detail: b.detail, backend: b,
                description: supported(client, b) ? '' : 'Unavailable in this compiler'
            })), { title: 'Preview generated code' });
            if (!choice) return;
            backend = choice.backend;
        }
        if (!supported(client, backend)) {
            const hint = backend.feature ? ' Build AirR with ' + backend.feature + ' and LSP support.' : '';
            return vs.window.showWarningMessage(backend.label + ' preview is unavailable.' + hint + ' Check airr.server.path.');
        }
        const previous = [...live()].find(p => p.source === source && p.backend === backend);
        const target = previous ?? create(source, backend);
        if (action === 'selectLowering' || action === 'compareLowerings') {
            const textDocument = { uri: source.uri.toString(), version: source.version };
            const available = await client.sendRequest<{module: boolean}>('airr/previewOptions', { textDocument });
            const options = page?.preview.options ?? target.options;
            const selected = await pick(options, available.module, action === 'compareLowerings' ? 'Left lowering' : 'Select Rust Lowering');
            if (!selected) return;
            if (action === 'compareLowerings') {
                const right = await pick(selected, available.module, 'Right lowering');
                if (!right) return;
                const version = source.version;
                const pair = [create(source, rust, selected, '.left'), create(source, rust, right, '.right')];
                const ready = await Promise.all(pair.map(p => render(client, p, version)));
                if (!ready.every(Boolean) || source.version !== version) return;
                const [leftPage, rightPage] = pair.map(p => register(p));
                for (const p of [leftPage, rightPage]) changed(p);
                return vs.commands.executeCommand('vscode.diff', leftPage.uri, rightPage.uri,
                    label(selected) + ' ↔ ' + label(right), { preview: true });
            }
            target.options = selected;
        }
        await open(client, target, page ? undefined : line);
    }

    function refresh(uri: vs.Uri) {
        for (const preview of live()) {
            if (preview.source.isClosed) {
                stop(preview);
                preview.openAt = undefined;
                if (!preview.result) {
                    for (const [key, page] of pages) if (page.preview === preview) pages.delete(key);
                }
                continue;
            }
            if (preview.source.uri.fsPath !== uri.fsPath && !preview.result?.dependencies?.includes(uri.fsPath)) continue;
            stop(preview);
            preview.timer = setTimeout(async () => {
                const client = await getClient();
                if (client && live().has(preview) && !preview.source.isClosed) {
                    await render(client, preview, preview.source.version);
                }
            }, 300);
        }
    }

    function provideTextDocumentContent(uri: vs.Uri) {
        const page = pages.get(uri.toString());
        if (!page) return '// Reopen the preview from an AirR file.';
        const file = fileFor(page);
        if (file) return file.source;
        const { result, backend } = page.preview;
        const message = result?.error ?? 'This file is no longer generated. Choose another file in the status bar.';
        return '// ' + backend.label + ' preview unavailable.\n// ' + message.replaceAll('\n', '\n// ') + '\n';
    }
    for (const [scheme, event] of changes) {
        context.subscriptions.push(event, vs.workspace.registerTextDocumentContentProvider(scheme, {
            onDidChange: event.event, provideTextDocumentContent
        }));
    }
    context.subscriptions.push(status,
        files.onDidCreate(refresh), files.onDidChange(refresh), files.onDidDelete(refresh),
        vs.window.onDidChangeActiveTextEditor(updateStatus),
        vs.workspace.onDidChangeTextDocument(({ document }) => {
            if (document.languageId === 'airr') refresh(document.uri);
        }),
        vs.workspace.onDidOpenTextDocument(doc => {
            if (doc.languageId !== 'airr') return;
            for (const preview of live()) {
                if (preview.source.uri.toString() === doc.uri.toString()) preview.source = doc;
            }
            refresh(doc.uri);
        }),
        vs.workspace.onDidCloseTextDocument(doc => {
            if (doc.languageId === 'airr') refresh(doc.uri);
            const page = pageFor(doc);
            if (!page || page.changingLanguage) return;
            pages.delete(doc.uri.toString());
            if (!live().has(page.preview)) stop(page.preview);
        }),
        { dispose() { pages.forEach(page => stop(page.preview)); pages.clear(); } });
    for (const action of ['preview', ...backends.map(b => 'preview' + b.id), 'selectPreviewFile',
            'selectLowering', 'compareLowerings', 'revealSource', 'copyBuildCommand']) {
        context.subscriptions.push(vs.commands.registerCommand('airr.' + action, () => command(action)));
    }
}
