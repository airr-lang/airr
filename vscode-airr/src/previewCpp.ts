import * as vs from 'vscode';
import type { Backend } from './preview';

const layouts = [
    { label: 'Headers', detail: 'Root exports in .hpp and .h', layout: undefined, flags: ['--emit=cpp'] },
    { label: 'Single file', detail: 'One .cpp with public module namespaces', layout: 'single', flags: ['--emit=cpp-single'] },
    {
        label: 'Single file with headers', detail: 'One .cpp with public module namespaces and separate .hpp and .h',
        layout: 'single-headers', flags: ['--emit=cpp-single', '--cpp-headers']
    },
    { label: 'Split by module', detail: 'Separate .cpp files and shared headers', layout: 'split', flags: ['--emit=cpp-split'] }
];
const layoutFor = (value: unknown) => layouts.find(l => l.layout === value) ?? layouts[0];

export const cpp: Backend = {
    id: 'Cpp', label: 'C++', extension: 'cpp', feature: '--cpp',
    languages: { cpp: 'cpp', hpp: 'cpp', h: 'c' },
    detail: 'Headers, a single file or separate modules',
    describe: opts => layoutFor(opts.layout).label + (opts.entry ? ' / ' + opts.entry : ''),
    flags: opts => [...layoutFor(opts.layout).flags, ...(opts.entry ? ['--entry', String(opts.entry)] : [])],
    configure: async options => {
        const layout = await vs.window.showQuickPick(layouts, {
            title: 'C++ output', placeHolder: 'Current output is ' + layoutFor(options.layout).label
        });
        if (!layout) return;
        const name = await vs.window.showInputBox({
            title: 'C++ entry point',
            prompt: layout.layout
                ? 'Enter a public function path such as orders::amount, or leave empty for all exports and the script.'
                : 'Enter a public root function, or leave empty for all root exports and the script.',
            value: String(options.entry ?? '')
        });
        if (name !== undefined) return { entry: name.trim() || undefined, layout: layout.layout };
    }
};
