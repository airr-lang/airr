// Bundle the language client and ship the notices for exactly the packages
// included by esbuild. The extension host provides the vscode module.
const fs = require("node:fs");
const path = require("node:path");
const esbuild = require("esbuild");

const { metafile } = esbuild.buildSync({
  entryPoints: ["src/extension.ts"],
  bundle: true,
  platform: "node",
  target: "node18",
  external: ["vscode"],
  outfile: "dist/extension.js",
  minify: true,
  metafile: true
});

const notices = new Map();
for (const input of Object.keys(metafile.inputs)) {
  const match = input.match(/^(.*node_modules\/(?:@[^/]+\/)?[^/]+)\//);
  if (!match) continue;
  const dir = match[1];
  const { name, version } = JSON.parse(fs.readFileSync(path.join(dir, "package.json"), "utf8"));
  const file = fs.readdirSync(dir).find(f => /^license(?:\.md|\.txt)?$/i.test(f));
  if (!file) throw new Error("Missing license for " + name);
  notices.set(name + " " + version, fs.readFileSync(path.join(dir, file), "utf8").trim());
}
fs.writeFileSync("dist/ThirdPartyNotices.txt", [...notices].map(([name, text]) => name + "\n\n" + text).join("\n\n"));
