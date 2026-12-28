// Reads the TypeScript of a repository with TypeScript's own type checker, and prints it as links for `mitos ask`.
//
//     node main.mjs <root of the repository> [<function>...]
//
// `../README.md` says what the lines are. Each `tsconfig.json` is one unit. TypeScript that no tsconfig.json has is a unit too.
// It writes nothing to the repository.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { Names, memberName, posix } from "./names.mjs";
import { Program } from "./code.mjs";

const relations = ["uses", "can-be", "sends", "serves"];
const sorted = (folders) => [...folders].filter(Boolean).sort();
const lastPart = (name) => name.split("/").at(-1).split(".").at(-1);

/** The lines of all units. Holes wait until every name is known, because they say which names they can lead to. */
class Out {
  constructor(wants) {
    this.wants = wants;
    this.lines = [];
    this.printed = new Set();
    this.names = new Map(); // with the file
    this.outside = new Set(); // names of code that is not of the repository
    this.also = new Map(); // under which other names an export goes
    this.open = [];
    this.taken = new Set(); // functions that are handed on, so that others call them
    this.given = []; // parameters that are called
    this.values = []; // calls of a value that is not followed
    this.loose = new Set(); // whose code has functions without a name that go around as values
    this.operations = new Set();
  }

  say(line, key = JSON.stringify(line)) {
    if (this.printed.has(key)) return;
    this.printed.add(key);
    this.lines.push(line);
  }

  name(name, file) {
    this.names.set(name, file);
    this.say({ unit: this.unit, rel: "uses", name, in: file }, "name " + name);
  }

  link(rel, from, to, at) {
    this.say({ unit: this.unit, rel, from, to, at }, [rel, from, to].join("\n"));
    if (rel === "sends" || rel === "serves") this.operations.add(to);
    else this.outside.add(to);
  }

  call(line) { this.say({ unit: this.unit, call: true, ...line }); }

  hole(rel, from, hole, { to, among } = {}) {
    this.say({ unit: this.unit, rel, ...(from && { from }), ...(to && { to }), ...(among && { among }), hole });
  }

  /** `outside` is the package that the name is from. */
  unknown(from, words, why, always, known, outside) { this.open.push({ unit: this.unit, from, words, why, always, known, outside }); }

  /** A call of a value. It can be each function that is used as one. */
  value(from, why) { this.values.push({ unit: this.unit, from, why }); }

  /** The holes that name a word, now that all names are there. */
  close() {
    for (const { unit, names, why } of this.given) {
      this.unit = unit;
      for (const n of names) if (this.taken.has(n)) this.value(n, why);
    }
    const last = new Map(); // names by their last part, and by the other names of an export
    const put = (word, name) => (last.get(word) ?? last.set(word, new Set()).get(word)).add(name);
    for (const n of this.names.keys()) put(lastPart(n), n);
    for (const [word, names] of this.also) for (const n of names) put(word, n);
    // No link leads from TypeScript to the code of another language, but by an operation.
    const folders = new Set();
    for (const n of [...this.names.keys(), ...this.outside]) {
      if (this.names.has(n)) folders.add(this.names.get(n).includes("/") ? n.split("/")[0] : n.split(".")[0]);
      else folders.add(n.startsWith("@") ? n.split("/")[0] + "/" + (n.split("/")[1] ?? "").split(".")[0] : n.split(/[./]/)[0]);
    }
    const groups = new Map();
    const group = (words) => {
      const key = words ? words.join(" ") : "";
      if (!groups.has(key)) groups.set(key, { group: words ? `TypeScript that is named ${words.length > 4 ? "one of " + words.length + " words, " + groups.size : words.join(" or ")}` : "TypeScript", under: sorted(folders), ...(words && { words }) });
      return groups.get(key).group;
    };
    const values = [...this.taken, ...this.loose];
    const ops = values.filter((n) => this.operations.has(n));
    if (this.values.length && values.length > ops.length) {
      groups.set("values", { group: "functions that are used as values", under: sorted(folders), words: [...new Set(values.filter((n) => !this.operations.has(n)).map(lastPart))].sort() });
    }
    for (const { unit, from, why } of this.values) {
      this.unit = unit;
      this.hole("uses", from, why, { among: groups.has("values") ? "functions that are used as values" : group(undefined) });
      for (const op of ops) this.hole("sends", from, why, { to: op });
    }
    for (const { unit, from, words, why, always, known, outside } of this.open) {
      this.unit = unit;
      if (outside) {
        const g = "the package " + outside;
        groups.set(g, { group: g, under: [outside] });
        this.hole("uses", from, why, { among: g });
        continue;
      }
      if (!always && !words?.some((w) => last.has(w))) continue; // a plain value: no code has this name
      if (words && !words.length) continue;
      this.hole("uses", from, why, { among: group(words && [...new Set(words)].sort()) });
      for (const w of words ?? []) for (const n of last.get(w) ?? []) if (lastPart(n) !== w) this.hole("uses", from, why, { to: n });
      if (known) continue;
      if (!words) { this.hole("sends", from, why); continue; }
      // The client has `getUser` for `GetUser`.
      const ops = new Set(words.flatMap((w) => [w, w[0].toUpperCase() + w.slice(1)]));
      for (const op of this.operations) {
        const m = lastPart(op).replace(/_+(\w)/g, (_, c) => c.toUpperCase());
        if (words.includes(m[0].toLowerCase() + m.slice(1))) ops.add(lastPart(op));
      }
      const g = "operations: " + [...ops].sort().join(" ");
      if (!groups.has(g)) groups.set(g, { group: g, words: [...ops].sort() });
      this.hole("sends", from, why, { among: g });
    }
    return [...groups.values()];
  }
}

function git(root, ...args) {
  return execFileSync("git", ["-C", root, ...args], { maxBuffer: 1 << 30, encoding: "utf8" }).split("\0").filter(Boolean);
}

/** Each tsconfig.json with those that it refers to. One without files of its own only points at others. */
function configs(root, files) {
  const all = new Map();
  const add = (file) => {
    file = posix(path.resolve(file));
    if (fs.existsSync(file) && fs.statSync(file).isDirectory()) file += "/tsconfig.json";
    if (all.has(file) || !fs.existsSync(file)) return;
    const errors = [];
    const host = { ...ts.sys, onUnRecoverableConfigFileDiagnostic: (d) => errors.push(d) };
    const c = ts.getParsedCommandLineOfConfigFile(file, {}, host);
    all.set(file, { file, files: c?.fileNames ?? [], options: c?.options ?? {}, errors: [...errors, ...(c?.errors ?? [])].filter((d) => d.code !== 18003 && d.code !== 18002) });
    for (const r of c?.projectReferences ?? []) add(r.path);
  };
  for (const f of files) if (path.basename(f) === "tsconfig.json" && !/(^|\/)(node_modules|testdata)\//.test(f)) add(root + "/" + f);
  return [...all.values()];
}

/** The source of `@shop/client/v2`, a package of this repository that is built into a folder that Git ignores: for
 * `./dist/v2.d.ts` it is `src/v2.ts`. So the package needs no build, and its names are those of the source. */
function workspace(root, files) {
  const dirs = new Map();
  for (const f of files) {
    if (path.basename(f) !== "package.json" || !fs.existsSync(root + "/" + f)) continue;
    try {
      const j = JSON.parse(fs.readFileSync(root + "/" + f, "utf8"));
      if (j.name) dirs.set(j.name, { dir: path.posix.dirname(f), exports: j.exports ?? { ".": [j.types ?? j.typings, j.main].filter(Boolean) } });
    } catch { /* npm does not understand it either */ }
  }
  const leaves = (e) => (typeof e === "string" ? [e] : e && typeof e === "object" ? Object.values(e).flatMap(leaves) : []);
  const has = new Set(files);
  const find = (spec) => {
    const parts = spec.split("/");
    const name = parts.splice(0, spec.startsWith("@") ? 2 : 1).join("/");
    const p = dirs.get(name);
    if (!p) return undefined;
    const key = ["."].concat(parts).join("/");
    const at = typeof p.exports === "string" || !Object.keys(p.exports).some((k) => k.startsWith(".")) ? (key === "." ? p.exports : undefined) : p.exports[key];
    for (const l of leaves(at)) {
      const m = /^(?:\.\/)?[^/]+\/(.+)$/.exec(l);
      for (const e of m ? [".ts", ".tsx", ".mts"] : []) {
        const file = path.posix.join(p.dir, "src", Names.stem(m[1]) + e);
        if (has.has(file)) return { resolvedFileName: root + "/" + file, extension: e, isExternalLibraryImport: false };
      }
    }
    return undefined;
  };
  return { find, names: new Set(dirs.keys()) };
}

const [arg, ...wants] = process.argv.slice(2);
if (!arg) {
  console.error("usage: node main.mjs <root of the repository> [<function>...]");
  process.exit(2);
}
const root = posix(fs.realpathSync(arg));
const listed = git(root, "ls-files", "-z", "-co", "--exclude-standard");
const tracked = new Set(listed);
const projects = configs(root, listed);
const source = workspace(root, listed);
const known = new Set(projects.flatMap((p) => p.files));
const isCode = (f) => /\.[cm]?tsx?$/.test(f) && !/(^|\/)(node_modules|testdata)\//.test(f) && fs.existsSync(root + "/" + f);
const rest = listed.filter((f) => isCode(f) && !known.has(root + "/" + f)).map((f) => root + "/" + f);
if (rest.length) {
  projects.push({ rest: true, files: rest, errors: [], options: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler, jsx: ts.JsxEmit.Preserve } });
}

// `a.ts` beside `a.tsx`, and `a.js` beside `a.d.ts` if both are read.
const stems = new Map();
for (const f of new Set(projects.flatMap((p) => p.files))) if (f.startsWith(root + "/")) stems.set(Names.stem(f), (stems.get(Names.stem(f)) ?? 0) + 1);
const clash = new Set([...stems].filter(([, n]) => n > 1).map(([s]) => s.slice(root.length + 1)));

const out = new Out(wants);
const done = new Set();
const units = [];
const built = [];
const angular = [];
for (const p of projects) {
  const dir = p.rest ? "" : posix(path.relative(root, p.file));
  out.unit = p.rest ? "TypeScript without a tsconfig.json" : `TypeScript project ${path.basename(dir) === "tsconfig.json" ? path.dirname(dir) : dir}`;
  units.push(out.unit);
  if (p.errors.length) {
    const why = `${dir} is not understood: ${ts.flattenDiagnosticMessageText(p.errors[0].messageText, " ")}`;
    for (const rel of relations) out.hole(rel, undefined, why);
  }
  if (!p.files.length) continue;
  const options = { ...p.options, noEmit: true, incremental: false, composite: false, skipLibCheck: true, ignoreDeprecations: "6.0", types: p.options.types ?? ["*"], plugins: [] };
  delete options.tsBuildInfoFile;
  const host = ts.createCompilerHost(options);
  const cache = ts.createModuleResolutionCache(root, (x) => x, options);
  host.resolveModuleNameLiterals = (specs, file, redirect, opts, sf) => specs.map((l) => {
    const r = ts.resolveModuleName(l.text, file, opts, host, cache, redirect, ts.getModeForUsageLocation(sf, l, opts));
    const to = r.resolvedModule?.resolvedFileName;
    if (/^[./]/.test(l.text) || (to && (!to.startsWith(root + "/") || to.includes("/node_modules/") || tracked.has(to.slice(root.length + 1))))) return r;
    return { resolvedModule: source.find(l.text) ?? r.resolvedModule };
  });
  const program = ts.createProgram({ rootNames: p.files, options, host });
  const names = new Names(root, clash);
  const reader = new Program(out, names, program, tracked, source.names);
  const mine = new Set(p.files);
  for (const sf of program.getSourceFiles()) {
    const file = names.inside(sf.fileName);
    if (file === undefined || done.has(file)) continue;
    // Another project has this file, and reads it with its own settings.
    if (!mine.has(sf.fileName) && known.has(sf.fileName)) continue;
    done.add(file);
    reader.read(sf);
    for (const e of exportsOf(sf)) for (const n of names.of(sf)) (out.also.get(e.as) ?? out.also.set(e.as, new Set()).get(e.as)).add(n + "." + e.name);
  }
  reader.implementations();
  for (const [name, b] of reader.built) built.push({ unit: out.unit, name, ...b });
  if (program.getSourceFiles().some((f) => f.fileName.includes("/node_modules/@angular/core/"))) angular.push(p.rest ? "" : posix(path.dirname(dir)));
}

/** `export { a as b }`, and what is exported as the default. */
function exportsOf(sf) {
  return sf.statements.flatMap((s) => {
    if (ts.isExportDeclaration(s) && s.exportClause && ts.isNamedExports(s.exportClause)) {
      return s.exportClause.elements.filter((e) => e.propertyName && !s.moduleSpecifier).map((e) => ({ as: e.name.text, name: e.propertyName.text }));
    }
    if (ts.isExportAssignment(s) && ts.isIdentifier(s.expression)) return [{ as: "default", name: s.expression.text }];
    if ((ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)) && s.name && s.modifiers?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword)) return [{ as: "default", name: memberName(s.name) }];
    return [];
  });
}

// What was built has its code in the package that the built file is in.
for (const { unit, name, last, dir, at } of built) {
  out.unit = unit;
  const from = [...out.names].filter(([n, f]) => n !== name && f.startsWith(dir) && tracked.has(f) && lastPart(n) === last).map(([n]) => n);
  for (const n of from) out.link("uses", name, n, at);
  if (!from.length) out.unknown(name, [last], `${at} was built from a source that is not found`, true);
}

// Files that can use the code and are not read. Such a file can only name what its text has.
const others = listed.filter((f) => /\.([cm]?jsx?|vue|svelte|astro|mdx)$/.test(f) && !done.has(f) && !/(^|\/)(node_modules|testdata)\//.test(f)
  || f.endsWith(".html") && angular.some((d) => d === "" || d === "." || f.startsWith(d + "/")));
if (others.length) {
  out.unit = "Files beside TypeScript";
  units.push(out.unit);
  const words = new Map(); // from a word to the names that it can stand for
  for (const n of out.names.keys()) (words.get(lastPart(n)) ?? words.set(lastPart(n), new Set()).get(lastPart(n))).add(lastPart(n));
  for (const n of out.also.get("default") ?? []) {
    // A default export has the name that the import gives it, so the file counts.
    const file = out.names.get(n.slice(0, n.lastIndexOf(".")));
    const word = file && Names.stem(file).split("/").filter((x) => x !== "index").at(-1);
    if (word) (words.get(word) ?? words.set(word, new Set()).get(word)).add(lastPart(n));
  }
  for (const f of others) {
    if (!fs.existsSync(root + "/" + f)) continue;
    out.name(f, f);
    const has = new Set((fs.readFileSync(root + "/" + f, "utf8").match(/[\w$#-]+/g) ?? []).flatMap((w) => [w, ...w.split("-")]).flatMap((w) => [...(words.get(w) ?? [])]));
    if (has.size) out.unknown(f, [...has], `${f} is not read, and its text has the name`, true, true);
  }
}

const groups = out.close();
const who = `TypeScript's type checker (${ts.version})`;
const text = [...groups, ...out.lines, ...units.flatMap((unit) => relations.map((rel) => ({ unit, rel, reader: who, read: true })))];
process.stdout.write(text.map((l) => JSON.stringify(l) + "\n").join(""));
