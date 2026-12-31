// Reads the TypeScript of a repository with TypeScript's own type checker, and prints it as links for `mitos ask`.
//
//     node js/main.js <root of the repository> [<function>...]
//
// `../README.md` says what the lines are. Each tsconfig.json is one unit. It writes nothing to the repository.
import { listed as filesOf, questions, type Asked } from "./asked.js"; // before TypeScript
import fs from "node:fs";
import ts from "typescript";
import { alone } from "./alone.js";
import { Code } from "./code.js";
import { implementations, inheritance } from "./implementations.js";
import { relations, type Line, type Read } from "./lines.js";
import { serves, serving, web } from "./clients.js";
import { Http, Waiting } from "./http.js";
import { Names, memberName, posix } from "./names.js";
import { Out, lastPart, setOf } from "./out.js";
import { Program, type Built, type Repository } from "./program.js";
import { Workspace, isOurs, projectsOf, type Project } from "./projects.js";

/** Paths without the ending that several files have, such as `a.ts` beside `a.tsx`. */
function clashes(root: string, projects: readonly Project[]): Set<string> {
  const once = new Set<string>();
  const twice = new Set<string>();
  for (const f of new Set(projects.flatMap((p) => p.files))) {
    if (!f.startsWith(root + "/")) continue;
    const stem = Names.stem(f.slice(root.length + 1));
    (once.has(stem) ? twice : once).add(stem);
  }
  return twice;
}

/** The names that an export has besides its own: `b` for `export { a as b }`, and `default`. */
function otherExports(sf: ts.SourceFile): { as: string; name: string }[] {
  return sf.statements.flatMap((s) => {
    if (ts.isExportDeclaration(s) && !s.moduleSpecifier && s.exportClause && ts.isNamedExports(s.exportClause)) {
      return s.exportClause.elements.flatMap((e) => (e.propertyName ? [{ as: e.name.text, name: e.propertyName.text }] : []));
    }
    if (ts.isExportAssignment(s)) return ts.isIdentifier(s.expression) ? [{ as: "default", name: s.expression.text }] : [];
    const isDefault = (ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)) && s.modifiers?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword);
    const name = isDefault ? memberName(s.name) : undefined;
    return name === undefined ? [] : [{ as: "default", name }];
  });
}

/** What was built has its code in the package that the built file is in. */
function linkBuilt(out: Out, files: ReadonlySet<string>, { name, last, dir, at }: Built): void {
  const sources = [...out.names].filter(([n, f]) => n !== name && f.startsWith(dir) && files.has(f) && lastPart(n) === last);
  for (const [n] of sources) out.link("uses", name, n, at);
  if (!sources.length) out.unknown(name, { kind: "named", words: [last], how: "runs" }, `${at} was built from a source that is not found`, "module");
}

/** `lib.d.ts` beside `lib.js` says what that file has, so what it declares can be the code there. */
function linkDescribed(out: Out, files: ReadonlySet<string>): void {
  for (const [name, file] of [...out.names]) {
    if (!/\.d\.[cm]?ts$/.test(file)) continue;
    const stem = Names.stem(file);
    const rest = name.slice((name.startsWith(file + ".") ? file : stem).length);
    const code = [".js", ".jsx", ".mjs", ".cjs"].map((x) => stem + x).filter((x) => files.has(x));
    for (const to of code.flatMap((x) => [x + rest, stem + rest])) if (rest.startsWith(".") && to !== name && out.names.has(to)) out.link("can-be", name, to, file);
  }
}

/** Files that can use the code and are not read. Such a file can only name what its text has. */
function readAsText(out: Out, root: string, files: readonly string[], senders: ReadonlyMap<string, ReadonlySet<string>>): void {
  /** From a word of a text to the last parts of the names that it can stand for. */
  const meant = new Map<string, Set<string>>();
  for (const n of out.names.keys()) setOf(meant, lastPart(n)).add(lastPart(n));
  for (const n of out.exportedAs.get("default") ?? []) {
    // A default export has the name that the import gives it, so the file counts.
    const file = out.names.get(n.slice(0, n.lastIndexOf(".")));
    const word = file && Names.stem(file).split("/").filter((x) => x !== "index").at(-1);
    if (word) setOf(meant, word).add(lastPart(n));
  }
  for (const f of files) {
    if (!fs.existsSync(`${root}/${f}`)) continue;
    out.name(f, f);
    const all = fs.readFileSync(`${root}/${f}`, "utf8");
    const text = all.match(/[\w$#-]+/g) ?? [];
    const by = text.find((w) => senders.has(w));
    if (serving.test(all)) out.httpHole(f, `${f} is not read, and its text can serve HTTP`, undefined, "serves");
    if (web.test(all)) out.httpHole(f, `${f} is not read, and its text can send an HTTP request`, undefined);
    else if (by !== undefined) out.httpHole(f, `${f} is not read, and its text can call ${[...senders.get(by)!][0]}, which sends an HTTP request`, undefined);
    const words = new Set(text.flatMap((w) => [w, ...w.split("-")]));
    const why = `${f} is not read, and its text has the name`;
    out.unknown(f, { kind: "code named", words: [...words].flatMap((w) => [...(meant.get(w) ?? [])]) }, why, "unread");
    out.unknown(f, { kind: "operation in text", file: f, words: [...words].filter((w) => /^[A-Za-z_]\w*$/.test(w)) }, why);
  }
}

/** Whether a package, a lock file or a source names gRPC, Connect or protobuf-ts. Packages have names in small letters, and `GRPCRoute` is none.
 * A page runs only a script that has an end, so a report about other software counts for nothing. `../../Cli/Reader.lean` asks the same. */
function carries(root: string, files: readonly string[]): boolean {
  const names = (f: string): boolean => {
    const text = fs.readFileSync(`${root}/${f}`, "utf8");
    return /grpc|connectrpc|protobuf-ts/.test(text) && (!f.endsWith(".html") || /<\/script/i.test(text));
  };
  return files.some((f) => /(\.([cm]?[jt]sx?|vue|svelte|astro|mdx|html)|(^|\/)(package(-lock)?\.json|yarn\.lock|pnpm-lock\.yaml|bun\.lock))$/.test(f) &&
    fs.existsSync(`${root}/${f}`) && names(f));
}

/** `get size()`, `set "size"(x)`, and `X.size = …` at the top of a file, as they are written in all files. */
function gettersOf(root: string, files: readonly string[]): Set<string> {
  const all = new Set<string>();
  for (const f of files) {
    if (!/\.[cm]?[jt]sx?$/.test(f) || !fs.existsSync(`${root}/${f}`)) continue;
    const text = fs.readFileSync(`${root}/${f}`, "utf8");
    for (const form of [/\b[gs]et\s+["'`]?([\w$]+)["'`]?\s*\(/g, /^[A-Za-z_$][\w$.]*\.([\w$]+)\s*=(?!=)/gm]) for (const [, name] of text.matchAll(form)) if (name !== undefined) all.add(name);
  }
  return all;
}

/** The files that this reader looks at. Another one that comes or goes changes nothing. */
const patterns = [...["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs", "vue", "svelte", "astro", "mdx", "html"].map((e) => `*.${e}`),
  "*.json", "*yarn.lock", "*pnpm-lock.yaml", "*bun.lock"];

function read(root: string, wants: string[]): (Line | Asked)[] {
  const listed = filesOf(root, patterns);
  const projects = projectsOf(root, listed);
  const workspace = new Workspace(root, listed);
  const repository: Repository = { root, files: new Set(listed), packages: workspace.names, wanted: workspace.wanted, getters: gettersOf(root, listed) };
  const clash = clashes(root, projects);
  const inProject = new Set(projects.flatMap((p) => p.files));
  const out = new Out(wants);
  out.carries = carries(root, listed);
  out.web = listed.some((f) => /\.([cm]?[jt]sx?|vue|svelte|astro|mdx|html)$/.test(f) && fs.existsSync(`${root}/${f}`) && web.test(fs.readFileSync(`${root}/${f}`, "utf8")));
  for (const f of filesOf(root, ["*.go"])) for (let i = f.indexOf("/"); i >= 0; i = f.indexOf("/", i + 1)) out.withGo.add(f.slice(0, i));
  const done = new Set<string>();
  /** The files that each unit was read from. */
  const rests = new Map<string, Set<string>>();
  const built: { unit: string; file: Built }[] = [];
  /** Folders of projects whose templates can use the code. */
  const angular: string[] = [];
  const waiting = new Waiting();

  for (const project of projects) {
    out.unit = project.unit;
    if (project.error !== undefined) for (const rel of relations) out.hole(rel, undefined, project.error, {}, "broken");
    if (!project.files.length) {
      if (project.config !== undefined) setOf(rests, project.unit).add(project.config);
      continue;
    }
    const program = workspace.program(project);
    const names = new Names(root, clash);
    const p = new Program(out, names, program, repository);
    const code = new Code(p);
    const mine = new Set(project.files);
    for (const sf of program.getSourceFiles()) {
      const file = names.inside(sf.fileName);
      // If another project has this file, that one reads it with its own settings.
      if (file === undefined || done.has(file) || (!mine.has(sf.fileName) && inProject.has(sf.fileName))) continue;
      done.add(file);
      setOf(rests, project.unit).add(sf.fileName);
      code.read(sf, file);
      const server = serves(sf, file, workspace.wanted.has("next"));
      if (server) out.httpHole(names.module(sf), `${p.at(server.at)} has ${server.what}, and what it serves is not read`, undefined, "serves");
      inheritance(p, sf);
      for (const e of otherExports(sf)) setOf(out.exportedAs, e.as).add(`${names.module(sf)}.${e.name}`);
    }
    // Each of its files can be one of another project too, and was read there.
    if (!rests.has(project.unit) && project.config !== undefined && project.files.some((f) => done.has(names.inside(f) ?? ""))) setOf(rests, project.unit).add(project.config);
    implementations(p);
    code.accessors.link();
    code.placed();
    out.settle();
    code.placed();
    new Http(p, waiting).read();
    for (const file of p.built.values()) built.push({ unit: project.unit, file });
    if (program.getSourceFiles().some((f) => f.fileName.includes("/node_modules/@angular/core/"))) angular.push(project.folder);
  }
  waiting.print();
  out.linkSubclasses();
  linkDescribed(out, repository.files);
  for (const b of built) {
    out.unit = b.unit;
    linkBuilt(out, repository.files, b.file);
  }

  const units = projects.map((p) => p.unit);
  const others = listed.filter((f) => (/\.([cm]?jsx?|vue|svelte|astro|mdx)$/.test(f) && !done.has(f) && isOurs(f)) ||
    (f.endsWith(".html") && angular.some((d) => d === "." || f.startsWith(d + "/"))));
  if (others.length) {
    out.unit = "Files beside TypeScript";
    units.push(out.unit);
    for (const f of others) setOf(rests, out.unit).add(`${root}/${f}`);
    readAsText(out, root, others, waiting.words);
  }
  // The groups come first, since a line can only name a group that is there.
  const groups = out.close();
  const reader = `TypeScript's type checker (${ts.version})`;
  const said: Read[] = units.flatMap((unit) => relations.map((rel): Read => ({ unit, rel, reader, read: true })));
  return [...groups, ...out.lines, ...alone(out, root, listed, done, clash), ...said, ...questions(root, rests)];
}

const [root, ...wants] = process.argv.slice(2);
if (root === undefined) {
  console.error("usage: node js/main.js <root of the repository> [<function>...]");
  process.exit(2);
}
process.stdout.write(read(posix(fs.realpathSync(root)), wants).map((l) => JSON.stringify(l) + "\n").join(""));
