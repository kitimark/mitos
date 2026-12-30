// Files of tests that run alone. Vitest and Jest give each file of tests its own modules and its own globals, so what one test puts into a list no other test
// finds there. `mitos` leaves the code of the others out of a question about one. If anything here is not sure, a file is not in the line, and nothing is left out.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import type { Alone } from "./lines.js";
import { Names, isRecord, readJson } from "./names.js";
import { setOf, type Out } from "./out.js";

/** As both runners name them, if nobody says something else. */
const isTest = (file: string): boolean => /\.(test|spec)\.[cm]?[jt]sx?$/.test(file);
const isCode = (file: string): boolean => /\.([cm]?[jt]sx?|vue|svelte|astro|mdx)$/.test(file);
const isConfig = (file: string): boolean => /(^|\/)(vite|vitest|jest)\.(config|workspace|projects)(\.\w+)*$/.test(file);

/** Packages that run tests in another way, so a project that has one can load two files into one program. */
const together = /^(@types\/)?(mocha|jasmine|jasmine-core|karma|cypress)$/;
/** A command that runs tests in another way. The words after it can name what it runs. */
const command = /\b(?:bun(?: --\S+)* test|deno test|playwright test|(?:node|tsx)\b[^&|;]* --test|mocha|jasmine|karma|cypress|ava|tap|uvu)(?=$|[\s&|;])([^&|;]*)/g;
/** A test that is written for such a runner. */
const other = /\bDeno\.test\b|["'](bun:test|node:test|@playwright\/test|mocha|jasmine|cypress|ava|tap|uvu)(\/[^"']*)?["']/;
/** Options that let files share modules, or that give the work to a runner that nobody knows here. */
const shares = /\b(isolate|singleWorker|runner)["']?\s*(:(?!\s*true\b)|[,}])/;

const text = (at: string): string => (fs.existsSync(at) ? fs.readFileSync(at, "utf8") : "");
const under = (file: string, folder: string): boolean => folder === "." || file === folder || file.startsWith(folder + "/");

/** What the files package.json say: the folders whose tests Vitest or Jest runs, and the files and folders that something else runs. No answer if files can share modules. */
function runners(root: string, listed: readonly string[]): { alone: string[]; not: string[] } | undefined {
  const alone: string[] = [];
  const not: string[] = [];
  const configs = listed.filter(isConfig);
  const own = new Set<string>();
  for (const f of listed.filter((f) => path.posix.basename(f) === "package.json")) {
    const j = readJson(`${root}/${f}`);
    if (!isRecord(j)) continue;
    const dir = path.posix.dirname(f);
    if (typeof j["name"] === "string") own.add(j["name"]);
    const packages = ["dependencies", "devDependencies"].flatMap((k) => (isRecord(j[k]) ? Object.keys(j[k]) : []));
    if (packages.some((p) => p === "vitest" || p === "jest")) alone.push(dir);
    if (packages.some((p) => together.test(p))) not.push(dir);
    for (const s of isRecord(j["scripts"]) ? Object.values(j["scripts"]) : []) {
      if (typeof s !== "string") continue;
      if (/isolate|singleWorker/i.test(s)) return undefined;
      for (const m of s.matchAll(command)) {
        const words = m[1]!.trim().split(/\s+/);
        // A word after an option can be its value.
        const paths = words.filter((w, i) => !w.startsWith("-") && !words[i - 1]?.startsWith("-")).map((w) => path.posix.join(dir, w)).filter((w) => fs.existsSync(`${root}/${w}`));
        not.push(...(paths.length ? paths : [dir]));
      }
      for (const m of s.matchAll(/\b(?:vitest|jest)\b[^&|;]*?\s(?:--config|-c)[ =](\S+)/g)) {
        const at = path.posix.join(dir, m[1]!);
        if (!fs.existsSync(`${root}/${at}`)) return undefined;
        configs.push(at);
      }
    }
    if (isRecord(j["jest"]) && shares.test(JSON.stringify(j["jest"]))) return undefined;
  }
  if (!alone.length) return undefined;
  // A config can take its options from another file of the repository.
  const seen = new Set<string>();
  for (const f of configs) {
    if (seen.has(f)) continue;
    seen.add(f);
    const says = text(`${root}/${f}`);
    if (shares.test(says)) return undefined;
    const preset = /\bpreset["']?\s*:\s*["']([^"']+)["']/.exec(says)?.[1];
    for (const from of [...ts.preProcessFile(says, true, true).importedFiles.map((i) => i.fileName), ...(preset === undefined ? [] : [preset])]) {
      if ([...own].some((p) => under(from, p))) return undefined;
      if (!from.startsWith(".")) continue;
      const at = path.posix.join(path.posix.dirname(f), from);
      const file = ["", ".ts", ".mts", ".js", ".mjs", ".cjs", ".json", "/index.ts", "/index.js"].map((e) => Names.stem(at) + e).concat(at).find((x) => fs.statSync(`${root}/${x}`, { throwIfNoEntry: false })?.isFile());
      if (file === undefined) return undefined;
      configs.push(file);
    }
  }
  return { alone, not };
}

/** The tests whose name another file of the repository has in quotes, so it can load them: for `import`, `require`, `vi.mock` or an option. */
function named(root: string, listed: readonly string[], tests: readonly string[]): Set<string> {
  const byName = new Map<string, Set<string>>();
  for (const t of tests) setOf(byName, path.posix.basename(Names.stem(t))).add(t);
  const found = new Set<string>();
  for (const f of listed.filter(isCode)) {
    for (const [all, m = ""] of text(`${root}/${f}`).matchAll(/["'`]([^\s"'`]+\.(?:test|spec))(?:\.[cm]?[jt]sx?)?["'`]/g)) {
      // An address, or a name in a comment.
      if (m.includes("://") || (all.startsWith("`") && !m.includes("/"))) continue;
      const near = /^\.\.?\//.test(m) && path.posix.join(path.posix.dirname(f), m);
      for (const t of byName.get(path.posix.basename(m)) ?? []) if (t !== f && (!near || near === Names.stem(t))) found.add(t);
    }
  }
  return found;
}

/** Whether a test loads a file that loads something without saying what. */
function loadsUnknown(out: Out, tests: readonly string[], file: ReadonlyMap<string, string>): boolean {
  const loads = new Map<string, Set<string>>();
  for (const l of out.lines) {
    if (!("to" in l) || !("rel" in l) || l.rel !== "uses" || "hole" in l || typeof l.to !== "string" || !("from" in l) || typeof l.from !== "string") continue;
    const to = file.get(l.to);
    const from = out.names.get(l.from);
    if (to !== undefined && from !== undefined && from !== to) setOf(loads, from).add(to);
  }
  const all = new Set(tests);
  for (const f of all) for (const g of loads.get(f) ?? []) all.add(g);
  return [...out.computed].some((m) => all.has(file.get(m) ?? ""));
}

/** The line about these files, or none. `read` are the files that were read, and `listed` all that the repository has. */
export function alone(out: Out, root: string, listed: readonly string[], read: ReadonlySet<string>, clash: ReadonlySet<string>): Alone[] {
  const tests = [...read].filter(isTest);
  const by = tests.length > 1 ? runners(root, listed) : undefined;
  if (!by) return [];
  const loaded = named(root, listed, tests);
  const files = tests.filter((f) => by.alone.some((d) => under(f, d)) && !by.not.some((d) => under(f, d)) && !loaded.has(f) && !other.test(text(`${root}/${f}`)));
  if (files.length < 2 || loadsUnknown(out, files, new Map([...read].map((f) => [clash.has(Names.stem(f)) ? f : Names.stem(f), f])))) return [];
  return [{ alone: files.sort(), rels: ["uses", "can-be", "takes"] }];
}
