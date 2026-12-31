// What this reader asked the disk, as questions that `mitos` asks again before it uses what was found. See `../README.md`.
//
// TypeScript itself decides which files it looks for, and it asks Node for each. So this stands between the two. It has to be loaded before TypeScript, which
// takes some of these functions when it starts.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

/** Asks again what the reader asked. */
export type Asked = { unit?: string } & (
  | { asked: "file" | "there" | "real"; path: string }
  | { asked: "folder"; path: string; ends: string[] }
  | { asked: "command"; run: string[] }
);

/** The ends of the files that matter in a folder: each kind that TypeScript or this reader takes for code or for settings. */
const ends = [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".json"];

/** What comes with the reader itself never changes. */
const own = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..") + path.sep;

const kinds = ["file", "there", "folder", "real"] as const;
const seen = { file: new Set<string>(), there: new Set<string>(), folder: new Set<string>(), real: new Set<string>() };
const commands: string[][] = [];

/** Puts a function that notes the path first in the place of one of `fs`. */
function note<K extends "readFileSync" | "statSync" | "lstatSync" | "existsSync" | "readdirSync" | "openSync">(name: K, kind: (typeof kinds)[number]): void {
  const real = fs[name] as (...args: unknown[]) => unknown;
  (fs as unknown as Record<string, unknown>)[name] = (...args: unknown[]): unknown => {
    ask(kind, args[0]);
    return real.apply(fs, args);
  };
}
function ask(kind: (typeof kinds)[number], p: unknown): void {
  if (typeof p !== "string") return;
  const at = path.resolve(p);
  if (!at.startsWith(own)) seen[kind].add(at);
}

note("readFileSync", "file");
note("openSync", "file");
note("statSync", "there");
note("lstatSync", "there");
note("existsSync", "there");
note("readdirSync", "folder");
const real = fs.realpathSync;
const native = real.native;
const realpath = (f: typeof real | typeof native) => (p: fs.PathLike, o?: fs.EncodingOption): string => { ask("real", p); return f(p, o) as string; };
fs.realpathSync = Object.assign(realpath(real), { native: realpath(native) }) as typeof real;

/** The files that Git does not ignore and that fit one of these patterns. */
export function listed(root: string, patterns: readonly string[]): string[] {
  const args = ["ls-files", "-z", "-co", "--exclude-standard", "--", ...patterns];
  commands.push(["git", ...args]);
  return execFileSync("git", ["-C", root, ...args], { maxBuffer: 2 ** 30, encoding: "utf8" }).split("\0").filter(Boolean);
}

/** All that was asked until now. `rests` has the files that each unit was read from. */
export function questions(root: string, rests: ReadonlyMap<string, ReadonlySet<string>>): Asked[] {
  const short = (p: string): string => (p === root ? "." : p.startsWith(root + "/") ? p.slice(root.length + 1) : p);
  const out: Asked[] = [{ asked: "command", run: ["node", "--version"] }, ...commands.map((run) => ({ asked: "command" as const, run }))];
  // The text of a file also says that it is there.
  for (const kind of kinds) for (const p of seen[kind]) {
    if (kind === "folder") out.push({ asked: kind, path: short(p), ends });
    else if (kind !== "there" || !seen.file.has(p)) out.push({ asked: kind, path: short(p) });
  }
  for (const [unit, files] of rests) for (const f of files) out.push({ unit, asked: "file", path: short(f) });
  return out;
}
