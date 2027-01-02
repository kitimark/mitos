// What a file rests on behind its imports: a change there can change its steps, and it has to be read again.
import { createHash } from "node:crypto"
import { dirname, join, resolve } from "node:path"
import ts from "typescript"
import type { Said } from "./facts.ts"
import type { Conf, Files } from "./files.ts"
import type { Question } from "./pen.ts"

export const digest = (...xs: string[]): string => { const h = createHash("sha1"); for (const x of xs) h.update(x).update("\0"); return h.digest("hex") }
export const behindWord = "rests on "

/** A file, as two numbers that are added up for all that are behind another one, and the files that it leads to. */
type Node = { a: number; b: number; to: number[]; seen: number }

/**
 * Each file of the project has one word for all that is behind it: the shape of each file that its imports lead to, the description of each package there, where each import leads,
 * and what every file sees without an import. `having` gives a file only for the word of now. So the store reads it again if any of that is another one, and a unit keeps one word and not a
 * list of a thousand files. The disk is asked for each of these files by somebody: for one of the project by its own unit, and for any other one by the list of files, see `asks`.
 */
export class Behind {
  private files: Files
  private said: Said
  private nodes: Node[] = []
  private ids = new Map<string, number>()
  private words = new Map<string, string>()
  private round = 0
  /** The files that no unit asks for. */
  private strange = new Set<string>()
  private folders = new Set<string>()
  private everywhere = new Map<Conf, { text: string; roots: number[] }>()
  constructor(files: Files, said: Said) { this.files = files; this.said = said }

  word(u: string): string {
    let w = this.words.get(u)
    if (w) return w
    const c = this.files.confOf(u), all = this.seenBy(c), me = this.own(u), round = ++this.round, todo = [...this.nodes[me]!.to, ...all.roots]
    let a = 0, b = 0
    for (let i; (i = todo.pop()) !== undefined;) {
      const n = this.nodes[i]!
      if (n.seen === round || i === me) continue
      n.seen = round; a = (a + n.a) % big; b = (b + n.b) % big
      for (const t of n.to) if (this.nodes[t]!.seen !== round) todo.push(t)
    }
    // Its own text is asked for by itself. Where its imports lead is not.
    this.words.set(u, w = behindWord + digest(`${a} ${b}`, all.text, this.leads(u)).slice(0, 24))
    return w
  }

  asks(): Question[] {
    for (const u of this.files.own) this.word(u)
    return [...[...this.strange].sort().map(path => ({ is: "file" as const, path })), ...[...this.folders].sort().map(path => ({ is: "folder" as const, path, ends: [] }))]
  }

  private short(f: string) { const r = this.files.root + "/"; return f.startsWith(r) ? f.slice(r.length) : f }
  private add(key: string): [number, Node] { const n = { a: 0, b: 0, to: [], seen: 0 }, i = this.nodes.push(n) - 1; this.ids.set(key, i); return [i, n] }
  private hash(n: Node, ...xs: string[]) { const h = digest(...xs); n.a = parseInt(h.slice(0, 12), 16); n.b = parseInt(h.slice(12, 24), 16) }

  /** Where the imports of a file of the project lead, as a text. */
  private leads(u: string): string { return this.ways(u).map(([s, f]) => `${s} > ${f ? this.short(f) : ""}`).join("\n") }
  private ways(u: string): [string, string | undefined][] {
    const f = this.said.of(u), c = this.files.confOf(u)
    return [...[...f.specs].sort().flatMap(s => modes(c).map((m): [string, string | undefined] => [s, this.files.resolve(s, u, m)])), ...f.refers.map((r): [string, string | undefined] => [r.text, this.refers(r, join(this.files.root, u), c)])]
  }
  private refers(r: { is: "path" | "types"; text: string }, from: string, c: Conf): string | undefined {
    return r.is === "path" ? resolve(dirname(from), r.text) : ts.resolveTypeReferenceDirective(r.text, from, c.options, ts.sys).resolvedTypeReferenceDirective?.resolvedFileName
  }

  private own(u: string): number {
    const old = this.ids.get(u)
    if (old !== undefined) return old
    const [i, n] = this.add(u), c = this.files.confOf(u)
    this.hash(n, u, this.said.of(u).shape, this.leads(u))
    const beside = this.files.beside(u)
    n.to = [...this.ways(u).flatMap(([, f]) => f === undefined ? [] : [this.at(f, c)]), ...beside ? [this.own(beside)] : []]
    return i
  }
  private at(f: string, c: Conf): number { const u = this.short(f); return this.files.has.has(u) ? this.own(u) : this.other(f, c) }

  /** A file that is no unit: a description of a package, or one that Git ignores. */
  private other(f: string, c: Conf): number {
    const old = this.ids.get(f)
    if (old !== undefined) return old
    const [i, n] = this.add(f)
    this.strange.add(this.short(f))
    const p = packageOf(f)
    if (p) this.strange.add(this.short(join(p, "package.json")))
    if (!/\.([cm]?tsx?|json)$/.test(f)) { this.hash(n, this.short(f)); return i } // the code of a package is not read
    const text = ts.sys.readFile(f) ?? ""
    this.hash(n, this.short(f), text)
    if (f.endsWith(".json")) return i
    const has = ts.preProcessFile(text, true, false), to = new Set<number>(), on = (x: string | undefined) => { if (x !== undefined && (ts.sys.fileExists(x))) to.add(this.at(x, c)) }
    for (const s of has.importedFiles) for (const m of modes(c)) on(ts.resolveModuleName(s.fileName, f, c.options, ts.sys, c.cache, undefined, m).resolvedModule?.resolvedFileName)
    for (const r of has.referencedFiles) on(this.refers({ is: "path", text: r.fileName }, f, c))
    for (const r of has.typeReferenceDirectives) on(this.refers({ is: "types", text: r.fileName }, f, c))
    n.to = [...to]
    return i
  }

  /** What each file with these settings sees: the settings, each file that declares something for all, and the types that TypeScript looks for by itself. */
  private seenBy(c: Conf) {
    let out = this.everywhere.get(c)
    if (out) return out
    const dir = c.at ? dirname(c.at) : this.files.root
    for (let d = dir; ; d = dirname(d)) { this.folders.add(this.short(join(d, "node_modules/@types")) ); if (d === this.files.root || d === dirname(d)) break }
    const auto = (c.options.types ?? []).includes("*") ? ts.getAutomaticTypeDirectiveNames({ ...c.options, types: undefined }, { directoryExists: ts.sys.directoryExists, getDirectories: ts.sys.getDirectories, getCurrentDirectory: () => dir, readFile: ts.sys.readFile, fileExists: ts.sys.fileExists } as ts.ModuleResolutionHost) : []
    const types = [...auto, ...(c.options.types ?? []).filter(t => t !== "*")].map((t): [string, string | undefined] => [t, this.refers({ is: "types", text: t }, join(dir, "x.ts"), c)])
    const all = this.files.own.filter(u => this.files.confOf(u) === c && (this.said.of(u).ambient || this.files.describes(u) && this.files.beside(u)))
    this.everywhere.set(c, out = { text: digest(this.short(c.at), JSON.stringify(c.options).replaceAll(this.files.root, ""), ...types.map(([t, f]) => `${t} > ${f ? this.short(f) : ""}`)), roots: [] })
    out.roots = [...all.map(u => this.own(u)), ...types.flatMap(([, f]) => f === undefined ? [] : [this.at(f, c)])]
    return out
  }
}

const big = 2 ** 48
/** An import can lead to another file if the one that has it is a module. */
const modes = (c: Conf): ts.ResolutionMode[] => { const m = c.options.moduleResolution ?? 0, k = c.options.module ?? 0; return m >= ts.ModuleResolutionKind.Node16 && m < ts.ModuleResolutionKind.Bundler || k >= ts.ModuleKind.Node16 && k < ts.ModuleKind.Preserve ? [undefined, ts.ModuleKind.ESNext, ts.ModuleKind.CommonJS] : [undefined] }
/** The folder of the package that a file belongs to. */
function packageOf(f: string): string | undefined {
  const i = f.lastIndexOf("/node_modules/")
  if (i < 0) return
  const [a = "", b = ""] = f.slice(i + 14).split("/")
  return join(f.slice(0, i + 14), a.startsWith("@") ? `${a}/${b}` : a)
}
