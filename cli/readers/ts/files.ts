// Which files there are, the settings that each one is read with, and where an import leads. It asks no type.
import { execFileSync } from "node:child_process"
import { existsSync, readFileSync } from "node:fs"
import { basename, dirname, join, relative, resolve } from "node:path"
import ts from "typescript"
import type { Question } from "./pen.ts"

/** A tsconfig.json, or the settings for the files that none has. */
/** `folders`: where its own `include` and `files` look, from the root. `out`: where it writes. */
export type Conf = { at: string; options: ts.CompilerOptions; files: Set<string>; folders: string[]; out: string[]; error?: string; cache: ts.ModuleResolutionCache }

export const pages = [".vue", ".svelte", ".astro", ".mdx", ".html"]
const ends = [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ...pages]
export const isPage = (f: string) => pages.some(e => f.endsWith(e))
const source = [".ts", ".tsx", ".mts", ".cts"]
const isJs = (f: string) => /\.[cm]?jsx?$/.test(f)
const described = (f: string) => /\.d\.[cm]?ts$/.test(f)
/** A file that a tool wrote, such as a minified library, or a translation of Qt, which is XML. */
const isNoSource = (f: string, text: string) => /\.min\.[cm]?js$/.test(f) || isJs(f) && text.length > 20_000 && text.length / text.split("\n").length > 200 || f.endsWith(".ts") && /^\uFEFF?\s*<(\?xml|!DOCTYPE)/.test(text)

type Json = { [k: string]: unknown }
export const isJson = (x: unknown): x is Json => typeof x === "object" && x !== null
export const json = (f: string): Json => { try { const x: unknown = JSON.parse(readFileSync(f, "utf8")); return isJson(x) ? x : {} } catch { return {} } }

export class Files {
  root: string
  /** The source of the project, from the root. */
  own: string[]
  has: Set<string>
  private listed: string[]
  confs: Conf[] = []
  private whose = new Map<string, Conf>()
  private plain?: Conf
  private packages = new Map<string, { dir: string; exports: unknown }>()
  private found = new Map<string, { file?: string; missed: string[] }>()
  git = false
  private chains = new Map<Conf, string[]>()

  /** Each folder with a package.json that says whether others can import what is there. */
  private libraries = new Map<string, boolean>()
  /** Whether code outside of the project can import this file, by the nearest package.json that says so. `exports` can hide a file, and its functions get out as values all the same. */
  isLibrary(u: string): boolean { for (let d = dirname(u); ; d = dirname(d)) { const is = this.libraries.get(d); if (is !== undefined || d === ".") return is ?? false } }
  /** What others can import has one of these. A package without a name belongs to the folder above, and nobody outside can install a private one. */
  private says(dir: string, j: Json): boolean | undefined {
    if (j["private"] === true) return false
    if (["main", "module", "exports", "types", "typings", "files", "publishConfig"].some(k => k in j)) return true
    return typeof j["name"] === "string" ? ends.some(e => this.has.has(join(dir, `index${e}`))) : undefined
  }

  constructor(root: string) {
    this.root = root
    const all = this.listed = this.list().filter(f => !/(^|\/)(node_modules|testdata)\//.test(f))
    this.own = all.filter(f => ends.some(e => f.endsWith(e)) && existsSync(join(root, f)))
    this.has = new Set(this.own)
    for (const f of all) {
      if (basename(f) === "package.json") {
        const j = json(join(root, f))
        const is = this.says(dirname(f), j)
        if (is !== undefined) this.libraries.set(dirname(f), is)
        if (typeof j["name"] === "string") this.packages.set(j["name"], { dir: dirname(f), exports: j["exports"] ?? { ".": [j["types"] ?? j["typings"], j["main"]] } })
      } else if (basename(f) === "tsconfig.json" || f === "jsconfig.json") this.conf(join(root, f))
    }
    this.hidden()
  }

  /** What Git ignores and a tsconfig.json names all the same, as code that a tool makes: TypeScript compiles it. */
  private hidden(): void {
    const with_ = this.confs.filter(c => c.folders.length)
    if (!this.git || !with_.length) return
    const run = ["ls-files", "-z", "-o", "-i", "--exclude-standard", "--", ...source.map(e => `*${e}`), ...["node_modules", "testdata"].flatMap(d => [`:!${d}`, `:!**/${d}/**`])]
    let all: string[]
    try { all = execFileSync("git", ["-C", this.root, ...run], { maxBuffer: 2 ** 30, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] }).split("\0") } catch { return }
    this.ignored.push({ is: "command", run: ["git", ...run], dir: "" })
    for (const f of all) if (f && !described(f) && !this.has.has(f) && with_.some(c => c.files.has(f) && !c.out.some(o => f.startsWith(`${o}/`)))) { this.own.push(f); this.has.add(f) }
  }
  private ignored: Question[] = []

  /** What Git does not ignore, or what is there. */
  private list(): string[] {
    try {
      const out = execFileSync("git", ["-C", this.root, ...this.asksGit()], { maxBuffer: 2 ** 30, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] })
      this.git = true
      if (out) return out.split("\0").filter(Boolean)
    } catch { /* no Git */ }
    return ts.sys.readDirectory(this.root, [...ends, ".json"], ["**/node_modules", "**/dist", "**/build"], undefined).map(f => relative(this.root, f))
  }
  /** Of what Git knows, a file can be gone: `-d` lists those. */
  private asksGit(which = "-co", of = [...ends.map(e => `*${e}`), "*package.json", "*tsconfig*.json", "jsconfig.json", "*jest.config.json", "*vitest.*.json"]) { return ["ls-files", "-z", which, "--exclude-standard", "--", ...of] }
  /** All files with a name that ends so, and what the disk was asked for them. */
  named(ends: string[], is: (f: string) => boolean): { files: string[]; asked: Question[] } {
    return { files: this.listed.filter(f => is(f) && existsSync(join(this.root, f))), asked: this.git ? ["-co", "-d"].map(w => ({ is: "command", run: ["git", ...this.asksGit(w, ends.map(e => `*${e}*`))], dir: "" })) : this.asksIndex().filter(q => q.is === "folder") }
  }

  private conf(at: string): void {
    if (ts.sys.directoryExists(at)) at = join(at, "tsconfig.json")
    if (this.confs.some(c => c.at === at) || !existsSync(at)) return
    const bad: ts.Diagnostic[] = []
    const c = ts.getParsedCommandLineOfConfigFile(at, {}, { ...ts.sys, onUnRecoverableConfigFileDiagnostic: d => bad.push(d) })
    const why = [...bad, ...c?.errors ?? []].find(d => d.code !== 18003 && d.code !== 18002) // without files it only points at others
    this.confs.push(this.make(at, c?.options ?? {}, c?.fileNames ?? [], why && ts.flattenDiagnosticMessageText(why.messageText, " "), c && (c.raw?.include || c.raw?.files) ? [...Object.keys(c.wildcardDirectories ?? {}), ...(c.raw?.files ?? []).map((f: string) => dirname(resolve(dirname(at), f)))] : []))
    for (const r of c?.projectReferences ?? []) this.conf(r.path)
  }
  private make(at: string, o: ts.CompilerOptions, files: string[], error?: string, folders: string[] = []): Conf {
    const { tsBuildInfoFile: _, ...rest } = o
    const options = { ...rest, allowJs: true, checkJs: false, noEmit: true, skipLibCheck: true, composite: false, incremental: false, types: o.types ?? ["*"], plugins: [], ignoreDeprecations: "6.0", maxNodeModuleJsDepth: 0, allowNonTsExtensions: true }
    return { at, options, files: new Set(files.map(f => relative(this.root, f))), folders: folders.map(f => relative(this.root, f)), out: [o.outDir, o.declarationDir].flatMap(d => d && relative(this.root, d) ? [relative(this.root, d)] : []), error, cache: ts.createModuleResolutionCache(this.root, x => x, options) }
  }

  /** The settings of a file: those of the first tsconfig.json that has it, or of the nearest one. */
  confOf(f: string): Conf {
    let c = this.whose.get(f)
    if (c) return c
    c = this.confs.find(c => c.files.has(f))
    for (let d = dirname(f); !c; d = dirname(d)) {
      c = this.confs.find(c => dirname(relative(this.root, c.at)) === d)
      if (d === ".") break
    }
    c ??= this.plain ??= this.make("", { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler, jsx: ts.JsxEmit.Preserve }, [])
    this.whose.set(f, c)
    return c
  }

  read(f: string): string { return ts.sys.readFile(join(this.root, f)) ?? "" }

  /** The file that an import means, as a whole path. */
  resolve(spec: string, from: string, mode?: ts.ResolutionMode): string | undefined {
    return this.ask(spec, from, mode).file
  }
  private ask(spec: string, from: string, mode?: ts.ResolutionMode) {
    const conf = this.confOf(from)
    const k = `${conf.at}\0${dirname(from)}\0${spec}\0${mode ?? ""}`
    let r = this.found.get(k)
    if (!r) {
      const at = join(this.root, from)
      const m = ts.resolveModuleName(spec, at, conf.options, ts.sys, conf.cache, undefined, mode) as ts.ResolvedModuleWithFailedLookupLocations & { failedLookupLocations?: string[] }
      let file = m.resolvedModule?.resolvedFileName
      const missed = (m.failedLookupLocations ?? []).filter(f => !f.includes("/node_modules/"))
      if (/^\.\.?\//.test(spec) || !file) {
        const page = this.page(spec, from)
        if (page) file = join(this.root, page)
      }
      // A package of the project itself that has to be built is its source.
      const inside = file && !file.includes("/node_modules/") ? relative(this.root, file) : undefined
      if (!/^[./]/.test(spec) && (!file || inside && !inside.startsWith("..") && !this.has.has(inside))) file = this.source(spec) ?? file
      this.found.set(k, r = { file, missed })
    }
    return r
  }
  private page(spec: string, from: string): string | undefined {
    if (!isPage(spec)) return
    if (spec.startsWith(".")) { const f = join(dirname(from), spec); return this.has.has(f) ? f : undefined }
    for (const [k, [to = ""] = []] of Object.entries(this.confOf(from).options.paths ?? {})) {
      const c = this.confOf(from), pre = k.replace(/\*$/, "")
      if (!spec.startsWith(pre)) continue
      const f = relative(this.root, resolve((c.options as { pathsBasePath?: string }).pathsBasePath ?? c.options.baseUrl ?? dirname(c.at), to.replace("*", spec.slice(pre.length))))
      if (this.has.has(f)) return f
    }
  }
  /** `src/v2.ts` for `@shop/client/v2`, if its package.json has `./dist/v2.js` there. */
  private source(spec: string): string | undefined {
    const parts = spec.split("/"), p = this.packages.get(parts.splice(0, spec.startsWith("@") ? 2 : 1).join("/"))
    if (!p) return
    const key = [".", ...parts].join("/"), ex = p.exports
    const leaves = (e: unknown): string[] => typeof e === "string" ? [e] : isJson(e) ? Object.values(e).flatMap(leaves) : []
    for (const built of leaves(isJson(ex) && Object.keys(ex).some(k => k.startsWith(".")) ? ex[key] : key === "." ? ex : undefined)) {
      const stem = built.replace(/^\.\//, "").replace(/(\.d)?\.[cm]?[jt]sx?$/, "")
      for (const s of [stem, stem.replace(/^[^/]+\//, "src/")]) for (const e of [".ts", ".tsx", ".mts", ".js"]) { const f = join(p.dir, s + e); if (this.has.has(f)) return join(this.root, f) }
    }
  }

  /** What the disk was asked for the list of files and for their settings. */
  asksIndex(): Question[] {
    const out: Question[] = []
    if (this.git) for (const which of ["-co", "-d"]) out.push({ is: "command", run: ["git", ...this.asksGit(which)], dir: "" })
    else for (const d of new Set([".", ...this.listed.flatMap(f => { const all: string[] = []; for (let d = dirname(f); d !== "."; d = dirname(d)) all.push(d); return all })])) out.push({ is: "folder", path: d, ends: [...ends, ".json"] })
    const files = new Set(this.listed.filter(f => basename(f) === "package.json"))
    for (const c of this.confs) for (const f of this.chain(c)) files.add(f)
    for (const f of files) out.push({ is: "file", path: f })
    return [...out, ...this.ignored]
  }
  /** A tsconfig.json, and those that it extends. */
  private chain(c: Conf): string[] {
    const out: string[] = []
    const go = (at: string): void => {
      const f = at.startsWith(this.root + "/") ? at.slice(this.root.length + 1) : at
      if (out.includes(f)) return
      out.push(f)
      const up: unknown = ts.readConfigFile(at, ts.sys.readFile).config?.extends
      for (const x of Array.isArray(up) ? up : [up]) if (typeof x === "string") { const to = ts.nodeModuleNameResolver(x, at, { moduleResolution: ts.ModuleResolutionKind.Node10, resolveJsonModule: true }, ts.sys).resolvedModule?.resolvedFileName ?? resolve(dirname(at), x.endsWith(".json") ? x : `${x}.json`); if (to.endsWith(".json")) go(to) }
    }
    if (c.at) go(c.at)
    return out
  }

  /** What the disk was asked for the steps of this file. What is behind its imports is in its word of `Behind`. */
  asked(f: string, specs: Iterable<string>): Question[] {
    const out: Question[] = [{ is: "file", path: f }]
    const short = (p: string) => p.startsWith(this.root + "/") ? p.slice(this.root.length + 1) : p
    const seen = new Set<string>()
    const put = (q: Question & { path: string }) => { const k = `${q.is} ${q.path}`; if (!seen.has(k)) { seen.add(k); out.push(q) } }
    for (let d = dirname(f); ; d = dirname(d)) {
      put({ is: "file", path: join(d, "package.json") })
      if (this.libraries.has(d)) for (const e of ends) put({ is: "there", path: join(d, `index${e}`) })
      if (this.libraries.has(d) || d === ".") break
    }
    const c = this.confOf(f)
    for (const f of this.chains.get(c) ?? this.chains.set(c, this.chain(c)).get(c)!) put({ is: "file", path: f })
    for (const s of specs) {
      const r = this.ask(s, f)
      for (const m of r.missed) put({ is: "there", path: short(m) })
      // A package can be in each folder above, and the first one counts. It can be a link, as in a workspace, and then the file that is found does not say where it stood. If nothing is
      // found, one that is installed later is an answer, and then it matters too if there are packages at all.
      if (!/^[./]/.test(s)) for (let d = dirname(f); ; d = dirname(d)) {
        const at = join(d, "node_modules", ...s.split("/").slice(0, s.startsWith("@") ? 2 : 1))
        put({ is: "there", path: at })
        if (!r.file) put({ is: "there", path: join(d, "node_modules") })
        else if (existsSync(join(this.root, at))) { put({ is: "real", path: at }); break }
        if (d === ".") break
      }
      if (!r.file) continue
      const i = r.file.lastIndexOf("/node_modules/")
      if (i >= 0) { const [a = "", b = ""] = r.file.slice(i + 14).split("/"); put({ is: "file", path: short(`${r.file.slice(0, i)}/node_modules/${a.startsWith("@") ? `${a}/${b}` : a}/package.json`) }) }
    }
    return out
  }

  /** The text that is code, each letter at its place, and what it is written in. Nothing if it is no source. */
  code(f: string): { text: string; kind: ts.ScriptKind; rest: string } | undefined {
    const all = this.read(f)
    if (!isPage(f)) return isNoSource(f, all) ? undefined : { text: all, kind: ts.ScriptKind.Unknown, rest: "" }
    const keep: [number, number][] = []
    let kind = ts.ScriptKind.TS
    for (const m of f.endsWith(".mdx") ? all.matchAll(/^(?:import|export)\b.*$/gm) : all.matchAll(/<script\b([^>]*)>([\s\S]*?)<\/script\s*>/gi)) {
      const body = m[2] ?? m[0], start = m.index + m[0].indexOf(body, m[1] === undefined ? 0 : m[1].length + 8)
      if (/\btype\s*=\s*["']?(?!module|text\/(java|type)script|application\/javascript)/i.test(m[1] ?? "")) continue
      if (/\blang\s*=\s*["']?[jt]sx/.test(m[1] ?? "")) kind = ts.ScriptKind.TSX
      keep.push([start, start + body.length])
    }
    const top = f.endsWith(".astro") ? /^\s*---\r?\n([\s\S]*?)\r?\n---/.exec(all) : null
    if (top) keep.push([top[0].indexOf(top[1]!), top[0].indexOf(top[1]!) + top[1]!.length])
    keep.sort((a, b) => a[0] - b[0])
    const blank = (s: string) => s.replace(/[^\r\n]/g, " ")
    let text = "", rest = "", i = 0
    for (const [a, b] of keep) { if (a < i) continue; text += blank(all.slice(i, a)) + all.slice(a, b); rest += all.slice(i, a); i = b }
    return { text: text + blank(all.slice(i)), kind, rest: rest + all.slice(i) }
  }

  describes(f: string) { return described(f) }
  /** The code that a description stands next to. */
  beside(f: string): string | undefined {
    if (!described(f)) return
    const s = f.replace(/\.d\.[cm]?ts$/, "")
    return [".js", ".mjs", ".cjs", ".jsx"].map(e => s + e).find(x => this.has.has(x))
  }
  /** Has the project a package of this name, or a path of its own that looks like one? */
  isOwnPackage(spec: string) { return this.packages.has(spec.split("/").slice(0, spec.startsWith("@") ? 2 : 1).join("/")) || spec.startsWith("@/") }
  installed(): boolean { return this.hasPackages ??= existsSync(join(this.root, "node_modules")) || [...this.packages.values()].some(p => existsSync(join(this.root, p.dir, "node_modules"))) }
  private hasPackages?: boolean
}
