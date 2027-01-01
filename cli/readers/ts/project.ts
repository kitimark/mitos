// The files that are asked for, with TypeScript's checker. It is made for what is asked, and let go when it has grown.
import { readFileSync, readdirSync } from "node:fs"
import { dirname, join } from "node:path"
import ts from "typescript"
import { Runners } from "./alone.ts"
import { Said, bare, loads } from "./facts.ts"
import { type Conf, Files } from "./files.ts"
import { Names, stem } from "./names.ts"
import type { Name } from "./pen.ts"

const K = ts.SyntaxKind, F = ts.SymbolFlags, T = ts.TypeFlags
export type FnNode = ts.FunctionLikeDeclaration
/** `hidden`: a part `#x`. No key that is computed, no list of the parts and no code outside of the class gets to it. */
export type Key = { name: string, hidden?: true } | { index: number } | { numeric: boolean } // the last one: which one is not known
export const isFn = (n: ts.Node | undefined): n is FnNode => !!n && ts.isFunctionLike(n) && "body" in n && !!n.body
const keyed = (s: string): Key => /^(0|[1-9]\d{0,8})$/.test(s) ? { index: +s } : { name: s }

const language = new Map<string, ts.SourceFile | undefined>() // the files of the language itself, for more than one project

export class Project {
  files: Files
  said: Said
  root: string
  program!: ts.Program
  checker!: ts.TypeChecker
  /** What was asked about all files, for the file that is written now. */
  rests = new Set<string>()
  runners: Runners
  private conf?: Conf
  private roots = new Set<string>()
  private trees = new Map<string, ts.SourceFile | undefined>()
  private fns = new WeakMap<ts.SourceFile, Map<ts.Node, Name>>()
  private ambient?: string[]
  private limit = 0

  constructor(root: string) { this.root = root; this.files = new Files(root); this.said = new Said(this.files); this.runners = new Runners(this.files, this.said) }

  /** Gets ready to read these files, which have the same settings. */
  open(conf: Conf, us: string[]) {
    const other = conf !== this.conf
    if (other) { this.conf = conf; this.roots = new Set(); this.trees = new Map(); this.program = undefined! }
    this.ambient ??= this.files.own.filter(u => this.said.of(u).ambient || this.files.describes(u) && this.files.beside(u))
    const need = [...us, ...this.ambient.filter(u => this.files.confOf(u) === conf)]
    for (const u of us) for (const s of this.said.of(u).specs) { const t = this.said.target(u, s); if (t) { need.push(t); const c = this.files.beside(t); if (c) need.push(c) } }
    const grown = this.program && process.memoryUsage().heapUsed > this.limit
    if (this.program && !grown && need.every(u => this.sourceOf(u))) return
    for (const u of need) this.roots.add(join(this.root, u))
    const old = grown ? undefined : this.program
    this.program = undefined!; this.checker = undefined!
    this.program = ts.createProgram({ rootNames: [...this.roots], options: conf.options, host: this.host(conf), oldProgram: old })
    this.checker = this.program.getTypeChecker()
    this.limit = process.memoryUsage().heapUsed + room
  }

  private host(conf: Conf): ts.CompilerHost {
    const host = ts.createCompilerHost(conf.options, true)
    const lib = dirname(ts.getDefaultLibFilePath(conf.options)), plain = host.getSourceFile
    host.jsDocParsingMode = ts.JSDocParsingMode.ParseForTypeInfo
    host.getSourceFile = (f, o, ...r) => {
      const key = `${f} ${typeof o === "object" ? `${o.languageVersion} ${o.impliedNodeFormat}` : o}`
      const trees = dirname(f) === lib ? language : this.trees
      if (!trees.has(key)) {
        const u = this.unitAt(f), c = u === undefined ? undefined : this.files.code(u)
        trees.set(key, u !== undefined ? ts.createSourceFile(f, c?.text ?? "", typeof o === "object" ? { ...o, jsDocParsingMode: host.jsDocParsingMode } : o, true, c?.kind) : plain(f, o, ...r))
      }
      return trees.get(key)
    }
    host.resolveModuleNameLiterals = (specs, from, redirect, options, sf) => specs.map(l => {
      const mode = ts.getModeForUsageLocation(sf, l, options), u = this.unitAt(from)
      if (u === undefined) return ts.resolveModuleName(l.text, from, options, host, conf.cache, redirect, mode)
      const file = this.files.resolve(l.text, u, mode)
      const extension = (/\.d\.[cm]?ts$|\.[^./]+$/.exec(file ?? "")?.[0] ?? ".ts") as ts.Extension
      return { resolvedModule: file === undefined ? undefined : { resolvedFileName: file, extension: /^\.(vue|svelte|astro|mdx|html)$/.test(extension) ? ts.Extension.Ts : extension, isExternalLibraryImport: file.includes("/node_modules/") } }
    })
    return host
  }

  // ---- files
  private unitAt(f: string): string | undefined {
    const u = f.startsWith(this.root + "/") ? f.slice(this.root.length + 1) : undefined
    return u !== undefined && this.files.has.has(u) ? u : undefined
  }
  unitOf(f: ts.SourceFile) { return this.unitAt(f.fileName) }
  sourceOf(u: string) { return this.program?.getSourceFile(join(this.root, u)) }
  isOwn(n: ts.Node) { return this.unitOf(n.getSourceFile()) !== undefined }
  /** Is this written by others, so that only its type is known? */
  outside(d: ts.Node | undefined): boolean { return !!d && !this.isOwn(d) }
  /** Is its code in the project? */
  isCode(n: ts.Node) { const f = n.getSourceFile(); return !f.isDeclarationFile && this.unitOf(f) !== undefined }

  /** What stands in front of the names of a file: its path without the ending, if no other file has the same. */
  shownOf(u: string): string {
    if (!this.twice) { const once = new Set<string>(); this.twice = new Set(); for (const f of this.files.own) { const s = stem(f); if (once.has(s)) this.twice.add(s); once.add(s) } }
    return this.twice.has(stem(u)) ? u : stem(u)
  }
  private twice?: Set<string>
  namesOf(f: ts.SourceFile): Names | undefined {
    let n = this.named.get(f)
    const u = this.unitOf(f)
    if (!n && u !== undefined) this.named.set(f, n = new Names(this, f, u))
    return n
  }
  private named = new WeakMap<ts.SourceFile, Names>()

  // ---- what the other files say
  any(kind: "makes" | "hooks" | "writes" | "apart" | "free" | "shared" | "names" | "way", w: string): boolean { this.rests.add(kind === "way" ? w : `${kind} ${w}`); return this.said.any(kind, w) }
  makes(w: string) { return this.any("makes", w) }
  hooks(w: string) { return this.any("hooks", w) }
  writes(w: string) { return this.any("writes", w) }

  /** The names of all functions of a file. Each ends with the name that the source gives it. */
  fn(n: ts.Node): Name {
    const f = n.getSourceFile()
    let all = this.fns.get(f)
    if (!all) this.fns.set(f, all = this.names(f, this.unitOf(f) ?? ""))
    return all.get(n)!
  }
  private names(f: ts.SourceFile, u: string) {
    const used = new Set<string>(), all = new Map<ts.Node, Name>()
    const go = (n: ts.Node, at: string) => {
      const line = () => f.getLineAndCharacterOfPosition(n.getStart(f)).line + 1
      if (isFn(n) || ts.isClassLike(n)) {
        const word = nameIn(n)
        let t = `${at}.${word || "function"}`
        if (!word || used.has(t)) t = `${at}.${line()}:${n.getStart(f)}.${word || "function"}`
        used.add(t)
        all.set(n, { unit: u, word: word || `default ${u}`, text: t })
        at = t
      } else if (ts.isModuleDeclaration(n)) at = `${at}.${n.name.text}`
      ts.forEachChild(n, c => go(c, at))
    }
    go(f, u)
    all.set(f, { unit: u, word: `module ${u}`, text: `${u} module` })
    return all
  }

  // ---- names of parts
  keyOfName(n: ts.PropertyName | ts.BindingName): Key {
    if (ts.isPrivateIdentifier(n)) return { name: n.text, hidden: true }
    if (ts.isIdentifier(n)) return { name: n.text }
    if (ts.isComputedPropertyName(n)) return this.key(n.expression)
    if (ts.isStringLiteralLike(n) || ts.isNumericLiteral(n)) return keyed(n.text)
    return { numeric: false }
  }
  /** Which part `x[e]` is. A type is not asked for the text, since a cast can say what is not so. */
  key(e: ts.Expression, deep = 0): Key {
    const b = bare(e) as ts.Expression
    if (ts.isStringLiteralLike(b) || ts.isNumericLiteral(b)) return keyed(b.text)
    if (ts.isPropertyAccessExpression(b) && ts.isIdentifier(b.expression) && b.expression.text === "Symbol" && this.outside(this.symbol(b.expression)?.valueDeclaration)) return { name: `@@${b.name.text}` }
    const t = this.checker.getTypeAtLocation(b)
    if (t.flags & T.UniqueESSymbol && t.symbol) {
      const d = t.symbol.valueDeclaration
      return { name: this.outside(d) ? `@@${t.symbol.name}` : `@@${d ? this.at(d) : t.symbol.name}` }
    }
    const s = deep < 5 && (ts.isIdentifier(b) || ts.isPropertyAccessExpression(b)) ? this.symbol(b) : undefined
    const d = s?.valueDeclaration
    if (d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) return this.key(d.initializer, deep + 1)
    if (d && ts.isEnumMember(d)) { const v = this.checker.getConstantValue(d); if (v !== undefined) return keyed(String(v)) }
    return { numeric: !!(t.flags & T.NumberLike) }
  }
  private at(n: ts.Node) { return `${this.unitOf(n.getSourceFile())}:${n.getStart()}` }

  /** What a name means, through imports, and through a description to the code next to it. */
  symbol(n: ts.Node): ts.Symbol | undefined {
    return this.meant(ts.isShorthandPropertyAssignment(n.parent) && n.parent.name === n ? this.checker.getShorthandAssignmentValueSymbol(n.parent) : ts.isExportSpecifier(n.parent) ? this.checker.getExportSpecifierLocalTargetSymbol(n as ts.Identifier) : this.checker.getSymbolAtLocation(n))
  }
  meant(s: ts.Symbol | undefined): ts.Symbol | undefined {
    if (s && s.flags & F.Alias) s = this.checker.getAliasedSymbol(s)
    const f = s?.declarations?.[0]?.getSourceFile()
    if (s && f?.isDeclarationFile && !this.outside(s.declarations![0])) {
      const code = this.code(f)
      const m = code && this.checker.getSymbolAtLocation(code)
      if (m) return this.meant(this.checker.getExportsOfModule(m).find(x => x.name === s.name)) ?? s
    }
    return s
  }
  private language?: Set<string>
  /** Has an object that each program has, such as a list, a method with this name? */
  ofLanguage(name: string): boolean {
    if (!this.language) {
      this.language = new Set(["__lookupGetter__", "__lookupSetter__", "__defineGetter__", "__defineSetter__", "__proto__"]) // no description has these
      // Of each version, since the program can run where there is more than its settings say.
      const dir = dirname(ts.getDefaultLibFilePath({}))
      for (const f of readdirSync(dir)) if (/^lib\.es.*\.d\.ts$/.test(f)) for (const m of readFileSync(join(dir, f), "utf8").matchAll(/^ {4}(\w+)[(<]/gm)) this.language.add(m[1]!)
    }
    return this.language.has(name)
  }
  private values?: Map<string, string[]>
  /** The types of the language with a method of this name that a value without a type can have: `map` of a list, `get` of a map. Without one, only the name is known. */
  languageTypes(name: string): string[] {
    if (!this.values) {
      this.values = new Map()
      const of = new Set(["Array", "String", "Map", "Set", "WeakMap", "WeakSet", "WeakRef", "Promise", "RegExp", "Date", "Function", "CallableFunction", "IteratorObject", "Generator", "Object", "Number", "Symbol", "Error"])
      const dir = dirname(ts.getDefaultLibFilePath({}))
      for (const f of readdirSync(dir)) if (/^lib\.es.*\.d\.ts$/.test(f)) for (const t of readFileSync(join(dir, f), "utf8").matchAll(/^ *interface (\w+)[^\n]*\{\r?\n([^]*?)^ *\}/gm)) if (of.has(t[1]!))
        for (const m of t[2]!.matchAll(/^ {4,8}(\w+)[(<]/gm)) { const l = this.values.get(m[1]!) ?? []; if (!l.includes(t[1]!)) this.values.set(m[1]!, [...l, t[1]!]) }
    }
    return this.values.get(name) ?? []
  }
  /** The name of something of a library: the package and the symbol, `react.useState`. What each program has is in `js`, as `js.ObjectConstructor.assign`. */
  outer(s: ts.Symbol, word: string): Name {
    const q = this.checker.getFullyQualifiedName(s), file = s.declarations?.[0]?.getSourceFile().fileName ?? "", i = file.lastIndexOf("/node_modules/")
    const [a = "", b = ""] = i < 0 ? [] : file.slice(i + 14).split("/"), pkg = (a.startsWith("@") && a !== "@types" ? `${a}/${b}` : a === "@types" ? b.replace(/^(.+)__/, "@$1/") : a)
    const m = /^"([^"]*)"\.?(.*)$/s.exec(q), own = m?.[1]!.includes("/node_modules/") || m?.[1]!.startsWith("/")
    const lib = this.program.getSourceFile(file) && this.program.isSourceFileDefaultLibrary(this.program.getSourceFile(file)!)
    return { unit: "library", word, text: `library ${[m && !own ? m[1]!.replace(/^node:/, "") : lib || pkg === "node" ? "js" : pkg, m ? m[2] : q].filter(Boolean).join(".")}` }
  }
  private code(f: ts.SourceFile) { const c = this.files.beside(this.unitOf(f) ?? ""); return c === undefined ? undefined : this.sourceOf(c) }

  moduleOf(s: ts.Node, from: ts.SourceFile): ts.SourceFile | undefined {
    const u = this.unitOf(from), t = u !== undefined && ts.isStringLiteralLike(s) ? this.said.target(u, s.text) : undefined
    const f = t === undefined ? undefined : this.sourceOf(t)
    return f?.isDeclarationFile ? this.code(f) : f
  }

  /** `express.default().get`, if this comes out of a package that has no types or is not here. Then it is code of that package, as it is with types. */
  ofPackage(e: ts.Node, deep = 8): string | undefined {
    e = bare(e)
    if (!deep) return
    const on = (x: ts.Node, more = "") => { const t = this.ofPackage(x, deep - 1); return t === undefined ? undefined : t + more }
    const load = loads(e)
    if (load) return this.packageAt(load, e.getSourceFile(), "default")
    if (ts.isPropertyAccessExpression(e)) return this.checker.getSymbolAtLocation(e.name) ? undefined : on(e.expression, `.${e.name.text}`)
    if (ts.isElementAccessExpression(e)) return on(e.expression, "[]")
    if (ts.isCallExpression(e)) return on(e.expression, "()")
    if (ts.isNewExpression(e) || ts.isAwaitExpression(e)) return on(e.expression)
    if (ts.isQualifiedName(e)) return on(e.left, `.${e.right.text}`)
    if (!ts.isIdentifier(e)) return
    const d = this.checker.getSymbolAtLocation(e)?.declarations?.[0]
    if (!d) return
    if ((ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isPropertyDeclaration(d)) && d.type) return ts.isTypeReferenceNode(d.type) ? on(d.type.typeName) : undefined
    if (ts.isVariableDeclaration(d)) return d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const ? on(d.initializer) : undefined
    if (ts.isBindingElement(d)) { const v = d.parent.parent, k = d.propertyName ?? d.name; return ts.isVariableDeclaration(v) && v.initializer && ts.isIdentifier(k) ? on(v.initializer, `.${k.text}`)?.replace(/\.default(?=\.[^.]+$)/, "") : undefined }
    const i = ts.findAncestor(d, ts.isImportDeclaration)
    return i && !this.meant(this.checker.getSymbolAtLocation(e))?.declarations ? this.packageAt(i.moduleSpecifier, d.getSourceFile(), ts.isImportSpecifier(d) ? (d.propertyName ?? d.name).text : "default") : undefined
  }
  private packageAt(s: ts.Node, f: ts.SourceFile, part: string): string | undefined {
    return ts.isStringLiteralLike(s) && !/^[./#~]/.test(s.text) && !this.files.isOwnPackage(s.text) && !this.moduleOf(s, f) ? `${s.text.replace(/^node:/, "")}.${part}` : undefined
  }

  pragma(f: ts.SourceFile, n: string) { return new RegExp(`@${n}\\s+(\\S+)`).exec(f.text.slice(0, f.statements[0]?.getStart(f) ?? 0))?.[1] }
  jsxSource(f: ts.SourceFile) { return this.pragma(f, "jsxImportSource") ?? this.program.getCompilerOptions().jsxImportSource }
  /** The file in the project that makes the elements of JSX, if the options or the file name one. */
  jsxModule(f: ts.SourceFile): ts.SourceFile | undefined {
    const s = this.jsxSource(f)
    return s ? this.moduleOf(ts.factory.createStringLiteral(`${s}/jsx-runtime`), f) : undefined
  }
}

/** With so much more the checker starts again. It keeps each expression and each type that it was asked for. */
const room = 400 * 2 ** 20

/** The name that the source gives to a function or a class. */
export function nameIn(n: ts.Node): string {
  if (ts.isConstructorDeclaration(n)) return "constructor"
  const d = (n as ts.NamedDeclaration).name
  if (d) return ts.isIdentifier(d) || ts.isPrivateIdentifier(d) || ts.isStringLiteralLike(d) || ts.isNumericLiteral(d) ? d.text : d.getText()
  let p = n.parent
  while (bare(p) !== p) p = p.parent
  if ((ts.isVariableDeclaration(p) || ts.isPropertyAssignment(p) || ts.isPropertyDeclaration(p)) && ts.isIdentifier(p.name)) return p.name.text
  if (ts.isBinaryExpression(p) && p.operatorToken.kind === K.EqualsToken && bare(p.right) === n) { const l = bare(p.left); if (ts.isIdentifier(l)) return l.text; if (ts.isPropertyAccessExpression(l)) return l.name.text }
  return ""
}
