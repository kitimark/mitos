// What the text of each file says without types: its words, its imports, and which parts of objects it makes, writes and reads. No tree is kept.
import { basename, join } from "node:path"
import ts from "typescript"
import { type Files } from "./files.ts"
import { isTest } from "./names.ts"
import { Behind, behindWord, digest } from "./behind.ts"
import { objects, shape, spot } from "./shape.ts"

const K = ts.SyntaxKind
/** A part by a text, `=run`, or by a name that stands for a text somewhere, `?KEY`. */
type Key = `=${string}` | `?${string}` | undefined
/** `free`: a name that the file uses and does not declare. `shared`: a part that it gives to the prototype of a library. `names`: what has a name
 * that somebody can ask for. */
type Kind = "makes" | "hooks" | "writes" | "apart" | "free" | "shared" | "names"
/** What is exported as `name`: a thing with this word, the same export of another file, or that file as a whole. */
type Export = { name: string; word: string; from?: string; whole?: boolean }
export type Facts = {
  words: Uint32Array
  says: Record<Kind, Set<Key>>
  ways: Set<string>
  /** What an import or an export calls by another name. */
  exports: Export[]
  stars: string[]
  imports: { from: string; name?: string; as?: string }[]
  specs: Set<string>
  consts: [string, Key][]
  /** What a member holds that the file declares or imports at its top under another name: `f` and `target` for `{ f: target }`. */
  also: [string, string][]
  /** The names in quotes that look like a file of tests, as in `import("./orders.test")`. */
  tests: string[]
  /** The same for a variable at the top. */
  holds: [string, string][]
  /** Variables that get another value later. */
  sets: Set<string>
  /** Others see what it declares without an import. */
  ambient: boolean
  rest: string
  /** What other files can see of it, as a hash, and the files and the packages that `/// <reference` names. */
  shape: string
  refers: { is: "path" | "types"; text: string }[]
}

const word = /[\p{ID_Start}$_][\p{ID_Continue}$]*/gu
export const isAssign = (k: ts.SyntaxKind) => k >= K.FirstAssignment && k <= K.LastAssignment
/** Without what has no effect when the program runs. */
export function bare(e: ts.Node): ts.Node {
  while (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e) || ts.isNonNullExpression(e) || ts.isTypeAssertionExpression(e) || ts.isExpressionWithTypeArguments(e)) e = e.expression
  return e
}
/** What `require("x")` or `import("x")` loads. */
export const loads = (e: ts.Node): ts.Expression | undefined => ts.isCallExpression(e) && (e.expression.kind === K.ImportKeyword || ts.isIdentifier(e.expression) && e.expression.text === "require") ? e.arguments[0] : undefined
/** What `require("x")` loads. */
export const required = (e: ts.Node): ts.StringLiteralLike | undefined => { const s = loads(e); return s && ts.isStringLiteralLike(s) && (e as ts.CallExpression).expression.kind !== K.ImportKeyword ? s : undefined }
/** What a comment right before a thing says with a tag and a name: `@generated from rpc shop.Orders.Get` gives `@generated from rpc` and the name. */
export const tags = (comment: string): [string, string][] => [...comment.matchAll(tag)].map(m => [m[1]!.trim(), m[2]!])
const tag = /^[ \t/*]*(@\w+(?:[ \t]+\w+)*:?)[ \t]+([\w$]+(?:[./][\w$]+)+)[ \t]*(?:\*\/)?[ \t]*\r?$/gm
/** The same for a name without its front, which the comment of the type around it has: `@generated from protobuf rpc: Get(…)` below `@generated from protobuf service shop.Orders`. The two tags
 * are the same but for their last word, so no other comment is meant. */
export const tagsIn = (around: string, comment: string): [string, string][] => {
  const outer = tags(around)
  return outer.length ? [...comment.matchAll(short)].flatMap(m => outer.flatMap(([w, n]): [string, string][] => front(w) && front(w) === front(m[1]!) && w !== m[1] ? [[m[1]!.trim(), `${n}.${m[2]}`]] : [])) : []
}
const short = /^[ \t/*]*(@\w+(?:[ \t]+\w+)*:?)[ \t]+([\w$]+)(?:\(.*)?[ \t]*(?:\*\/)?[ \t]*\r?$/gm
const front = (tag: string) => tag.trim().split(/\s+/).slice(0, -1).join(" ")
/** Does this bring the parts of another object? */
export const inherits = (p: ts.Node) => ts.isSpreadAssignment(p) || ts.isPropertyAssignment(p) && !ts.isComputedPropertyName(p.name) && p.name.getText().includes("__proto__")
/** What a file has of steps that others have to know. The first word is the one of each file with a step `store`. */
export const ways = { part: "a store", key: "a part by its key =", tag: "a tag with a name", accessor: "an accessor", loads: "loads what it does not say", merged: "a namespace that is a function too" }

/** What the language asks an object for by itself. */
const byLanguage = new Set(["then", "next", "return", "throw", "value", "done", "toString", "valueOf", "toJSON", "constructor", "exec", "flags", "length", "size", "has", "keys"])

export class Said {
  private all = new Map<string, Facts>()
  private has?: Set<string>
  private ids = new Map<string, number>()
  private consts = new Map<string, Key[]>()
  private default?: Set<string>
  files: Files
  behind: Behind
  constructor(files: Files) { this.files = files; this.behind = new Behind(files, this) }

  of(u: string): Facts {
    let f = this.all.get(u)
    if (!f) this.all.set(u, f = read(this.files, u, w => this.id(w)))
    return f
  }
  /** Does any file of the project say this? */
  any(kind: Kind | "way", w: string): boolean {
    if (!this.has) {
      for (const u of this.files.own) for (const [n, k] of this.of(u).consts) { const l = this.consts.get(n); if (l) l.push(k); else this.consts.set(n, [k]) }
      const has = this.has = new Set()
      for (const u of this.files.own) for (const w of this.saysOf(u)) has.add(w)
    }
    return this.has.has(kind === "way" ? w : `${kind} ${w}`)
  }
  private *saysOf(u: string): Iterable<string> {
    const f = this.of(u)
    yield* f.ways
    for (const kind of ["makes", "hooks", "writes", "apart", "free", "shared", "names"] as const) for (const k of f.says[kind]) for (const t of this.texts(k)) yield `${kind} ${t}`
  }
  /** Each text that this can be, also through other names. */
  private texts(k: Key): Iterable<string> {
    if (!k || k[0] === "=") return k ? [k.slice(1)] : []
    let out = this.known.get(k)
    if (!out) {
      this.known.set(k, out = new Set())
      const all = new Set<Key>([k])
      for (const x of all) if (x?.[0] === "=") out.add(x.slice(1)); else if (x) for (const y of this.consts.get(x.slice(1)) ?? []) all.add(y)
    }
    return out
  }
  private known = new Map<Key, Set<string>>()

  private others?: Map<string, Map<string, Set<string>>>
  /** What the members and the exports of a file hold, if that has another name of its own. An import is followed to what it is. */
  private othersOf(u: string): Map<string, Set<string>> {
    const f = this.of(u), out = new Map<string, Set<string>>()
    // A module as a whole is no function that somebody can call, but for what CommonJS gives.
    const handed = (from: string, name: string) => {
      const t = this.target(u, from), ws = new Set([name])
      if (t) { const e = this.exported(t, name); for (const w of e.words) ws.add(w); for (const m of e.wholes) for (const w of this.exported(m, "export=").words) ws.add(w) }
      return ws
    }
    const means = (w: string) => {
      const ws = new Set([w])
      for (const x of ws) { for (const [a, b] of f.holds) if (a === x) ws.add(b); for (const i of this.importsAs(u, x)) if (i.name !== undefined) for (const y of handed(i.from, i.name)) ws.add(y) }
      return ws
    }
    const put = (a: string, ws: Iterable<string>) => { for (const b of ws) if (a !== b && b !== "default") { const s = out.get(a); if (s) s.add(b); else out.set(a, new Set([b])) } }
    for (const [a, b] of f.also) put(a, means(b))
    for (const e of f.exports) if (!e.whole) put(e.name, e.from === undefined ? means(e.word) : handed(e.from, e.word))
    return out
  }
  /** One word for all that a name holds in a file, so it is another word if that changes. */
  private static also(w: string, to: Set<string>) { return `also ${w} = ${[...to].sort().join()}` }
  /** The names of what a member or an export with this name can hold, and the words that this rests on. */
  also(w: string, rests: Set<string>): Set<string> {
    if (!this.others) { this.others = new Map(); for (const u of this.files.own) for (const [a, to] of this.othersOf(u)) { const m = this.others.get(a); if (m) m.set(u, to); else this.others.set(a, new Map([[u, to]])) } }
    const out = new Set([w])
    rests.add(`also ${w}`)
    for (const to of this.others.get(w)?.values() ?? []) { rests.add(Said.also(w, to)); for (const y of to) out.add(y) }
    return out
  }
  target(u: string, spec: string): string | undefined {
    const at = this.files.resolve(spec, u)
    if (!at?.startsWith(this.files.root + "/")) return
    const f = at.slice(this.files.root.length + 1)
    return this.files.has.has(f) ? f : undefined
  }

  /** Whether code outside of the project can get what this file exports: its package says so, or code of such a package imports it. */
  isOutside(u: string): boolean {
    if (!this.outside) {
      this.outside = new Set(this.files.own.filter(v => this.files.isLibrary(v) && !isTest(v, this.of(v).specs)))
      for (const v of this.outside) for (const t of this.targets(v)) this.outside.add(t)
    }
    return this.outside.has(u)
  }
  private outside?: Set<string>
  /** The files that this one imports, each with the code that it describes. */
  /** What a file says about a test with this name, and the same with all that it says. */
  static test(f: Facts, name: string): string[] { return [`names the test ${name}`, `names the test ${name} = ${f.tests.filter(t => basename(t) === name).sort().join()}`] }
  targets(u: string): string[] { return [...this.of(u).specs].flatMap(s => { const t = this.target(u, s), c = t && this.files.beside(t); return [t, c].filter(x => x !== undefined && x !== "") }) as string[] }

  private id(w: string): number { let i = this.ids.get(w); if (i === undefined) this.ids.set(w.length < 20 ? w : (w = ` ${w}`.slice(1)), i = this.ids.size); return i }
  private more = new Map<string, Set<string>[]>()
  /** Which of these words a file has. */
  having(u: string, list: string[]): string[] {
    let m = this.more.get(u)
    if (!m) this.more.set(u, m = this.words(u))
    return list.filter(w => { if (w.startsWith(behindWord)) return w === this.behind.word(u); const i = this.ids.get(w); return m.some(x => x.has(w)) || i !== undefined && this.of(u).words.includes(i) })
  }

  /** Besides the words of the source: what it says, and the words of each thing of another file that it can name without its name: a default export, another name, a module as a whole. */
  private words(u: string): Set<string>[] {
    this.any("way", "")
    const f = this.of(u), ws = new Set(this.saysOf(u)), all = [ws], wholes = new Set<string>()
    const take = (from: string, name?: string) => { const t = this.target(u, from); if (t) { if (name === undefined) all.push(this.whole(t)); else { const e = this.exported(t, name); for (const w of e.words) ws.add(w); for (const m of e.wholes) wholes.add(m) } } }
    for (const t of f.tests) for (const w of Said.test(f, basename(t))) ws.add(w)
    for (const t of this.targets(u)) { ws.add(`module ${t}`); if (this.isOutside(u)) ws.add(`outside ${t}`) }
    for (const [a, to] of this.othersOf(u)) { ws.add(`also ${a}`); ws.add(Said.also(a, to)) }
    for (const i of f.imports) take(i.from, i.name)
    for (const e of f.exports) { ws.add(e.word); if (e.from !== undefined) take(e.from, e.whole ? undefined : e.word) }
    for (const s of f.stars) take(s)
    if (f.says.apart.has("=default")) {
      if (!this.default) { this.default = new Set(); for (const o of this.files.own) { const e = this.exported(o, "default"); for (const w of e.words) this.default.add(w); for (const m of e.wholes) for (const w of this.whole(m)) this.default.add(w) } }
      all.push(this.default)
    }
    // The words of a module as a whole are kept once, and not copied for each name that leads to it.
    for (const m of wholes) all.push(this.whole(m))
    return all
  }
  /** The file, and those that it hands on with `export *`. */
  private stars(u: string): Set<string> {
    let all = this.starred.get(u)
    if (!all) { this.starred.set(u, all = new Set([u])); for (const v of all) { const c = this.files.beside(v); if (c) all.add(c); for (const s of this.of(v).stars) { const t = this.target(v, s); if (t) all.add(t) } } }
    return all
  }
  private starred = new Map<string, Set<string>>()
  private by?: Map<string, [string, Export][]>
  private names = new Map<string, { words: Set<string>; wholes: Set<string> }>()
  /** The words of what a file exports by this name, and the modules that it can be as a whole. */
  private exported(u: string, name: string): { words: Set<string>; wholes: Set<string> } {
    const key = `${u}\0${name}`
    let out = this.names.get(key)
    if (out) return out
    this.names.set(key, out = { words: new Set(), wholes: new Set() })
    if (!this.by) { this.by = new Map(); for (const v of this.files.own) for (const e of this.of(v).exports) { const l = this.by.get(e.name); if (l) l.push([v, e]); else this.by.set(e.name, [[v, e]]) } }
    const seen = new Set([key]), todo: [string, string][] = [[u, name]]
    for (let x; (x = todo.pop());) {
      const [u, name] = x, stars = this.stars(u)
      for (const n of [name, "export="]) for (const [v, e] of this.by.get(n) ?? []) if (stars.has(v)) this.follow(v, e, out.words, (t, n) => {
        if (n === undefined) { out!.wholes.add(t); return }
        const k = `${t}\0${n}`, old = this.names.get(k)
        if (seen.has(k)) return
        seen.add(k)
        // One that is finished has all. One that is at work is this one, so it is in `seen`.
        if (old) { for (const w of old.words) out!.words.add(w); for (const m of old.wholes) out!.wholes.add(m) } else todo.push([t, n])
      })
    }
    return out
  }
  private follow(u: string, e: Export, out: Set<string>, on: (t: string, name?: string) => void) {
    out.add(e.word)
    if (e.from !== undefined) { const t = this.target(u, e.from); if (t && e.whole) { out.add(`module ${t}`); const c = this.files.beside(t); if (c) out.add(`module ${c}`) } if (t) on(t, e.whole ? undefined : e.word) }
    else for (const i of this.importsAs(u, e.word)) { const t = this.target(u, i.from); if (t) on(t, i.name) } // an import that is exported
  }
  private as = new Map<string, Map<string, Facts["imports"]>>()
  /** What a file imports under this name. */
  private importsAs(u: string, name: string): Facts["imports"] {
    let m = this.as.get(u)
    if (!m) { this.as.set(u, m = new Map()); for (const i of this.of(u).imports) if (i.as !== undefined) { const l = m.get(i.as); if (l) l.push(i); else m.set(i.as, [i]) } }
    return m.get(name) ?? []
  }
  private wholes = new Map<string, Set<string>>()
  /** The words of all that a file exports. */
  private whole(u: string): Set<string> {
    let out = this.wholes.get(u)
    if (!out) {
      this.wholes.set(u, out = new Set())
      const files = new Set(this.stars(u)), more = (t: string) => { for (const x of this.stars(t)) files.add(x) }
      for (const v of files) for (const e of this.of(v).exports) this.follow(v, e, out, (t, n) => { if (n === undefined) more(t); else { const e = this.exported(t, n); for (const w of e.words) out!.add(w); e.wholes.forEach(more) } })
    }
    return out
  }
}

function givesExports(f: ts.SourceFile): boolean {
  const is = (e: ts.Node): boolean => ts.isIdentifier(e) ? e.text === "exports" : ts.isPropertyAccessExpression(e) && (e.name.text === "exports" && ts.isIdentifier(e.expression) && e.expression.text === "module" || is(e.expression)) || ts.isElementAccessExpression(e) && is(e.expression)
  const go = (n: ts.Node): boolean => ts.isBinaryExpression(n) && isAssign(n.operatorToken.kind) && is(bare(n.left)) || ts.isCallExpression(n) && n.arguments.some(a => is(bare(a))) || !!ts.forEachChild(n, c => go(c) || undefined)
  return go(f)
}

function read(files: Files, u: string, id: (w: string) => number): Facts {
  const c = files.code(u)
  const ws = new Set<number>(), see = (w: string) => { ws.add(id(w)) }
  const out: Facts = { words: new Uint32Array(), says: { makes: new Set(), hooks: new Set(), writes: new Set(), apart: new Set(), free: new Set(), shared: new Set(), names: new Set() }, ways: new Set(), exports: [], stars: [], imports: [], specs: new Set(), consts: [], also: [], holds: [], tests: [], sets: new Set(), ambient: false, rest: c?.rest ?? "", shape: "", refers: [] }
  if (!c) { for (const w of files.read(u).match(word) ?? []) see(w); out.words = Uint32Array.from(ws); return out }
  for (const t of [c.text, c.rest]) for (const w of t.match(word) ?? []) see(w)
  for (const [w] of c.rest.matchAll(/[a-zA-Z]\w*(-\w+)+/g)) { const camel = w.replace(/-(\w)/g, (_, x: string) => x.toUpperCase()); see(camel); see(camel[0]!.toUpperCase() + camel.slice(1)) }
  out.words = Uint32Array.from(ws)
  const f = ts.createSourceFile(join(files.root, u), c.text, { languageVersion: ts.ScriptTarget.ESNext, jsDocParsingMode: ts.JSDocParsingMode.ParseNone }, true, c.kind)
  const says = out.says, name = (k: Key) => k && says.makes.add(k)
  const keyText = (e: ts.Node): Key => {
    e = bare(e)
    if (ts.isStringLiteralLike(e) || ts.isNumericLiteral(e)) return `=${e.text}`
    if (ts.isPropertyAccessExpression(e)) return ts.isIdentifier(e.expression) && e.expression.text === "Symbol" ? `=@@${e.name.text}` : `?${e.name.text}`
    if (ts.isElementAccessExpression(e) && ts.isStringLiteralLike(e.argumentExpression)) return `?${e.argumentExpression.text}`
    return ts.isIdentifier(e) ? `?${e.text}` : undefined
  }
  const key = (n: ts.PropertyName | ts.BindingName): Key => ts.isIdentifier(n) || ts.isPrivateIdentifier(n) ? `=${n.text}` : ts.isComputedPropertyName(n) ? keyText(n.expression) : ts.isStringLiteralLike(n) || ts.isNumericLiteral(n) ? `=${n.text}` : undefined
  const free = out.sets, declared = new Set<string>(), used = new Set<string>(), protos: [string, string][] = []
  const put = (t: ts.Node): void => {
    t = bare(t)
    if (ts.isIdentifier(t)) free.add(t.text)
    else if (ts.isPropertyAccessExpression(t)) {
      const q = bare(t.expression), base = ts.isPropertyAccessExpression(q) && q.name.text === "prototype" ? bare(q.expression) : undefined
      if (base && ts.isIdentifier(base)) protos.push([base.text, t.name.text])
      out.ways.add(ways.part); says.writes.add(`=${t.name.text}`); name(`=${t.name.text}`) }
    else if (ts.isElementAccessExpression(t)) { out.ways.add(ways.part); out.ways.add(ways.key); const k = keyText(t.argumentExpression); says.writes.add(k); name(k) }
    else if (ts.isArrayLiteralExpression(t)) t.elements.forEach(put)
    else if (ts.isObjectLiteralExpression(t)) for (const p of t.properties) { if (ts.isPropertyAssignment(p)) put(p.initializer); else if (ts.isSpreadAssignment(p)) put(p.expression); else if (ts.isShorthandPropertyAssignment(p)) put(p.name) }
    else if (ts.isSpreadElement(t)) put(t.expression)
    else if (ts.isBinaryExpression(t) && t.operatorToken.kind === K.EqualsToken) put(t.left)
  }
  const has = (n: ts.Node, m: ts.SyntaxKind) => ts.canHaveModifiers(n) && !!ts.getModifiers(n)?.some(x => x.kind === m)
  const own = (n: ts.Node): string => { const d = (n as ts.NamedDeclaration).name; return d && ts.isIdentifier(d) ? d.text : `default ${u}` }
  const spec = (e: ts.Node | undefined): string | undefined => { if (!e || !ts.isStringLiteralLike(e)) return; out.specs.add(e.text); return e.text }
  const bound = (n: ts.BindingName): string[] => ts.isIdentifier(n) ? [n.text] : n.elements.flatMap(e => ts.isOmittedExpression(e) ? [] : bound(e.name))
  const tops = new Set<string>(), inner = new Set<string>()
  for (const x of f.statements) {
    if (ts.isVariableStatement(x)) for (const d of x.declarationList.declarations) for (const w of bound(d.name)) tops.add(w)
    if ((ts.isFunctionDeclaration(x) || ts.isClassDeclaration(x) || ts.isEnumDeclaration(x)) && x.name) tops.add(x.name.text)
    if (ts.isImportDeclaration(x) && x.importClause) { const { name, namedBindings: b } = x.importClause; if (name) tops.add(name.text); if (b && ts.isNamespaceImport(b)) tops.add(b.name.text); else if (b) for (const e of b.elements) tops.add(e.name.text) }
  }
  const also = (to: [string, string][], k: ts.Node, v: ts.Node | undefined): void => {
    if (!v) return
    v = bare(v)
    if (ts.isConditionalExpression(v)) { also(to, k, v.whenTrue); also(to, k, v.whenFalse) }
    else if (ts.isBinaryExpression(v)) { also(to, k, v.left); also(to, k, v.right) }
    else {
      const a = ts.isIdentifier(k) || ts.isStringLiteralLike(k) ? k.text : ts.isPropertyAccessExpression(k) ? k.name.text : undefined
      // Of `o.run` this knows something only if `o` is a thing of the file.
      const o = ts.isPropertyAccessExpression(v) ? bare(v.expression) : v
      const b = ts.isIdentifier(o) && tops.has(o.text) || o.kind === K.ThisKeyword && o !== v ? ts.isPropertyAccessExpression(v) ? v.name.text : (v as ts.Identifier).text : undefined
      if (a !== undefined && b !== undefined && a !== b) to.push([a, b])
    }
  }
  const go = (n: ts.Node): void => {
    // `defineProperty(o, Symbol.iterator, d)`, `defineProperty(o, "then", d)` and a helper that gets such a key make a part, and maybe with an accessor.
    const asKey = ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "Symbol" ? !ts.isComputedPropertyName(n.parent) && !(ts.isElementAccessExpression(n.parent) && n.parent.argumentExpression === n) && !(ts.isCallExpression(n.parent) && n.parent.expression === n)
      : ts.isStringLiteralLike(n) && ts.isCallExpression(n.parent) && byLanguage.has(n.text) && /(^|\.)(\w*[dD]efine\w*|set|getter|lazy\w*)$/.test(n.parent.expression.getText(f))
    if (asKey) { const k = keyText(n); name(k); says.hooks.add(k); says.writes.add(k); out.ways.add(ways.accessor) }
    if (ts.isPropertyAssignment(n) || ts.isPropertyDeclaration(n)) also(out.also, n.name, n.initializer)
    else if (ts.isVariableDeclaration(n) && n.parent.parent.parent === f) also(out.holds, n.name, n.initializer)
    else if (ts.isBinaryExpression(n) && n.operatorToken.kind === K.EqualsToken && ts.isPropertyAccessExpression(n.left)) also(out.also, n.left, n.right)
    if (ts.isIdentifier(n)) { const q = n.parent; if ((q as ts.NamedDeclaration).name === n && !ts.isPropertyAccessExpression(q) && !ts.isShorthandPropertyAssignment(q)) { if (!ts.isObjectLiteralElementLike(q) && !ts.isClassElement(q) && !ts.isTypeElement(q) && !ts.isInterfaceDeclaration(q) && !ts.isTypeAliasDeclaration(q)) declared.add(n.text) } else if (!(ts.isPropertyAccessExpression(q) && q.name === n) && !ts.isTypeReferenceNode(q) && !ts.isQualifiedName(q)) used.add(n.text); return }
    if ((ts.isFunctionDeclaration(n) || ts.isClassLike(n) || ts.isEnumDeclaration(n) || ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n) || ts.isModuleDeclaration(n)) && n.name && ts.isIdentifier(n.name)) says.names.add(`=${n.name.text}`)
    else if ((ts.isTypeElement(n) || ts.isEnumMember(n)) && n.name) says.names.add(key(n.name))
    else if (ts.isVariableStatement(n) && (n.parent === f || ts.isModuleBlock(n.parent))) for (const d of n.declarationList.declarations) for (const w of bound(d.name)) says.names.add(`=${w}`)
    if (ts.isVariableStatement(n) && (has(n, K.DeclareKeyword) || ts.findAncestor(n, x => ts.isModuleDeclaration(x) && (has(x, K.DeclareKeyword) || !!(x.flags & ts.NodeFlags.GlobalAugmentation))))) for (const d of n.declarationList.declarations) for (const w of bound(d.name)) says.free.add(`=${w}`)
    if ((ts.isClassElement(n) || ts.isObjectLiteralElementLike(n)) && n.name) { const k = key(n.name); name(k); if (ts.isAccessor(n) || has(n, K.AccessorKeyword)) { says.hooks.add(k); out.ways.add(ways.accessor) } }
    // A field of a constructor, a property of an element and what stands in it, and a member of an enum are parts too.
    if (ts.isParameter(n) && ts.isIdentifier(n.name) && ts.isParameterPropertyDeclaration(n, n.parent)) name(`=${n.name.text}`)
    if (ts.isJsxAttribute(n)) name(`=${n.name.getText(f)}`)
    if (ts.isJsxElement(n) || ts.isJsxFragment(n)) name("=children")
    if (ts.isEnumMember(n)) name(key(n.name))
    if (ts.isModuleDeclaration(n) && (n.parent as ts.SourceFile | ts.ModuleBlock).statements?.some(x => ts.isFunctionDeclaration(x) && x.name?.text === n.name.text)) out.ways.add(ways.merged)
    if (ts.isFunctionLike(n) && "asteriskToken" in n && n.asteriskToken) for (const m of ["next", "return", "throw", "@@iterator", "@@asyncIterator"]) name(`=${m}`)
    if (ts.isBinaryExpression(n) && isAssign(n.operatorToken.kind)) put(n.left)
    else if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === K.PlusPlusToken || n.operator === K.MinusMinusToken)) put(n.operand)
    else if ((ts.isForOfStatement(n) || ts.isForInStatement(n)) && !ts.isVariableDeclarationList(n.initializer)) put(n.initializer)
    else if (ts.isPropertyAccessExpression(n) && !(ts.isCallExpression(n.parent) && n.parent.expression === n)) says.apart.add(`=${n.name.text}`)
    else if (ts.isBindingElement(n) && ts.isObjectBindingPattern(n.parent)) { const k = n.propertyName ?? n.name; if (ts.isIdentifier(k)) says.apart.add(`=${k.text}`) }
    else if (ts.isCallExpression(n) && n.arguments.length >= 1 && (n.expression.kind === K.ImportKeyword || ts.isIdentifier(n.expression) && n.expression.text === "require")) { const s = spec(n.arguments[0]); if (s !== undefined) out.imports.push({ from: s }); else out.ways.add(ways.loads) }
    else if (ts.isImportDeclaration(n)) {
      const s = spec(n.moduleSpecifier), c = n.importClause
      if (s === undefined || !c) return
      const ns = c.namedBindings
      if (c.name) declared.add(c.name.text)
      if (ns && ts.isNamespaceImport(ns)) declared.add(ns.name.text); else if (ns) for (const e of ns.elements) declared.add(e.name.text)
      if (c.name) out.imports.push({ from: s, name: "default", as: c.name.text })
      const b = c.namedBindings
      if (b && ts.isNamespaceImport(b)) out.imports.push({ from: s, as: b.name.text })
      else if (b) for (const e of b.elements) out.imports.push({ from: s, name: (e.propertyName ?? e.name).text, as: e.name.text })
      return
    } else if (ts.isImportEqualsDeclaration(n) && ts.isExternalModuleReference(n.moduleReference)) { const s = spec(n.moduleReference.expression); if (s !== undefined) out.imports.push({ from: s, as: n.name.text }) }
    else if (ts.isExportDeclaration(n)) {
      const s = spec(n.moduleSpecifier), c = n.exportClause
      if (!c) { if (s !== undefined) out.stars.push(s) }
      else if (ts.isNamespaceExport(c)) out.exports.push({ name: c.name.text, word: c.name.text, from: s, whole: true })
      else for (const e of c.elements) out.exports.push({ name: e.name.text, word: (e.propertyName ?? e.name).text, from: s })
      return
    } else if (ts.isExportAssignment(n)) out.exports.push({ name: n.isExportEquals ? "export=" : "default", word: ts.isIdentifier(n.expression) ? n.expression.text : `default ${u}` })
    else if ((ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) || ts.isModuleDeclaration(n) || ts.isEnumDeclaration(n)) && has(n, K.ExportKeyword)) { out.exports.push({ name: has(n, K.DefaultKeyword) ? "default" : own(n), word: own(n) }); name(`=${own(n)}`) }
    else if (ts.isVariableStatement(n) && has(n, K.ExportKeyword)) for (const d of n.declarationList.declarations) for (const w of bound(d.name)) out.exports.push({ name: w, word: w })
    else if (ts.isModuleDeclaration(n) && (ts.isStringLiteral(n.name) || n.flags & ts.NodeFlags.GlobalAugmentation)) out.ambient = true
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) || ts.isPropertyDeclaration(n) && ts.isIdentifier(n.name)) {
      const i = n.initializer && bare(n.initializer), at = (n.name as ts.Identifier).text
      if (i && (ts.isStringLiteralLike(i) || ts.isIdentifier(i) || ts.isPropertyAccessExpression(i))) out.consts.push([at, keyText(i)])
      else if (!i || ts.isCallExpression(i)) out.consts.push([at, `=@@${u}:${spot(f, n)}`])
    }
    if (ts.isEnumMember(n)) out.consts.push([n.name.getText(f).replace(/^["']|["']$/g, ""), n.initializer ? keyText(n.initializer) : undefined])
    // What a script of CommonJS exports can have any name.
    if ((ts.isClassExpression(n) || ts.isFunctionExpression(n)) && n.name) inner.add(n.name.text) // `exports.run = function f() {}`
    if (ts.isClassLike(n) || ts.isFunctionExpression(n)) { const p = n.parent; if (ts.isBinaryExpression(p) && ts.isPropertyAccessExpression(p.left) && p.left.name.text === "exports") out.exports.push({ name: "export=", word: own(n) }) }
    ts.forEachChild(n, go)
  }
  go(f)
  out.shape = digest(shape(f), ...[...out.sets].sort(), "", ...[...objects(f)].sort())
  out.refers = [...f.referencedFiles.map(r => ({ is: "path" as const, text: r.fileName })), ...f.typeReferenceDirectives.map(r => ({ is: "types" as const, text: r.fileName }))]
  for (const e of out.exports) name(`=${e.name}`)
  // What a file in CommonJS gives can have the word of each thing in it.
  // A module with an import or an export does that only if it writes into `exports` or hands it to somebody: `symbol.exports` is something else.
  const common = /\bexports\b/.test(c.text) && (!ts.isExternalModule(f) || givesExports(f))
  if (common) for (const s of out.specs) out.exports.push({ name: "export=", word: "export=", from: s, whole: true })
  if (common) for (const w of inner) out.exports.push({ name: "export=", word: w })
  if (common) for (const k of [...says.names, ...says.makes, `=default ${u}` as const]) if (k?.[0] === "=") out.exports.push({ name: "export=", word: k.slice(1) })
  for (const [all, m = ""] of c.text.matchAll(/["'`]([^\s"'`]+\.(?:test|spec))(?:\.[cm]?[jt]sx?)?["'`]/g)) if (!m.includes("://") && (all[0] !== "`" || m.includes("/"))) out.tests.push(m) // no address, and no name in a comment
  if (c.text.includes("@") && tags(c.text).length) out.ways.add(ways.tag)
  for (const w of used) if (!declared.has(w)) says.free.add(`=${w}`)
  for (const [b, w] of protos) if (!declared.has(b)) { says.shared.add(`=${w}`); says.free.add(`=${w}`) }
  for (const w of free) if (!declared.has(w)) says.writes.add(`=${w}`) // `onload = f`, a part of the global object
  const jsx = /\.[jt]sx$/.test(u) ? /@jsxImportSource\s+(\S+)/.exec(c.text.slice(0, f.statements[0]?.getStart(f) ?? 0))?.[1] ?? files.confOf(u).options.jsxImportSource : undefined
  if (jsx) { out.specs.add(`${jsx}/jsx-runtime`); out.imports.push({ from: `${jsx}/jsx-runtime` }) }
  if (!ts.isExternalModule(f) && !(f as { commonJsModuleIndicator?: unknown }).commonJsModuleIndicator) out.ambient = true
  return out
}
