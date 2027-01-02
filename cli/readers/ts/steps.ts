// The steps of a source file. Each expression gives a step, or `any`.
import ts from "typescript"
import { bare, isAssign, required, tags, tagsIn, ways } from "./facts.ts"
import type { Callee, Fn, Name, Step, Unit, Val } from "./pen.ts"
import { declare, gaps } from "./refs.ts"
import { less } from "./less.ts"
import { isTest } from "./names.ts"
import { type FnNode, type Key, type Project, isFn, nameIn } from "./project.ts"
import { objects, spot } from "./shape.ts"

const K = ts.SyntaxKind, F = ts.SymbolFlags, T = ts.TypeFlags
const none: Name = { unit: "", word: "", text: "" }
const any: Val = { is: "any" }
const untyped: Name = { unit: "library", word: "", text: "a value without a type" }
/** A value of code that is not here. It can be all that got to code outside, and nothing else of the project. */
const outside: Val = { is: "obj", at: { unit: "", word: "", text: "outside" }, size: 0 }

const isStatic = (n: ts.Node) => ts.canHaveModifiers(n) && !!ts.getModifiers(n)?.some(m => m.kind === K.StaticKeyword)
const isAsync = (n: ts.Node) => ts.canHaveModifiers(n) && !!ts.getModifiers(n)?.some(m => m.kind === K.AsyncKeyword)
const isGenerator = (n: ts.Node) => "asteriskToken" in n && !!n.asteriskToken && ts.isFunctionLike(n)
const path = (k: Key) => "name" in k ? `.${k.name}` : "index" in k ? `[${k.index}]` : "[?]"

export function write(p: Project, unit: string): Unit {
  const f = p.sourceOf(unit)
  if (!f) throw new Error(`no such file: ${unit}`)
  p.rests = new Set()
  const w = new Writer(p, unit, f)
  if (!f.isDeclarationFile) w.file()
const given = new Set(w.unit.fns.flatMap(f => [...f.params, ...f.outs]).map(n => n.text)) // these belong to who calls the function
  w.unit.steps = less(w.unit.steps, n => n.unit === unit && !n.word && /^ ~\d+$/.test(n.text.slice(unit.length)) && !given.has(n.text))
  declare(p, unit, f, w.unit)
  w.unit.gaps = gaps(p, unit, f)
  const specs = p.said.of(unit).specs
  w.unit.asked = p.files.asked(unit, specs)
  w.unit.rests = [...p.rests, p.said.behind.word(unit)].sort()
  w.unit.imports = [...new Set([...specs].flatMap(s => { const t = p.said.target(unit, s), c = t && p.files.beside(t); return [t, c].filter(x => !!x && x !== unit) as string[] }))]
  w.unit.test = isTest(unit, specs)
  const alone = p.runners.alone(unit)
  w.unit.alone = alone.yes; w.unit.asked.push(...alone.asked); for (const r of alone.rests) if (!w.unit.rests.includes(r)) w.unit.rests.push(r)
  return w.unit
}

/** The function that a step is in. */
type Where = { name: Name; out: Name; yields?: Name; async: boolean }

/** Is this a name that gets a value here? TypeScript knows it, and does not export it. */
const writes = (ts as unknown as { isWriteAccess(n: ts.Node): boolean }).isWriteAccess

/** Expressions that can give a client that was made somewhere else. */
const givers = new Set([K.Identifier, K.CallExpression, K.NewExpression, K.PropertyAccessExpression, K.ElementAccessExpression, K.AwaitExpression])

class Writer {
  p: Project; u: string; f: ts.SourceFile; c: ts.TypeChecker
  unit: Unit
  w!: Where
  n = 0
  later: (() => void)[] = []
  library!: Name // what a library gives: a part of it can come from the project
  seen = new Set<string>()
  constructor(p: Project, u: string, f: ts.SourceFile) {
    this.p = p; this.u = u; this.f = f; this.c = p.checker
    this.unit = { name: u, fns: [], impls: [], steps: [], decls: [], refs: [], gaps: [], asked: [], symbols: [], needs: [], rests: [], imports: [], test: false, alone: false, sets: [] }
    this.library = this.local(" a value of a library")
    for (const x of ["{*}", "{?}", "[*]", "[?]", "<await>"]) this.is(this.sub(this.library, x), outside)
  }

  // ---- what is written
  local(text: string): Name { return { unit: this.u, word: "", text: this.u + text } }
  sub(o: Name, part: string): Name { return { ...o, text: o.text + part } }
  fresh(): Name { return this.local(` ~${++this.n}`) }
  add(s: Step) { this.unit.steps.push(s) }
  is(d: Name, v: Val) { this.add({ is: "is", d, v }) }
  copy(d: Name, s: Name) { if (s.text && d.text) this.add({ is: "copy", d, s }) }
  load(d: Name, p: Name, path: string) { if (p.text) this.add({ is: "load", d, p, path }) }
  call(at: ts.Node, callee: Callee, args: Name[], out: Name = none) {
    const site = { unit: this.u, word: this.w.name.text, text: this.line(at) }
    this.add({ is: "call", c: { site, callee, args, outs: [out] } })
    return out
  }
  other(): Name { return this.value(outside) }
  /** The same, and no type says what it is. A method of it can send an operation, and only its name tells which one, so the bridge looks for this object. */
  strange(d = this.fresh()): Name {
    this.is(d, outside); this.is(d, { is: "obj", at: untyped, size: 0 })
    if (!this.seen.has(untyped.text)) { this.seen.add(untyped.text); for (const x of ["{?}", "{*}", "[?]", "[*]", "<await>"]) { this.is(this.sub(untyped, x), outside); this.is(this.sub(untyped, x), { is: "obj", at: untyped, size: 0 }) } }
    return d
  }
  any(why: string): Name { const d = this.fresh(); this.dark(d, why); return d }
  dark(d: Name, why: string) { this.add({ is: "dark", d, why: `${this.line(this.here)} has ${why}` }) }
  here!: ts.Node
  line(n: ts.Node) { return `${this.u}:${this.f.getLineAndCharacterOfPosition(n.getStart(this.f)).line + 1}` }
  value(v: Val): Name { const d = this.fresh(); this.is(d, v); return d }
  both(...xs: Name[]): Name { const d = this.fresh(); for (const x of xs) this.copy(d, x); return d }
  object(size = 0): [Name, Name] { const o = this.local(` {${++this.n}}`); return [this.value({ is: "obj", at: o, size }), o] }
  /** Places of all objects that nobody knows. */
  far(what: string, word = what): Name { return { unit: "", word, text: `far ${what}` } }

  // ---- parts of objects
  set(o: Name, k: Key, v: Name) {
    this.copy(this.sub(o, path(k)), v)
    if ("name" in k && k.hidden) return
    this.copy(this.sub(o, "name" in k || "numeric" in k && !k.numeric ? "{*}" : "[*]"), v)
    if ("numeric" in k && !k.numeric) { this.copy(this.sub(o, "{?}"), v); this.copy(this.sub(o, "[*]"), v) }
  }
  /** What is at this part, without what runs when it is read. */
  part(d: Name, x: Name, k: Key, known = false) {
    if ("name" in k) { this.load(d, x, path(k)); if (!known && !k.hidden) this.load(d, x, "{?}"); if (this.p.any("shared", k.name)) this.copy(d, this.far(`.${k.name}`, k.name)) }
    else if ("index" in k) { this.load(d, x, path(k)); this.load(d, x, "[?]") }
    else { this.load(d, x, "[*]"); if (!k.numeric) this.load(d, x, "{*}") }
  }
  /** What runs when a part is read (`get size`), written (`set size`), or asked for in another way. A row can answer it too, as for a proxy. */
  accessor(at: ts.Node, how: string, x: Name, k: Key, args: Name[], out: Name) {
    if (!x.text) return
    const word = `${how} ${"name" in k ? k.name : "index" in k ? k.index : "*"}`
    this.call(at, { is: "method", p: x, m: { unit: "", word, text: word } }, [x, ...args], out)
  }
  /** `lib`: a description of a library has this part. */
  /** `said`: a step beside this one says what the language does with a part of this name. */
  read(at: ts.Node, x: Name, k: Key, lib = false, said = false): Name {
    if (!x.text) return none
    const d = this.fresh()
    this.part(d, x, k, lib)
    // A list or a function of the project has this from the language, and no step says what it does. Any other part that no code makes is not there.
    if (!lib && !said && "name" in k && !this.p.makes(k.name) && this.p.ofLanguage(k.name)) {
      const part: Name = this.p.any("way", ways.tag) ? { unit: this.u, word: "", text: `${this.line(this.here)} has .${k.name}` } : d // the rows look for this name, see `withTags`
      this.is(part, outside); if (part !== d) this.copy(d, part)
    }
    if (!lib || "name" in k && this.p.hooks(k.name)) this.accessor(at, "get", x, k, [], d)
    return d
  }
  store(at: ts.Node, target: ts.PropertyAccessExpression | ts.ElementAccessExpression, x: Name, k: Key, v: Name) {
    const o = this.exact(target.expression)
    if (o) this.set(o, k, v)
    else for (const q of "name" in k ? k.hidden ? [path(k)] : [path(k), "{*}"] : "index" in k || k.numeric ? [path(k), "[*]"] : ["{?}", "{*}", "[?]", "[*]"]) if (v.text) this.add({ is: "store", p: x, path: q, s: v })
    if ("name" in k && this.p.any("free", k.name)) this.copy(this.far(`.${k.name}`, k.name), v) // it can be a part of the global object
    const lib = this.libraryPart(target)
    if (lib) this.call(at, { is: "known", f: { unit: lib.unit, word: lib.word, text: `set ${lib.text}` } }, [x, v])
    if ("name" in k && k.name === "__proto__") this.call(at, { is: "known", f: { unit: "library", word: "__proto__", text: "library js.ObjectConstructor.setPrototypeOf" } }, [none, x, v])
    if (!lib || "name" in k && this.p.hooks(k.name)) this.accessor(at, "set", x, k, [v], none)
  }
  /** The object that this expression always is. */
  exact(e: ts.Expression): Name | undefined {
    const b = bare(e)
    if (this.isOwnExports(b)) return this.exported(this.f)
    if (b.kind === K.ThisKeyword) { const c = this.thisOf(b); return c && "cls" in c ? this.obj(c.cls, c.static) : undefined }
    if (!ts.isIdentifier(b)) return
    const d = this.p.symbol(b)?.valueDeclaration
    if (d && ts.isClassLike(d) && d.getSourceFile() === this.f) return this.obj(d, true)
    if (!d || !ts.isVariableDeclaration(d) || d.getSourceFile() !== this.f || !(ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) || !d.initializer) return
    const i = bare(d.initializer)
    return ts.isObjectLiteralExpression(i) || ts.isArrayLiteralExpression(i) ? this.literal(i) : undefined
  }
  literal(n: ts.Node): Name { return this.local(` {${n.getStart(this.f)}}`) }

  // ---- what names mean
  place(d: ts.Node): Name {
    const u = this.p.unitOf(d.getSourceFile()) ?? ""
    const n = (d as ts.NamedDeclaration).name
    return { unit: u, word: "", text: `${u} ${n && ts.isIdentifier(n) ? n.text : ""}@${spot(d.getSourceFile(), d)}` }
  }
  /** A parameter that keeps what the caller gives is that place itself. So it is seen that a function only calls what it gets. */
  passed(d: ts.Node): Name | undefined {
    if (!ts.isParameter(d) || !ts.isIdentifier(d.name) || d.name.text === "this" || d.initializer || d.dotDotDotToken || !isFn(d.parent)) return
    const u = this.p.unitOf(d.getSourceFile()), i = real(d.parent).indexOf(d) + 1
    if (u === undefined || this.p.said.of(u).sets.has(d.name.text)) return
    const f = ts.isConstructorDeclaration(d.parent) ? this.ctor(d.parent.parent) : this.entry(d.parent)
    return { ...f, text: `${f.text}(${i})` }
  }
  fn(n: ts.Node): Name { return this.p.fn(n) }
  /** What a call of it runs: of a generator that is not its body. */
  entry(n: ts.Node): Name { const f = this.fn(n); return isGenerator(n) ? { ...f, text: `${f.text} call` } : f }
  obj(c: ts.ClassLikeDeclaration, of: boolean): Name { const n = this.fn(c); return { ...n, text: n.text + (of ? " static" : " object") } }
  self(c: ts.ClassLikeDeclaration, of: boolean): Name { const n = this.fn(c); return { ...n, text: n.text + (of ? " static this" : " this") } }
  ctor(c: ts.ClassLikeDeclaration): Name { return this.fn(c) }
  isLibrary(s: ts.Symbol | undefined) { return !!s?.declarations?.length && s.declarations.every(d => this.p.outside(d)) }
  outer(s: ts.Symbol, n: string): Name { return this.p.outer(s, n) }
  fnOf(s: ts.Symbol | undefined): FnNode | undefined {
    const d = s?.declarations?.find(isFn)
    if (d && !ts.isAccessor(d)) return d
    const v = s?.valueDeclaration
    if (v && ts.isVariableDeclaration(v) && v.initializer && ts.getCombinedNodeFlags(v) & ts.NodeFlags.Const) { const i = bare(v.initializer); if (isFn(i)) return i }
  }
  classOf(s: ts.Symbol | undefined): ts.ClassLikeDeclaration | undefined {
    const d = s?.valueDeclaration
    if (d && ts.isClassLike(d) && this.p.isCode(d)) return this.replaced(d) ? undefined : d
    if (d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) { const i = bare(d.initializer); if (ts.isClassExpression(i) && !ts.getDecorators(i)) return i }
  }
  /** Can a decorator of the project put another class in the place of this one? One of a library could too, and that nobody says. */
  replaced(k: ts.ClassLikeDeclaration): boolean {
    return !!ts.getDecorators(k)?.some(d => { const e = bare(d.expression), f = ts.isCallExpression(e) ? bare(e.expression) : e, s = this.p.symbol(ts.isPropertyAccessExpression(f) ? f.name : f); return !!s?.declarations?.length && !this.isLibrary(s) })
  }
  /** The value of what a name means. */
  of(s: ts.Symbol | undefined, at: ts.Node): Name {
    const g = s && this.fnOf(s)
    if (g && this.p.isCode(g)) {
      return this.func(g)
    }
    const k = this.classOf(s)
    if (k) return this.classValue(k)
    const d = s?.valueDeclaration ?? s?.declarations?.[0]
    if (!s || !d) return this.strange()
    if (ts.isClassLike(d) && this.p.isCode(d)) return this.sub(this.obj(d, true), " decorated")
    if (this.isLibrary(s)) return this.fromLibrary(s, at)
    if (d.getSourceFile().isDeclarationFile) return this.strange()
    if (ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isBindingElement(d)) {
      const q = this.passed(d)
      if (q) return q
      const x = this.place(d)
      if (!this.ambient(d)) return x
      const r = this.both(x, this.far(`.${s.name}`, s.name)) // `declare var x`: another program gives it, or a part of the global object
      if (this.type(at).flags & (T.Any | T.Unknown)) this.strange(r); else this.is(r, outside)
      return r
    }
    // `declare function f(): T`: as a variable that is only declared. Nobody here has its code.
    if (ts.isFunctionDeclaration(d)) { const r = this.both(this.far(`.${s.name}`, s.name)); this.is(r, outside); return r }
    if (ts.isSourceFile(d)) return this.module(d)
    if (ts.isExportAssignment(d)) return ts.isIdentifier(d.expression) ? this.of(this.p.symbol(d.expression), at) : { ...this.place(d), word: "" }
    if (ts.isEnumDeclaration(d) || ts.isModuleDeclaration(d)) return this.value({ is: "obj", at: this.place(d), size: 0 })
    if (ts.isEnumMember(d)) { const v = this.c.getConstantValue(d); return typeof v === "string" ? this.value({ is: "text", text: v }) : v === undefined ? this.any("EnumMember") : none }
    if (ts.isPropertyAccessExpression(d) || ts.isBinaryExpression(d) || ts.isElementAccessExpression(d)) { // exports.x = v
      const t = ts.isBinaryExpression(d) ? d.left : d
      if (isExports(t)) return { unit: this.p.unitOf(d.getSourceFile())!, word: "", text: `${this.p.unitOf(d.getSourceFile())} module.exports` }
      if (ts.isPropertyAccessExpression(t) && isExports(t.expression)) return this.sub(this.exported(d.getSourceFile()), `.${s.name}`)
    }
    return this.any(`a name of a ${K[d.kind]}`)
  }
  /** A function is an object too, with what somebody puts there. */
  func(g: FnNode): Name {
    const d = this.value({ is: "func", func: this.entry(g) })
    if (this.p.any("way", ways.part) || this.p.any("way", ways.merged)) this.is(d, { is: "obj", at: this.objectOf(g), size: 0 })
    return d
  }
  /** A function that its file never takes a part of by its name, nor makes an object with, shares this object with the others of the file. A store into one of them is then one into
   * each. There are many such functions, and each would be two more values wherever functions meet. */
  objectOf(g: FnNode): Name {
    const n = this.fn(g), w = nameIn(g), f = g.getSourceFile()
    return w && objects(f).has(w) ? { ...n, text: `${n.text} object` } : { unit: n.unit, word: "", text: `${n.unit} functions object` }
  }
  ambient(d: ts.Node): boolean { return d.getSourceFile().isDeclarationFile || !!(ts.getCombinedModifierFlags(d as ts.Declaration) & ts.ModifierFlags.Ambient) || !!ts.findAncestor(d, n => ts.isModuleDeclaration(n) && !!ts.getModifiers(n)?.some(m => m.kind === K.DeclareKeyword)) }
  fromLibrary(s: ts.Symbol, at: ts.Node): Name {
    const t = this.c.getTypeOfSymbolAtLocation(s, at)
    const d = this.fresh()
    if (t.getCallSignatures().length || t.getConstructSignatures().length) this.is(d, { is: "func", func: this.outer(s, s.name) })
    return this.single((t.isIntersection() ? t.types : [t]).some(x => x.symbol?.name === "globalThis") ? globalThis_ : this.outer(s, s.name), d)
  }
  /** What a library has once, for all files. */
  single(o: Name, d = this.fresh()): Name {
    this.is(d, { is: "obj", at: o, size: 0 })
    if (!this.seen.has(o.text)) { this.seen.add(o.text); for (const x of ["{?}", "[?]", "<await>"]) this.is(this.sub(o, x), outside) }
    return d
  }
  classValue(k: ts.ClassLikeDeclaration): Name {
    const d = this.value({ is: "func", func: this.ctor(k) })
    this.is(d, { is: "obj", at: this.obj(k, true), size: 0 })
    if (k.members.some(m => ts.isAccessor(m) && isStatic(m))) this.copy(d, this.self(k, true))
    return d
  }
  /** A module as an object. */
  module(f: ts.SourceFile): Name {
    const s = this.c.getSymbolAtLocation(f) ?? (f as { symbol?: ts.Symbol }).symbol // the checker gives none for a file in CommonJS
    const [d, o] = this.object()
    if (!s) return d
    const whole = s.exports?.get("export=" as ts.__String)
    if (whole || isCommon(f)) { // CommonJS
      const u = this.p.unitOf(f)!
      this.copy(d, { unit: u, word: "", text: `${u} module.exports` }); this.is(d, { is: "obj", at: this.exported(f), size: 0 })
      this.copy(this.sub(o, ".default"), { unit: u, word: "", text: `${u} module.exports` }) // for who imports it from an ES module
    }
    for (const e of this.c.getExportsOfModule(s)) {
      const m = this.p.meant(e)
      if (!m || !(m.flags & F.Value) || e.name === "export=") continue
      this.set(o, { name: e.name }, this.of(m, this.f))
    }
    return d
  }

  /** A type that only a library has: then a value of it is from there. Something that can be called can be from anywhere. */
  typeOfLibrary(t: ts.Type): boolean {
    if (t.isUnion()) return t.types.every(x => this.plain(x) || this.typeOfLibrary(x))
    return !!(t.flags & T.Object) && !!t.symbol && !!(t.symbol.flags & (F.Class | F.Interface)) && this.isLibrary(t.symbol) && !t.getCallSignatures().length && t.symbol.name !== "Function" && t.symbol.name !== "Object"
  }
  plain(t: ts.Type): boolean {
    return t.isUnion() ? t.types.every(x => this.plain(x)) : !!(t.flags & (T.StringLike | T.NumberLike | T.BooleanLike | T.BigIntLike | T.ESSymbolLike | T.Undefined | T.Null | T.Void | T.Never))
  }
  /** What a library gives. */
  given(t: ts.Type): Name {
    if (this.plain(t) && !(t.flags & T.StringLike) && !t.isUnion()) return none
    if (t.flags & (T.Any | T.Unknown)) return this.strange()
    return this.value(this.typeOfLibrary(t) ? { is: "obj", at: this.library, size: 0 } : outside)
  }
  type(e: ts.Node) { return this.c.getTypeAtLocation(e) }

  /** The part of a library that `x.name` or `x["name"]` is, also behind a cast. */
  libraryPart(e: ts.Node): Name | undefined {
    if (!ts.isPropertyAccessExpression(e) && !ts.isElementAccessExpression(e)) return
    const s = this.partOf(e)
    return s ? this.isLibrary(s) ? this.outer(s, s.name) : undefined : this.unknownLibrary(e)
  }
  /** Is this the name of a module, a namespace or an enum? A variable with such a type can hold another one that has the same members. */
  namesModule(e: ts.Expression): boolean {
    const l = bare(e), q = ts.isIdentifier(l) || ts.isPropertyAccessExpression(l) ? this.p.symbol(ts.isIdentifier(l) ? l : l.name) : undefined
    return !!q && !!(q.flags & (F.ValueModule | F.Enum))
  }
  partOf(e: ts.PropertyAccessExpression | ts.ElementAccessExpression): ts.Symbol | undefined {
    const s = ts.isPropertyAccessExpression(e) ? this.p.symbol(e.name) : undefined
    if (s) return s
    const k = ts.isPropertyAccessExpression(e) ? this.p.keyOfName(e.name) : this.p.key(e.argumentExpression), t = this.type(bare(e.expression))
    if (!("name" in k) || t.flags & T.Any) return
    const q = this.p.meant(this.c.getPropertyOfType(this.c.getApparentType(this.c.getNonNullableType(t)), k.name))
    return q && this.isLibrary(q) ? q : undefined
  }
  /** Something of a package without types, or one that is not here. */
  unknownLibrary(e: ts.Node): Name | undefined {
    const b = bare(e), s = ts.isIdentifier(b) ? this.c.getSymbolAtLocation(b) : undefined
    if (s && s.flags & F.Alias && this.isLibrary(this.p.meant(s))) return this.outer(this.p.meant(s)!, (b as ts.Identifier).text)
    const t = this.p.ofPackage(b)
    return t === undefined ? undefined : { unit: "library", word: ts.isPropertyAccessExpression(b) ? b.name.text : ts.isIdentifier(b) ? b.text : "", text: `library ${t}` }
  }

  // ---- this
  thisOf(n: ts.Node): { cls: ts.ClassLikeDeclaration; static: boolean } | { lit: ts.ObjectLiteralExpression; fn: FnNode } | { fn: FnNode } | undefined {
    for (let x = n.parent; x; x = x.parent) {
      if (ts.isArrowFunction(x)) continue
      if (ts.isComputedPropertyName(x)) { x = x.parent.parent; continue }
      if (ts.isClassLike(x.parent) && (ts.isClassStaticBlockDeclaration(x) || ts.isPropertyDeclaration(x) || isFn(x))) return { cls: x.parent, static: isStatic(x) || ts.isClassStaticBlockDeclaration(x) }
      if (isFn(x)) {
        const o = ts.isObjectLiteralExpression(x.parent) ? x.parent : ts.isPropertyAssignment(x.parent) ? x.parent.parent : undefined
        return o ? { lit: o, fn: x } : { fn: x }
      }
    }
  }
  this_(n: ts.Node): Name {
    const t = this.thisOf(n)
    if (!t) return isCommon(this.f) ? this.value({ is: "obj", at: this.exported(this.f), size: 0 }) : none // at the top of a file in CommonJS
    if ("cls" in t) return this.self(t.cls, t.static)
    const own = { ...this.fn(t.fn), text: `${this.entry(t.fn).text}(0)` }
    if (!("lit" in t)) return own
    return this.both({ ...this.literal(t.lit), text: `${this.literal(t.lit).text} value` }, own)
  }

  // ---- the file, its functions and classes
  file() {
    const name = this.fn(this.f)
    this.w = { name, out: none, async: true }
    this.here = this.f
    this.unit.fns.push({ name, line: `${this.u}:1`, method: false, params: [], outs: [] })
    for (const s of this.f.statements) this.stmt(s)
    if (isCommon(this.f)) this.is(this.local(" module.exports"), { is: "obj", at: this.exported(this.f), size: 0 })
    this.page()
    while (this.later.length) this.later.pop()!()
  }

  /** The markup of a page is not read. It gets each thing of the script that it has a word of, and what the script exports. */
  page() {
    const rest = this.p.said.of(this.u).rest
    if (!rest) return
    const has = (w: string) => this.p.said.having(this.u, [w]).length > 0 && new RegExp(`(?<![\\w$])(${w.replace(/\$/g, "\\$")}|${w.replace(/(?<=.)[A-Z]/g, x => `-${x}`).toLowerCase()})(?![\\w$])`).test(rest)
    const all: Name[] = []
    for (const s of this.c.getSymbolsInScope(this.f, F.Value | F.Alias)) {
      const d = s.declarations?.[0]
      if (d?.getSourceFile() !== this.f || !(has(s.name) || ts.isExportAssignment(d))) continue
      const m = this.p.meant(s)
      if (m && m.flags & F.Value) all.push(this.of(m, d))
    }
    for (const s of this.f.statements) if (ts.isExportAssignment(s)) all.push(this.place(s))
    if (all.length) this.call(this.f, { is: "known", f: { unit: "library", word: "", text: "library markup" } }, [none, ...all])
  }

  /** The body comes later, in its own function. */
  define(n: FnNode, cls?: ts.ClassLikeDeclaration) {
    this.later.push(() => {
      const name = this.entry(n)
      const gen = isGenerator(n)
      const out = this.sub(this.place(n), " result")
      if ((ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n)) && this.p.any("apart", "prototype")) { // a class as it was written before there were any
        const o = this.objectOf(n), p = { ...o, text: `${o.text} prototype` }
        this.is(this.sub(o, ".prototype"), { is: "obj", at: p, size: 0 }); this.copy(this.sub(o, "{*}"), this.sub(o, ".prototype"))
        this.copy(this.sub(p, ".constructor"), this.func(n))
      }
      this.begin(n, name, out, !!cls || ts.isAccessor(n))
      this.w.async = isAsync(n)
      for (const [what, text] of ts.isMethodDeclaration(n) ? this.told(this.p.symbol(n.name)) : [])
        this.call(n, { is: "known", f: { unit: "library", word: "", text: `library doc own ${what}` } }, [none, this.value({ is: "text", text })])
      // What a parameter has by default runs at the call, also for a generator.
      this.params(n)
      if (gen) this.generator(n, name, out)
      this.body(n)
    })
  }
  begin(n: ts.Node, name: Name, out: Name, method: boolean) {
    const ps = "parameters" in n ? real(n as FnNode) : []
    const d: Fn = { name, line: this.line(n), method, params: [0, ...ps.map((_, i) => i + 1)].map(i => ({ ...name, text: `${name.text}(${i})` })), outs: [out] }
    if (usesArguments(n)) d.params.push({ ...name, text: `${name.text}(${ps.length + 1})` })
    this.unit.fns.push(d)
    this.w = { name, out, async: false }
    return d
  }
  body(n: FnNode) {
    const b = n.body
    if (!b) return
    if (ts.isBlock(b)) this.stmt(b); else this.result(b, this.expr(b))
  }
  result(at: ts.Node, v: Name) { this.copy(this.w.yields ?? this.w.out, this.w.async ? this.wait(at, v) : v) }

  /** The call of a generator gives an object, and its `next` runs the body. */
  generator(n: FnNode, name: Name, out: Name) {
    const [g, o] = this.object(), [r, ro] = this.object()
    const run = this.fn(n), self = { ...name, text: `${name.text} self` }
    this.copy(out, g)
    for (const m of ["next", "return", "throw"]) this.is(this.sub(o, `.${m}`), { is: "func", func: run })
    for (const m of ["@@iterator", "@@asyncIterator"]) this.is(this.sub(o, `.${m}`), { is: "func", func: self })
    this.copy(this.sub(o, "{*}"), this.sub(o, ".next"))
    const ys = this.sub(ro, ".value")
    this.copy(this.sub(o, "[*]"), ys)
    this.unit.fns.push({ name: self, line: this.line(n), method: false, params: [], outs: [g] }, { name: run, line: this.line(n), method: false, params: [0, 1].map(i => this.sub(run, `(${i})`)), outs: [r] })
    this.w = { name: run, out: none, yields: ys, async: this.w.async }
  }
  params(n: FnNode) {
    const q = (i: number) => ({ ...this.fn(n), text: `${this.entry(n).text}(${i})` })
    real(n).forEach((p, i) => {
      if (p.dotDotDotToken) {
        const [d, o] = this.object()
        this.copy(this.sub(o, "[*]"), q(i + 1)); this.copy(this.sub(o, "[?]"), q(i + 1))
        this.bind(p, p.name, d)
      } else this.bind(p, p.name, q(i + 1), p.initializer)
    })
  }

  /** How many arguments a class without a constructor hands on. A class that is only made in its own file gets as many as stand there, and a library can tell none from one. */
  handsOn(k: ts.ClassLikeDeclaration): number {
    const all = 6, s = k.name && this.c.getSymbolAtLocation(k.name)
    if (!s || !ts.isClassDeclaration(k) || ts.getCombinedModifierFlags(k) & ts.ModifierFlags.Export || !ts.isExternalModule(this.f)) return all
    let most = 0
    const go = (n: ts.Node): void => {
      if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) return
      if (ts.isIdentifier(n) && n.text === s.name && n !== k.name) {
        const q = n.parent
        most = Math.max(most, ts.isNewExpression(q) && q.expression === n && !q.arguments?.some(ts.isSpreadElement) ? q.arguments?.length ?? 0 : all)
      }
      ts.forEachChild(n, go)
    }
    go(this.f)
    return Math.min(most, all)
  }
  class_(k: ts.ClassLikeDeclaration) {
    const ext = k.heritageClauses?.find(h => h.token === K.ExtendsKeyword)?.types[0]?.expression
    const bs = ext && bare(ext)
    const base = bs && (ts.isIdentifier(bs) || ts.isPropertyAccessExpression(bs)) && bs === ext ? this.classOf(this.p.symbol(ts.isIdentifier(bs) ? bs : bs.name)) : undefined
    const lib = bs && (ts.isIdentifier(bs) || ts.isPropertyAccessExpression(bs)) && bs === ext && this.isLibrary(this.p.symbol(ts.isIdentifier(bs) ? bs : bs.name))
    const from = bs && !base && !lib && bs.kind !== K.NullKeyword ? this.expr(ext) : undefined
    const O = this.obj(k, false), S = this.obj(k, true), This = this.self(k, false), Static = this.self(k, true)
    const made = { ...This, text: `${This.text} made` }, type = this.fn(k).text
    this.is(made, { is: "obj", at: O, size: 0 }); this.is(made, { is: "inst", type })
    this.copy(This, made); this.copy(This, this.far("this", "class"))
    this.is(Static, { is: "obj", at: S, size: 0 }); this.is(Static, { is: "func", func: this.ctor(k) })
    this.copy(this.sub(S, ".prototype"), This); this.copy(this.sub(S, "{*}"), This)
    this.is(this.sub(O, ".constructor"), { is: "obj", at: S, size: 0 }); this.is(this.sub(O, ".constructor"), { is: "func", func: this.ctor(k) })
    if (lib || from) this.copy(this.sub(O, "{*}"), this.sub(O, ".constructor")) // a library can make another one
    // the methods of a class, and of those that it comes from
    for (const st of [false, true]) {
      const own = new Set<string>()
      for (let c: ts.ClassLikeDeclaration | undefined = k, i = 0; c && i < 20; c = this.baseOf(c), i++) {
        const to = st ? S : O, now = new Set<string>()
        const put = (key: Key, why: "field" | FnNode | "other") => {
          const t = `${path(key)}${typeof why === "object" && ts.isSetAccessor(why) ? " set" : ""}`
          if ("name" in key && own.has(t)) return
          now.add(t)
          if (typeof why === "object" && ts.isAccessor(why)) this.accessorOf(st ? `${type} static` : type, why, key)
          else if (c === k) { if (typeof why === "object") this.set(to, key, this.value({ is: "func", func: this.entry(why) })) }
          else { const o = this.obj(c!, st); this.set(to, key, this.sub(o, path(key))) }
        }
        for (const m of c.members) {
          if (ts.isConstructorDeclaration(m)) { for (const p of m.parameters) if (ts.isParameterPropertyDeclaration(p, m) && !st && ts.isIdentifier(p.name)) put({ name: p.name.text }, "field"); continue }
          if (isStatic(m) !== st || !m.name) continue
          put(this.p.keyOfName(m.name), isFn(m) ? m : "field")
        }
        if (c !== k) { const o = this.obj(c, st); this.copy(this.sub(to, "{?}"), this.sub(o, "{?}")); this.copy(this.sub(to, "{*}"), this.sub(o, "{?}")) 
          for (const s of (c as unknown as { symbol?: ts.Symbol }).symbol?.members?.values() ?? []) if (!st && s.valueDeclaration && !ts.isClassElement(s.valueDeclaration) && !ts.isParameter(s.valueDeclaration) && !ts.isTypeParameterDeclaration(s.valueDeclaration)) put({ name: s.name }, "field") }
        for (const x of now) own.add(x)
      }
    }
    if (k.members.some(m => isStatic(m) && ts.isAccessor(m))) { this.is(Static, { is: "inst", type: `${type} static` }) ; this.copy(this.sub(O, ".constructor"), Static) }
    if (base) { this.copy(this.self(base, false), This); this.copy(this.self(base, true), Static) }
    for (const m of k.members) if (isFn(m) && !ts.isConstructorDeclaration(m)) this.define(m, k)
    // what runs where the class stands. For a person it belongs to the class
    const around = this.w
    if (k.members.some(m => ts.isClassStaticBlockDeclaration(m) || ts.isPropertyDeclaration(m) && isStatic(m) && m.initializer)) {
      const own = this.fn(k), name = { ...own, text: `${own.text} static code` }, line = this.f.getLineAndCharacterOfPosition(k.getStart(this.f)).line + 1
      this.call(k, { is: "known", f: name }, [])
      this.unit.fns.push({ name, line: this.line(k), method: false, params: [], outs: [] })
      this.unit.decls.push({ name, shown: this.p.namesOf(this.f)!.at(k)?.shown ?? own.text, file: this.u, first: line, last: line, kind: "inner", test: false, registered: false, note: "" })
      this.w = { name, out: none, async: false }
    }
    for (const m of k.members) {
      if (m.name && ts.isComputedPropertyName(m.name)) this.text(m.name.expression)
      if (ts.isClassStaticBlockDeclaration(m)) this.stmt(m.body)
      if (ts.isPropertyDeclaration(m) && isStatic(m) && m.initializer) this.set(S, this.p.keyOfName(m.name), this.expr(m.initializer))
    }
    this.w = around
    this.later_ = []
    this.decorators(k, O, S)
    const made_ = this.later_
    // the constructor
    const c = k.members.find((m): m is ts.ConstructorDeclaration => ts.isConstructorDeclaration(m) && !!m.body)
    const through = !c && ext ? this.handsOn(k) : undefined
    this.later.push(() => {
      const f = this.begin(c ?? k, this.ctor(k), made, false)
      for (let i = 1; i <= (through ?? 0); i++) f.params.push({ ...f.name, text: `${f.name.text}(${i})` })
      const up = (args: Name[], at: ts.Node) => {
        if (base) this.call(at, { is: "known", f: this.ctor(base) }, args)
        else if (from) { const o = this.fresh(); this.call(at, { is: "value", p: from }, args, o); this.copy(made, o); this.copy(this.far("this", "class"), This) }
        else if (lib) this.call(at, { is: "known", f: this.outer(this.p.symbol(ts.isIdentifier(bs!) ? bs! : (bs as ts.PropertyAccessExpression).name)!, "constructor") }, [This, ...args.slice(1)])
      }
      this.up = up
      if (from) { const s = this.fresh(); this.copy(s, from); this.copy(Static, s) }
      if (through !== undefined) up(f.params, k)
      for (const m of k.members) {
        if (!ts.isPropertyDeclaration(m) || isStatic(m)) continue
        const v = m.initializer ? this.expr(m.initializer) : none
        this.set(O, this.p.keyOfName(m.name), v)
      }
      for (const x of made_) x(k)
      if (!c) return
      c.parameters.forEach((p, i) => {
        const q = { ...f.name, text: `${f.name.text}(${i + 1})` }
        if (p.dotDotDotToken) { const [d, o] = this.object(); this.copy(this.sub(o, "[*]"), q); this.copy(this.sub(o, "[?]"), q); this.bind(p, p.name, d) } else this.bind(p, p.name, q, p.initializer)
        if (ts.isParameterPropertyDeclaration(p, c) && ts.isIdentifier(p.name)) this.set(O, { name: p.name.text }, this.passed(p) ?? this.place(p))
      })
      this.w.out = made
      this.stmt(c.body!)
    })
  }
  up: (args: Name[], at: ts.Node) => void = () => {}
  /** What runs when an object of this class is made. */
  later_: ((at: ts.Node) => void)[] = []
  baseOf(k: ts.ClassLikeDeclaration): ts.ClassLikeDeclaration | undefined {
    const e = k.heritageClauses?.find(h => h.token === K.ExtendsKeyword)?.types[0]?.expression
    return e && ts.isIdentifier(e) ? this.classOf(this.p.symbol(e)) : e && ts.isPropertyAccessExpression(e) ? this.classOf(this.p.symbol(e.name)) : undefined
  }
  accessorOf(type: string, f: FnNode, key: Key) {
    const how = ts.isGetAccessor(f) ? "get" : "set"
    for (const word of new Set([`${how} ${"name" in key ? key.name : "index" in key ? key.index : "*"}`, `${how} *`])) this.unit.impls.push({ type, word, fn: this.fn(f) })
  }

  /** `@f`: a call where the class stands. What it gives takes the place. */
  decorators(k: ts.ClassLikeDeclaration, O: Name, S: Name) {
    const o = this.p.program.getCompilerOptions(), old = !!o.experimentalDecorators
    /** What a decorator gets beside the thing. What it gives to `addInitializer` runs with `this`, when an object is made or where the class stands. */
    const context = (m: ts.Node, self: Name, once: boolean) => {
      const [d, c] = this.object(), name = { ...this.fn(k), text: `${c.text} addInitializer` }, all = this.sub(c, " initializers")
      const q = (i: number) => ({ ...name, text: `${name.text}(${i})` })
      this.unit.fns.push({ name, line: this.line(m), method: false, params: [q(0), q(1)], outs: [none] })
      this.copy(all, q(1))
      this.set(c, { name: "addInitializer" }, this.value({ is: "func", func: name }))
      this.set(c, { name: "access" }, this.other())
      const shared = this.value({ is: "obj", at: this.sub(S, " metadata"), size: 0 })
      this.set(c, { name: "metadata" }, shared); this.set(S, { name: "@@metadata" }, shared)
      if (once) this.call(m, { is: "value", p: all }, [self]); else this.later_.push(at => { this.call(at, { is: "value", p: all }, [self]) })
      return d
    }
    /** With `emitDecoratorMetadata` the classes that the types name are in the JavaScript, and `Reflect.metadata` gets them. */
    const metadata = (m: ts.Node, v: Name, types: (ts.TypeNode | undefined)[]) => {
      if (!old || !o.emitDecoratorMetadata) return
      const has: Name[] = []
      const go = (t: ts.Node) => { if (ts.isTypeReferenceNode(t)) { const s = this.p.symbol(ts.isQualifiedName(t.typeName) ? t.typeName.right : t.typeName); if (s && s.flags & F.Value) has.push(this.of(s, t)) } else if (ts.isUnionTypeNode(t) || ts.isParenthesizedTypeNode(t)) ts.forEachChild(t, go) }
      for (const t of types) if (t) go(t)
      const r = this.fresh(), args = [none, this.value({ is: "text", text: "design:paramtypes" }), this.both(this.list(this.both(...has)), ...has)]
      if (this.p.writes("metadata")) { const f = this.fresh(); this.load(f, this.single({ unit: "library", word: "Reflect", text: "library js.Reflect" }), ".metadata"); this.call(m, { is: "value", p: f }, args, r) }
      this.call(m, { is: "known", f: { unit: "library", word: "metadata", text: "library js.Reflect.metadata" } }, args)
      this.call(m, { is: "value", p: r }, [none, v])
    }
    const run = (n: ts.Node, v: Name, more: () => Name[], into = v) => {
      for (const d of (ts.canHaveDecorators(n) ? ts.getDecorators(n) : undefined) ?? []) {
        const r = this.fresh()
        this.call(d, ...this.callee(d.expression, [v, ...more()], false), r)
        this.copy(into, r)
      }
    }
    /** A getter or a setter that a decorator gives, as one of the class. */
    const accessor = (m: ts.Node, how: "get" | "set", key: Key, st: boolean, f: Name) => {
      const name = { ...this.fn(k), text: `${isFn(m) ? this.fn(m).text : this.place(m).text} decorated ${how}` }, q = (i: number) => ({ ...name, text: `${name.text}(${i})` }), r = this.sub(name, " result"), around = this.w
      this.unit.fns.push({ name, line: this.line(m), method: true, params: how === "get" ? [q(0)] : [q(0), q(1)], outs: [r] })
      for (const word of new Set([`${how} ${"name" in key ? key.name : "index" in key ? key.index : "*"}`, `${how} *`])) this.unit.impls.push({ type: this.fn(k).text + (st ? " static" : ""), word, fn: name })
      this.w = { name, out: r, async: false }
      this.call(m, { is: "value", p: f }, how === "get" ? [q(0)] : [q(0), q(1)], r)
      this.w = around
    }
    for (const m of k.members) {
      const key = m.name && this.p.keyOfName(m.name)
      const to = isStatic(m) ? S : O
      if (!key) continue
      if (!ts.getDecorators(m as ts.MethodDeclaration)?.length && !(isFn(m) && m.parameters.some(p => ts.getDecorators(p)))) continue
      const v = this.fresh()
      if (ts.isAccessor(m)) this.is(v, { is: "func", func: this.fn(m) })
      else this.copy(v, this.sub(to, path(key)))
      if (old) {
        const [d, o] = this.object()
        this.set(o, { name: "value" }, v)
        const args = () => ["name" in key ? this.value({ is: "text", text: key.name }) : none, d]
        const on = this.value({ is: "obj", at: to, size: 0 })
        metadata(m, on, [...isFn(m) ? [...m.parameters.map(p => p.type), m.type] : [], ts.isPropertyDeclaration(m) ? m.type : undefined])
        for (const p of isFn(m) ? m.parameters : []) run(p, on, () => [args()[0]!, none])
        run(m, on, args, d)
        this.set(to, key, this.read(m, d, { name: "value" }, true))
        for (const how of ["get", "set"] as const) if (this.p.makes(how)) accessor(m, how, key, isStatic(m), this.read(m, d, { name: how }, true))
      } else {
        const c = context(m, this.self(k, isStatic(m)), isStatic(m))
        const auto = ts.isPropertyDeclaration(m) && !!ts.getModifiers(m)?.some(x => x.kind === K.AccessorKeyword)
        if (auto) { // it gets the two functions, and can give others, and `init`
          const [w, o] = this.object(), first = this.sub(to, path(key)), got = this.fresh()
          for (const how of ["get", "set"]) {
            const name = { ...this.fn(k), text: `${o.text} ${how}` }, x = { ...name, text: `${name.text}(1)` }
            this.unit.fns.push({ name, line: this.line(m), method: false, params: [{ ...name, text: `${name.text}(0)` }, x], outs: [how === "get" ? first : none] })
            if (how === "set") this.set(to, key, x)
            this.set(o, { name: how }, this.value({ is: "func", func: name }))
          }
          run(m, w, () => [c], got)
          for (const how of ["get", "set"] as const) accessor(m, how, key, isStatic(m), this.read(m, got, { name: how }, true))
          const r = this.fresh(); this.call(m, { is: "value", p: this.read(m, got, { name: "init" }, true) }, [this.self(k, isStatic(m)), first], r); this.set(to, key, r)
          continue
        }
        run(m, v, () => [c])
        if (ts.isAccessor(m)) { accessor(m, ts.isGetAccessor(m) ? "get" : "set", key, isStatic(m), v); continue }
        if (ts.isPropertyDeclaration(m)) { const r = this.fresh(); this.call(m, { is: "value", p: v }, [this.self(k, isStatic(m)), this.sub(to, path(key))], r); this.set(to, key, r) } // it gives a function that makes the first value
        else this.set(to, key, v)
      }
    }
    const v = this.fresh()
    this.copy(v, this.self(k, true))
    for (const c of k.members) if (ts.isConstructorDeclaration(c)) for (const p of c.parameters) run(p, v, () => [none, none])
    const has = ts.getDecorators(k)?.length
    if (has) metadata(k, v, k.members.flatMap(m => ts.isConstructorDeclaration(m) ? m.parameters.map(p => p.type) : []))
    const c = has && !old ? context(k, v, true) : none
    run(k, v, () => old ? [] : [c])
    if (this.replaced(k)) this.copy(this.sub(S, " decorated"), v)
  }

  // ---- variables and patterns
  /** Puts a value into a variable, or the variables of a pattern. */
  bind(d: ts.Node, n: ts.BindingName, v: Name, init?: ts.Expression) {
    if (!init && this.passed(d)) return
    if (init) v = this.both(v, this.expr(init))
    if (ts.isIdentifier(n)) return this.keep(d, n, v)
    if (ts.isObjectBindingPattern(n)) {
      for (const e of n.elements) {
        if (e.dotDotDotToken) { this.accessor(e, "get", v, { numeric: false }, [], none); this.bind(e, e.name, v); continue }
        const k = e.propertyName ?? e.name as ts.Identifier
        if (ts.isComputedPropertyName(k)) this.text(k.expression)
        const key = this.p.keyOfName(k), told = this.p.any("way", ways.tag) && "name" in key ? this.toldValue(e, this.c.getPropertyOfType(this.type(n), key.name), v) : none
        this.bind(e, e.name, told.text ? this.both(this.read(e, v, key), told) : this.read(e, v, key), e.initializer)
      }
      return
    }
    if (!n.elements.length) return void this.own(n, v, "@@iterator")
    const each = this.iterate(n, v, false)
    n.elements.forEach((e, i) => {
      if (ts.isOmittedExpression(e)) return
      this.bind(e, e.name, e.dotDotDotToken ? this.list(each) : this.nth(v, i, each), e.initializer)
    })
  }
  nth(v: Name, i: number, each: Name): Name { const d = this.fresh(); this.part(d, v, { index: i }); if (this.p.makes("@@iterator")) this.copy(d, each); return d }
  list(each: Name): Name { const [d, o] = this.object(); this.copy(this.sub(o, "[*]"), each); this.copy(this.sub(o, "[?]"), each); return d }

  /** A variable gets this value. */
  keep(d: ts.Node, at: ts.Identifier, v: Name) {
    const p = this.place(d)
    this.copy(p, v)
    this.kept.set(d, [...this.kept.get(d) ?? [], { at, v }])
  }
  /** What a text can be where it is read, as in `x += e`. Its place has all that it ever gets, this one too, and so nobody would know how often `e` is there. Where no loop comes
  back to this line, only what the source writes above it can be in it, from the last one that runs each time. */
  before(x: ts.Node): Name | undefined {
    const d = ts.isIdentifier(x) && this.p.symbol(x)?.valueDeclaration
    if (!d || !ts.isIdentifier(x) || !this.plain(this.type(x)) || !(ts.isVariableDeclaration(d) || ts.isParameter(d)) || !ts.isIdentifier(d.name) || d.getSourceFile() !== this.f) return
    const around = (n: ts.Node): ts.Node => { let p = n.parent; while (!ts.isFunctionLike(p) && !ts.isSourceFile(p) && !ts.isClassLike(p)) p = p.parent; return p }
    const home = ts.isParameter(d) ? d.parent : around(d), list = ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) ? d.parent : undefined
    if (ts.isSourceFile(home) && !ts.isExternalModule(home) || !ts.isParameter(d) && !list) return
    if (around(x) !== home) return
    const scope = list && list.flags & ts.NodeFlags.BlockScoped ? list.parent.parent : home
    for (let n: ts.Node = x; n !== scope; n = n.parent) if (ts.isIterationStatement(n, false) || ts.isSourceFile(n)) return
    const up: ts.Node[] = []
    for (let n: ts.Node = x; n !== scope.parent && n; n = n.parent) up.push(n)
    let all = this.written.get(d)
    if (all === undefined) {
      const found: ts.Identifier[] = []
      let fine = true
      const look = (n: ts.Node): void => {
        if (ts.isIdentifier(n) && n.text === x.text && n !== d.name && writes(n) && this.p.symbol(n)?.valueDeclaration === d) {
          let t: ts.Node = n
          while (bare(t.parent) === n) t = t.parent
          const b = t.parent
          if (around(n) !== home || !ts.isBinaryExpression(b) || b.left !== t || b.operatorToken.kind !== K.EqualsToken && b.operatorToken.kind !== K.PlusEqualsToken) fine = false
          found.push(n)
        }
        ts.forEachChild(n, look)
      }
      look(home)
      this.written.set(d, all = fine && found)
    }
    const kept = this.kept.get(d) ?? []
    if (!all || all.some(n => n.pos < x.pos && !kept.some(k => k.at === n)) || (ts.isParameter(d) || d.initializer) && !kept.some(k => k.at === d.name)) return
    const from: Name[] = []
    for (const k of kept.filter(k => k.at.pos < x.pos).sort((a, b) => b.at.pos - a.at.pos)) {
      from.push(k.v)
      let n: ts.Node = k.at
      while (!ts.isStatement(n) && !ts.isFunctionLike(n)) n = n.parent
      // It stands by itself in a list of statements that this one is in too.
      if (up.includes(n.parent) && (ts.isBlock(n.parent) || ts.isSourceFile(n.parent) || ts.isCaseOrDefaultClause(n.parent)) && (ts.isVariableStatement(n) || ts.isExpressionStatement(n) && ts.isBinaryExpression(n.expression) && bare(n.expression.left) === k.at)) break
    }
    if (from.length > 6) return
    return this.both(...from)
  }
  kept = new Map<ts.Node, { at: ts.Identifier; v: Name }[]>()
  written = new Map<ts.Node, ts.Identifier[] | false>() // each place that writes to it, if all are plain ones in its own function

  /** `target = v`, where the target can be a pattern. */
  assign(target: ts.Node, v: Name): void {
    const t = bare(target)
    if (ts.isIdentifier(t)) {
      const s = this.p.symbol(t), d = s?.valueDeclaration
      if (d && (ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isBindingElement(d)) && this.p.isCode(d) && !this.ambient(d)) this.keep(d, t, v)
      else { this.copy(this.far(`.${t.text}`, t.text), v); if (s && this.isLibrary(s)) this.call(t, { is: "known", f: { ...this.outer(s, t.text), text: `set ${t.text}` } }, [none, v]) }
    } else if (ts.isPropertyAccessExpression(t)) {
      if (this.exports(t)) return this.copy(this.exports(t)!, v)
      const x = this.expr(t.expression)
      if (t.expression.kind === K.SuperKeyword) this.above(t, this.p.symbol(t.name), x, none, v)
      this.store(t, t, x, this.p.keyOfName(t.name), v)
    } else if (ts.isElementAccessExpression(t)) {
      const x = this.expr(t.expression)
      this.text(t.argumentExpression)
      this.store(t, t, x, this.p.key(t.argumentExpression), v)
    } else if (ts.isObjectLiteralExpression(t)) {
      for (const p of t.properties) {
        if (ts.isSpreadAssignment(p)) { this.accessor(p, "get", v, { numeric: false }, [], none); this.assign(p.expression, v); continue }
        if (!ts.isPropertyAssignment(p) && !ts.isShorthandPropertyAssignment(p)) continue
        if (ts.isComputedPropertyName(p.name)) this.text(p.name.expression)
        let x = this.read(p, v, this.p.keyOfName(p.name))
        if (ts.isShorthandPropertyAssignment(p) && p.objectAssignmentInitializer) x = this.both(x, this.expr(p.objectAssignmentInitializer))
        this.assign(ts.isPropertyAssignment(p) ? p.initializer : p.name, x)
      }
    } else if (ts.isArrayLiteralExpression(t)) {
      const each = this.iterate(t, v, false)
      t.elements.forEach((e, i) => { if (!ts.isOmittedExpression(e)) this.assign(ts.isSpreadElement(e) ? e.expression : e, ts.isSpreadElement(e) ? this.list(each) : this.nth(v, i, each)) })
    } else if (ts.isBinaryExpression(t) && t.operatorToken.kind === K.EqualsToken) this.assign(t.left, this.both(v, this.expr(t.right)))
    else this.any(`= to a ${K[t.kind]}`)
  }
  /** The object that a file in CommonJS starts with. */
  exported(f: ts.SourceFile): Name { const u = this.p.unitOf(f) ?? ""; return { unit: u, word: "", text: `${u} exports` } }
  isOwnExports(e: ts.Node): boolean {
    if (!isExports(e) || !isCommon(this.f)) return false
    const ds = this.c.getSymbolAtLocation(ts.isIdentifier(e) ? e : (e as ts.PropertyAccessExpression).expression)?.declarations ?? []
    return !ds.some(d => d.getSourceFile() === this.f && (ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isFunctionDeclaration(d) || ts.isBindingElement(d)))
  }
  /** `module.exports` of a file in CommonJS. */
  exports(t: ts.Node): Name | undefined {
    return ts.isPropertyAccessExpression(t) && t.name.text === "exports" && ts.isIdentifier(t.expression) && t.expression.text === "module" && isCommon(this.f) ? this.local(" module.exports") : undefined
  }

  // ---- calls that the language makes
  /** Calls the part `m` of a value, if anything in the project can be there. */
  own(at: ts.Node, x: Name, m: string, args: Name[] = [], dropped = false): Name {
    if (!x.text || !this.p.makes(m)) return none
    const f = this.fresh(), d = dropped ? none : this.fresh()
    this.part(f, x, { name: m }, true)
    if (this.p.hooks(m)) this.accessor(at, "get", x, { name: m }, [], f)
    return this.call(at, { is: "value", p: f }, [x, ...args], d)
  }
  wait(at: ts.Node, v: Name): Name {
    if (!v.text) return none
    const d = this.both(v)
    this.load(d, v, "<await>")
    if (this.p.makes("then")) { // its value comes through a function that it gets, and no step says so
      this.own(at, v, "then", [this.value({ is: "func", func: { unit: "library", word: "", text: "library resolve" } })])
      this.is(d, outside)
    }
    return d
  }
  iterate(at: ts.Node, x: Name, async: boolean): Name {
    const d = this.fresh()
    this.part(d, x, { numeric: true })
    for (const m of async ? ["@@asyncIterator", "@@iterator"] : ["@@iterator"]) {
      const it = this.own(at, x, m)
      if (!it.text) continue
      let r = this.own(at, it, "next")
      if (async) r = this.wait(at, r)
      if (r.text) this.copy(d, this.read(at, r, { name: "value" }))
      this.own(at, it, "return")
      if (ts.isYieldExpression(at)) this.own(at, it, "throw") // `yield*` hands it on
    }
    return async ? this.wait(at, d) : d
  }
  /** What stands for a text, a number or a key here. An object is asked for it. */
  text(e: ts.Expression): Name { return this.asText(e, this.expr(e)) }
  asText(at: ts.Node, v: Name): Name {
    // By its type it is a text or a number already. A cast can say so of an object, and then that is asked. But what comes of it is no object.
    const plain = ts.isExpression(at) && this.plain(this.type(at))
    if (!v.text) return v
    const d = this.both(v)
    for (const m of ["@@toPrimitive", "toString", "valueOf", "join"]) { const r = this.own(at, v, m, [], plain); if (!plain) this.copy(d, r) } // a list is asked for `join`
    for (const name of ["@@toStringTag", "name", "message"]) if (this.p.hooks(name)) this.accessor(at, "get", v, { name }, [], none) // the last two of an error
    if (this.p.makes("toString")) { const each = this.fresh(); this.load(each, v, "[*]"); this.own(at, each, "toString") } // the text of a list
    return d
  }
  join(a: Name, b: Name): Name {
    const empty = (x: Name) => x.text ? x : this.value(any)
    const d = this.fresh()
    this.add({ is: "join", d, a: empty(a), b: empty(b) })
    return d
  }

  // ---- calls in the source
  /** Which function a call means, and its arguments with `this` first. */
  callee(e: ts.Expression, args: Name[], spread: boolean): [Callee, Name[]] {
    const b = bare(e)
    if (spread) args = this.each(args)
    const known = (g: FnNode, self: Name): [Callee, Name[]] => [{ is: "known", f: this.entry(g) }, this.fit(g, self, args, spread)]
    const inProject = (g: FnNode | undefined): g is FnNode => !!g && this.p.isCode(g)
    if (ts.isIdentifier(b)) {
      const s = this.p.symbol(b), g = this.fnOf(s)
      if (inProject(g)) return known(g, none)
      const l = s && this.isLibrary(s) && !this.p.writes(s.name) ? this.outer(s, s.name) : this.unknownLibrary(b)
      if (l) return [{ is: "known", f: l }, [none, ...args]]
    } else if (isFn(b)) { this.expr(b as ts.ArrowFunction); return known(b, none) }
    else if (ts.isPropertyAccessExpression(b) || ts.isElementAccessExpression(b)) {
      const s = this.partOf(b), g = this.fnOf(s), k: Key = ts.isPropertyAccessExpression(b) ? this.p.keyOfName(b.name) : this.p.key(b.argumentExpression), word = "name" in k ? k.name : ""
      if (b.expression.kind === K.SuperKeyword) {
        const self = this.this_(b)
        if (inProject(g)) return known(g, self)
        if (s && !this.isLibrary(s)) return [{ is: "value", p: this.expr(b) }, [self, ...args]] // a getter or a field that has a function
        return [{ is: "known", f: s && this.isLibrary(s) ? this.outer(s, s.name) : { unit: "library", word: "", text: `super ${word}` } }, [none, ...args]]
      }
      if (inProject(g) && this.namesModule(b.expression) && !ts.isClassLike(g.parent) && !ts.isObjectLiteralExpression(g.parent) && !this.p.writes(word) && !ts.isBinaryExpression(g.parent)) { this.expr(b.expression); return known(g, none) } // of a namespace
      const x = this.expr(b.expression)
      if (ts.isElementAccessExpression(b)) this.text(b.argumentExpression)
      // A name that only a run knows can be the one of each member, also if the code has a cast there.
      const each = !("name" in k) && this.p.any("way", ways.tag) ? this.c.getPropertiesOfType(this.type(bare(b.expression) as ts.Expression)) : []
      for (const [what, name] of each.length ? each.flatMap(s => this.told(s)) : this.told(s)) this.call(b, { is: "known", f: { unit: "library", word: "", text: `library doc ${what}` } }, [x, this.value({ is: "text", text: name }), ...args]) // a class has its code too
      const l = s ? this.isLibrary(s) ? this.outer(s, s.name) : undefined : this.unknownLibrary(b)
      if (l) {
        if (!this.ofLibrary(b.expression) && x.text && this.p.makes(word)) this.own(b, x, word, args)
        return [{ is: "known", f: l }, [x, ...args]]
      }
      if (x.text && this.byLanguage(b).length) return [{ is: "value", p: this.read(b, x, k, false, true) }, [x, ...args]]
      const f = this.read(b, x, k)
      // A value without a type can be a list or a map, also if something of the project has a method with this name.
      if (x.text && "name" in k && this.type(b.expression).flags & (T.Any | T.Unknown) && this.p.ofLanguage(k.name)) return [{ is: "value", p: this.both(f, this.other()) }, [x, ...args]]
      return [{ is: "value", p: f }, [x, ...args]]
    }
    return [{ is: "value", p: this.expr(e) }, [none, ...args]]
  }
  /** The types of the language that a value without a type can be here, if it is asked for a method of them. */
  byLanguage(b: ts.Node): string[] {
    return ts.isPropertyAccessExpression(b) && this.type(b.expression).flags & (T.Any | T.Unknown) ? this.p.languageTypes(b.name.text) : []
  }
  /** What a comment says of a member, as a generator writes it. A row can know what a call of it does. */
  told(s: ts.Symbol | undefined): [string, string][] {
    if (!s || !this.p.any("way", ways.tag)) return []
    return (s.declarations ?? []).flatMap(d => {
      if (!ts.isTypeElement(d) && !ts.isMethodDeclaration(d) || this.p.outside(d)) return []
      const text = d.getSourceFile().text, comments = (n: ts.Node) => (ts.getLeadingCommentRanges(text, n.pos) ?? []).map(c => text.slice(c.pos, c.end))
      const own = comments(d), around = ts.isInterfaceDeclaration(d.parent) || ts.isClassDeclaration(d.parent) ? comments(d.parent) : []
      return own.flatMap(c => [...ts.isTypeElement(d) ? tags(c) : [], ...around.flatMap(a => tagsIn(a, c))])
    })
  }
  /** Such a member as a value: a function that makes this call. */
  toldValue(at: ts.Node, s: ts.Symbol | undefined, x: Name, part = ""): Name {
    const told = this.told(s)
    if (!told.length) return none
    const name = this.local(` told ${++this.n}`), ps = [0, 1, 2, 3].map(i => this.sub(name, `(${i})`)), around = this.w, all = this.p.namesOf(this.f)!
    let up = at
    while (!all.at(up) || all.at(up)!.kind === "inner") up = up.parent
    this.unit.fns.push({ name, line: this.line(at), method: false, params: ps, outs: [none] })
    this.unit.decls.push({ name, shown: all.at(up)!.shown + part, file: this.u, first: 0, last: 0, kind: "inner", test: false, registered: false, note: "" })
    this.w = { name, out: none, async: false }
    for (const [what, text] of told) this.call(at, { is: "known", f: { unit: "library", word: "", text: `library doc ${what}` } }, [x, this.value({ is: "text", text }), ...ps.slice(1)])
    this.w = around
    return this.value({ is: "func", func: name })
  }
  /** Is this a name of a library, or a part of one? */
  ofLibrary(e: ts.Node): boolean {
    e = bare(e)
    return ts.isIdentifier(e) ? this.isLibrary(this.p.symbol(e)) : ts.isPropertyAccessExpression(e) && this.ofLibrary(e.expression)
  }
  /** The arguments in the form of the parameters: the rest of them as one. */
  fit(g: { parameters: ts.NodeArray<ts.ParameterDeclaration> } & ts.Node, self: Name, args: Name[], spread: boolean): Name[] {
    const ps = real(g), n = ps.length, rest = !!ps[n - 1]?.dotDotDotToken
    const out = [self], last = rest ? n - 1 : n
    if (spread) args = Array(Math.max(n, 1)).fill(this.both(...args))
    for (let i = 0; i < last; i++) out.push(args[i] ?? none)
    if (rest) out.push(this.both(...args.slice(last)))
    if (usesArguments(g)) out.push(this.both(...args))
    return out
  }
  /** With a spread nobody knows which argument is which. */
  each(as: Name[]): Name[] { return Array(8).fill(this.both(...as)) }
  args(as: readonly ts.Expression[] | undefined): [Name[], boolean] {
    let spread = false
    const out = (as ?? []).map(a => { if (!ts.isSpreadElement(a)) return this.expr(a); spread = true; return this.iterate(a, this.expr(a.expression), false) })
    return [out, spread]
  }

  call_(e: ts.CallExpression): Name {
    const b = bare(e.expression)
    const out = this.fresh()
    if (b.kind === K.SuperKeyword) { const [as, s] = this.args(e.arguments); const k = this.thisOf(e); const B = k && "cls" in k ? this.baseOf(k.cls) : undefined; const c = B?.members.find(m => ts.isConstructorDeclaration(m) && m.body) as ts.ConstructorDeclaration | undefined; this.up(c ? this.fit(c, none, as, s) : [none, ...(s ? Array(6).fill(this.both(...as)) : as)], e); return none }
    if (b.kind === K.ImportKeyword || ts.isIdentifier(b) && b.text === "require" && e.arguments.length === 1) {
      const a = e.arguments[0]
      const m = a && this.p.moduleOf(a, this.f)
      if (b.kind !== K.ImportKeyword && !m) {
        const x = required(e)
        if (x && !/^[./]/.test(x.text) && !this.c.getSymbolAtLocation(x)) { const v = this.value({ is: "func", func: { unit: "library", word: "", text: `library ${x.text.replace(/^node:/, "")}.default` } }); this.strange(v); return v }
      } else {
        if (m) { this.runs(e, m); const v = this.module(m); return b.kind === K.ImportKeyword ? this.both(v, this.wait(e, v)) : v }
        if (a && ts.isStringLiteralLike(a) && !a.text.startsWith(".")) return this.strange()
        if (a) this.text(a)
        this.call(e, { is: "value", p: this.any("import of a text that is not known") }, [], out)
        return this.both(out, this.any("import of a text that is not known"))
      }
    }
    const made = this.assigned(e, b)
    if (made) return made
    const [as, s] = this.args(e.arguments)
    if (ts.isIdentifier(b) && b.text === "eval" && this.isLibrary(this.p.symbol(b))) return this.call(e, { is: "value", p: this.any("eval") }, as, out) // runs a text here
    const [c, xs] = this.callee(e.expression, as, s)
    // `data.items.map(f)` runs `f` if that is a list, and nobody has to know a type for it.
    if (c.is === "value" && xs[0]?.text) for (const t of this.byLanguage(b)) { const word = (b as ts.PropertyAccessExpression).name.text; this.call(e, { is: "known", f: { unit: "library", word, text: `library js.${t}.${word}` } }, xs, out) }
    return this.ran(e, c, xs, out)
  }
  /** Does this begin at something that nothing here declares, as `client` in `client.of(x).list`? */
  fromNowhere(e: ts.Expression, deep = 0): boolean {
    const b = bare(e) as ts.Expression
    if (ts.isCallExpression(b) || ts.isNewExpression(b)) return ts.isIdentifier(b.expression) && b.expression.text === "require" ? !this.p.moduleOf(b.arguments?.[0] as ts.Expression, b.getSourceFile()) : this.fromNowhere(b.expression, deep)
    if (ts.isPropertyAccessExpression(b) || ts.isElementAccessExpression(b) || ts.isAwaitExpression(b)) return this.fromNowhere(b.expression, deep)
    if (!ts.isIdentifier(b)) return false
    const s = this.p.symbol(b), d = s?.valueDeclaration ?? s?.declarations?.[0]
    if (!d || d.getSourceFile().isDeclarationFile || ts.isFunctionDeclaration(d) && this.ambient(d)) return true
    return deep < 5 && ts.isVariableDeclaration(d) && !!d.initializer && this.fromNowhere(d.initializer, deep + 1)
  }
  /** The call, and what it gives. Of a library only the type is known here, and that stands beside the result. */
  ran(e: ts.Expression, c: Callee, args: Name[], out: Name): Name {
    // What a method of the language gives is said by the calls beside this one, as for `data.items.filter(f)`.
    if (c.is === "value" && out.text && this.type(e).flags & T.Any && !(ts.isCallExpression(e) && this.byLanguage(bare(e.expression)).length) && this.fromNowhere(e)) this.strange(out)
    if (c.is !== "known" || this.p.files.has.has(c.f.unit)) return this.call(e, c, args, out)
    const v = this.given(this.type(e))
    if (!v.text) return this.call(e, c, args)
    this.copy(this.sub(out, " by its type"), v)
    return this.call(e, c, args, out)
  }
  runs(at: ts.Node, m: ts.SourceFile) { this.call(at, { is: "known", f: this.fn(m) }, []) }

  new_(e: ts.NewExpression): Name {
    const [as0, s] = this.args(e.arguments), as = s ? this.each(as0) : as0
    const b = bare(e.expression)
    const sym = ts.isIdentifier(b) ? this.p.symbol(b) : ts.isPropertyAccessExpression(b) ? this.p.symbol(b.name) : undefined
    const k = ts.isClassExpression(b) ? b : this.classOf(sym)
    const out = this.fresh()
    if (k) {
      if (k === b) this.expr(k as ts.ClassExpression)
      let c: ts.ConstructorDeclaration | undefined
      for (let x: ts.ClassLikeDeclaration | undefined = k; x && !c; x = this.baseOf(x)) c = x.members.find((m): m is ts.ConstructorDeclaration => ts.isConstructorDeclaration(m) && !!m.body)
      return this.call(e, { is: "known", f: this.ctor(k) }, c && c.parent === k ? this.fit(c, none, as, s) : [none, ...(s ? Array(6).fill(this.both(...as)) : as)], out)
    }
    const l = sym && this.isLibrary(sym) && (ts.isIdentifier(b) || this.ofLibrary(b)) ? this.outer(sym, sym.name) : this.unknownLibrary(b)
    if (l) return this.ran(e, { is: "known", f: l }, [none, ...as], out)
    const [o] = this.object(), f = this.expr(e.expression)
    if (this.p.any("apart", "prototype")) this.load(o, f, ".prototype")
    this.call(e, { is: "value", p: f }, [o, ...as], out)
    return this.both(o, out)
  }

  /** `super.x`: the accessor of the class above. */
  above(at: ts.Node, s: ts.Symbol | undefined, self: Name, out: Name, v?: Name) {
    for (const g of s?.declarations ?? []) if ((v ? ts.isSetAccessor(g) : ts.isGetAccessor(g)) && this.p.isCode(g)) this.call(at, { is: "known", f: this.fn(g) }, [self, v ?? none], out)
  }

  /** The members of a type that have such a comment. */
  tagged = new Map<ts.Type, ts.Symbol[]>()

  // ---- expressions: each kind of syntax has a case, or is not known
  exprs(...es: (ts.Expression | undefined)[]) { for (const e of es) if (e) this.expr(e) }
  /** The value of an expression. */
  expr(e: ts.Expression): Name {
    const x = this.byKind(e)
    return x.text && givers.has(e.kind) && this.p.any("way", ways.tag) ? this.toldBy(e, x) : x
  }
  /** A client can be given where a type without the comments of generated code is asked for, such as an interface by hand. Who calls a member there sees no comment, so the value takes
   * with it what its own type says of these members. Each is a function with a name of its own, such as `load.get`: who only hands the client on sends nothing. */
  toldBy(e: ts.Expression, x: Name): Name {
    const own = this.type(e)
    // `const { get } = client` has a type of its own for the pattern, and the client's comments are read there.
    if (own.flags & (T.Any | T.Unknown) || ts.isVariableDeclaration(e.parent) && !e.parent.type && !ts.isIdentifier(e.parent.name)) return x
    let ps = this.tagged.get(own)
    if (!ps) this.tagged.set(own, ps = this.c.getPropertiesOfType(own).filter(s => this.told(s).length))
    const asked = ps.length ? this.c.getContextualType(e) : undefined
    if (!asked || asked === own) return x
    const to = this.c.getNonNullableType(asked), less = ps.filter(s => { const t = this.c.getPropertyOfType(to, s.name); return t && !this.told(t).length })
    if (!less.length) return x
    const [d, o] = this.object()
    for (const s of less) this.set(o, { name: s.name }, this.toldValue(e, s, x, `.${s.name}`))
    return this.both(x, d)
  }
  byKind(e: ts.Expression): Name {
    this.here = e
    switch (e.kind) {
      case K.NumericLiteral: case K.BigIntLiteral: case K.TrueKeyword: case K.FalseKeyword: case K.NullKeyword: case K.OmittedExpression: return none
      // It is an object, and that counts only if somebody gives one of these to such an object.
      case K.RegularExpressionLiteral: return ["exec", "flags", "@@match", "@@matchAll", "@@replace", "@@search", "@@split"].some(m => this.p.makes(m)) ? this.object()[0] : none
      case K.StringLiteral: case K.NoSubstitutionTemplateLiteral: return this.value({ is: "text", text: (e as ts.StringLiteralLike).text })
      case K.Identifier: return this.name(e as ts.Identifier)
      case K.ThisKeyword: return this.this_(e)
      case K.SuperKeyword: return this.this_(e)
      case K.ParenthesizedExpression: case K.AsExpression: case K.SatisfiesExpression: case K.NonNullExpression: case K.TypeAssertionExpression: case K.ExpressionWithTypeArguments: case K.PartiallyEmittedExpression:
        return this.expr((e as ts.ParenthesizedExpression).expression)
      case K.FunctionExpression: case K.ArrowFunction: {
        const f = e as ts.ArrowFunction
        if (!this.done.has(f)) { this.done.add(f); this.define(f) }
        let p: ts.Node = f.parent
        while (bare(p) !== p) p = p.parent
        if (ts.isCallExpression(p) && bare(p.expression) === f) return none
        return this.func(f)
      }
      case K.ClassExpression: {
        const k = e as ts.ClassExpression
        if (!this.done.has(k)) { this.done.add(k); this.class_(k) }
        return this.classValue(k)
      }
      case K.ObjectLiteralExpression: return this.objectLiteral(e as ts.ObjectLiteralExpression)
      case K.ArrayLiteralExpression: return this.arrayLiteral(e as ts.ArrayLiteralExpression)
      case K.PropertyAccessExpression: {
        const a = e as ts.PropertyAccessExpression
        if (this.exports(a)) return this.exports(a)!
        const s = this.partOf(a)
        if (a.expression.kind !== K.ThisKeyword && s && (s.flags & (F.Function | F.Class | F.Enum | F.ValueModule | F.EnumMember) || s.valueDeclaration && ts.isVariableDeclaration(s.valueDeclaration)) && !this.isLibrary(s)) {
          if (this.namesModule(a.expression)) return this.p.writes(a.name.text) ? this.both(this.of(s, a), this.read(a, this.expr(a.expression), this.p.keyOfName(a.name))) : this.of(s, a)
        }
        const x = this.expr(a.expression)
        const part = this.libraryPart(a), told = part ? none : this.toldValue(a, s, x)
        const r = this.read(a, x, this.p.keyOfName(a.name), !!part), d = told.text ? this.both(r, told) : r
        if (a.expression.kind === K.SuperKeyword) {
          this.above(a, s, x, d)
          const c = this.thisOf(a), base = c && "cls" in c ? this.baseOf(c.cls) : undefined
          if (base && c && "cls" in c) this.copy(d, this.sub(this.obj(base, c.static), `.${a.name.text}`)) // also if this class has one of its own
        }
        return part ? this.fromPart(a, part, s, x, d) : d
      }
      case K.ElementAccessExpression: {
        const a = e as ts.ElementAccessExpression
        const x = this.expr(a.expression), part = this.libraryPart(a)
        this.text(a.argumentExpression)
        const d = this.read(a, x, this.p.key(a.argumentExpression), !!part)
        return part ? this.fromPart(a, part, this.partOf(a), x, d) : d
      }
      case K.CallExpression: return this.call_(e as ts.CallExpression)
      case K.NewExpression: return this.new_(e as ts.NewExpression)
      case K.TaggedTemplateExpression: {
        const t = e as ts.TaggedTemplateExpression
        const as = ts.isTemplateExpression(t.template) ? t.template.templateSpans.map(s => this.expr(s.expression)) : []
        const [c, xs] = this.callee(t.tag, [this.value({ is: "obj", at: this.library, size: 0 }), ...as], false)
        return this.ran(t, c, xs, this.fresh())
      }
      case K.TemplateExpression: {
        const t = e as ts.TemplateExpression
        let d = this.value({ is: "text", text: t.head.text })
        for (const s of t.templateSpans) { d = this.join(d, this.text(s.expression)); if (s.literal.text) d = this.join(d, this.value({ is: "text", text: s.literal.text })) }
        return d
      }
      case K.BinaryExpression: return this.binary(e as ts.BinaryExpression)
      case K.PrefixUnaryExpression: case K.PostfixUnaryExpression: {
        const u = e as ts.PrefixUnaryExpression
        if (u.operator === K.ExclamationToken) { this.expr(u.operand); return none }
        this.text(u.operand)
        if (u.operator === K.PlusPlusToken || u.operator === K.MinusMinusToken) this.assign(u.operand, none)
        return none
      }
      case K.ConditionalExpression: { const c = e as ts.ConditionalExpression; this.expr(c.condition); return this.both(this.expr(c.whenTrue), this.expr(c.whenFalse)) }
      case K.AwaitExpression: return this.wait(e, this.expr((e as ts.AwaitExpression).expression))
      case K.YieldExpression: {
        const y = e as ts.YieldExpression
        const v = y.expression ? this.expr(y.expression) : none
        const to = this.w.yields ?? none
        if (y.asteriskToken) { const x = this.iterate(y, v, this.w.async); this.copy(to, x); return x }
        this.copy(to, this.w.async ? this.wait(y, v) : v)
        return this.w.yields ? this.sub(this.w.name, "(1)") : this.any("yield") // what `next` gets
      }
      case K.TypeOfExpression: case K.VoidExpression: this.expr((e as ts.VoidExpression).expression); return none
      case K.DeleteExpression: {
        const x = bare((e as ts.DeleteExpression).expression)
        if (ts.isPropertyAccessExpression(x)) this.accessor(e, "delete", this.expr(x.expression), { name: x.name.text }, [], none)
        else if (ts.isElementAccessExpression(x)) { const o = this.expr(x.expression); this.text(x.argumentExpression); this.accessor(e, "delete", o, { numeric: false }, [], none) }
        else this.expr(x as ts.Expression)
        return none
      }
      case K.SpreadElement: return this.iterate(e, this.expr((e as ts.SpreadElement).expression), false)
      case K.MetaProperty: return this.w && (e as ts.MetaProperty).keywordToken === K.NewKeyword ? this.newTarget(e) : this.other()
      case K.JsxElement: case K.JsxSelfClosingElement: case K.JsxFragment: return this.jsx(e as ts.JsxElement | ts.JsxSelfClosingElement | ts.JsxFragment)
      case K.JsxExpression: { const j = e as ts.JsxExpression; return j.expression ? this.expr(j.expression) : none }
      case K.JsxText: case K.JsxTextAllWhiteSpaces: return none
      case K.PrivateIdentifier: return none // `#x in o`
      default: {
        ts.forEachChild(e, c => { if (ts.isExpression(c)) this.expr(c) })
        return this.any(K[e.kind])
      }
    }
  }
  done = new Set<ts.Node>()
  /** `x.name`, where a library describes `name`: its function, or what it gives. */
  fromPart(a: ts.PropertyAccessExpression | ts.ElementAccessExpression, part: Name, s: ts.Symbol | undefined, x: Name, d: Name): Name {
    if (s && s.flags & (F.Method | F.Function)) return this.both(d, this.value({ is: "func", func: part }))
    if (ts.isCallExpression(a.parent) && a.parent.expression === a) return this.both(d, this.given(this.type(a)))
    return this.both(d, this.ran(a, { is: "known", f: { ...part, text: `get ${part.text}` } }, [x], this.fresh()))
  }

  newTarget(e: ts.Node): Name {
    const t = this.thisOf(e)
    return t && "cls" in t ? this.self(t.cls, true) : this.any("new.target")
  }
  name(e: ts.Identifier): Name {
    if (e.text === "globalThis" && !this.c.getSymbolAtLocation(e)?.declarations?.length) return this.single(globalThis_)
    if (e.text === "exports" && this.isOwnExports(e)) return this.value({ is: "obj", at: this.exported(this.f), size: 0 })
    if (e.text === "undefined") return none
    if (e.text === "arguments" && this.c.getSymbolAtLocation(e)?.name === "arguments" && !this.c.getSymbolAtLocation(e)?.declarations?.length) {
      const f = ts.findAncestor(e, n => isFn(n) && !ts.isArrowFunction(n)) as FnNode | undefined
      if (!f) return this.any("arguments")
      const n = ts.isConstructorDeclaration(f) ? this.ctor(f.parent as ts.ClassDeclaration) : this.entry(f)
      return this.list({ ...n, text: `${n.text}(${real(f).length + 1})` })
    }
    const whole = this.c.getSymbolAtLocation(e)?.declarations?.[0]
    if (whole && ts.isNamespaceImport(whole)) { const m = this.p.moduleOf(whole.parent.parent.moduleSpecifier, this.f); if (m && isCommon(m)) return this.module(m) } // with its `default`
    const s = this.p.symbol(e)
    if (s?.declarations?.length) return this.p.said.of(this.u).sets.has(e.text) && this.before(e) || this.of(s, e)
    const u = this.unknownLibrary(e)
    if (u) return this.strange(this.value({ is: "func", func: u }))
    return this.both(this.far(`.${e.text}`, e.text), this.strange())
  }

  /** `Object.assign({ … }, x, y)` makes a new object as `{ …, ...x, ...y }` does, if no setter of it can run. So nobody has to look for what it brings at each read of a part. */
  assigned(e: ts.CallExpression, b: ts.Node): Name | undefined {
    const [to, ...from] = e.arguments
    if (!to || !ts.isPropertyAccessExpression(b) || b.name.text !== "assign" || !ts.isIdentifier(b.expression) || b.expression.text !== "Object" || !this.isLibrary(this.p.symbol(b.expression))) return
    const o = bare(to)
    if (!ts.isObjectLiteralExpression(o) || o.properties.some(p => ts.isAccessor(p) || p.name && (ts.isComputedPropertyName(p.name) || p.name.getText().includes("__proto__"))) || from.some(x => ts.isSpreadElement(x))) return
    const d = this.both(this.objectLiteral(o))
    for (const x of from) { const v = this.expr(x); this.accessor(x, "get", v, { numeric: false }, [], this.sub(this.literal(o), "{?}")); this.copy(d, v) }
    return d
  }
  objectLiteral(e: ts.ObjectLiteralExpression): Name {
    const o = this.literal(e), d = { ...o, text: `${o.text} value` }
    this.is(d, { is: "obj", at: o, size: 0 })
    let inst = false
    for (const p of e.properties) {
      if (p.name && ts.isComputedPropertyName(p.name)) this.text(p.name.expression)
      const k: Key = p.name ? this.p.keyOfName(p.name) : { numeric: false }
      // Who looks for a part wants to know if it is surely there, and not only what can be there.
      if ("name" in k && (!(ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) || this.sure(ts.isPropertyAssignment(p) ? p.initializer : p.name))) this.is(this.sub(o, " has"), { is: "text", text: k.name })
      switch (p.kind) {
        case K.PropertyAssignment: {
          const v = this.expr(p.initializer)
          if ("name" in k && k.name === "__proto__" && !ts.isComputedPropertyName(p.name)) this.copy(d, v); else this.set(o, k, v)
          break
        }
        case K.ShorthandPropertyAssignment: this.set(o, k, this.name(p.name)); break
        case K.MethodDeclaration: this.define(p); this.set(o, k, this.value({ is: "func", func: this.entry(p) })); break
        case K.GetAccessor: case K.SetAccessor: inst = true; this.define(p); this.accessorOf(o.text, p, k); break
        case K.SpreadAssignment: { // its parts are parts of this one, so the value is both objects
          const v = this.expr(p.expression)
          this.accessor(p, "get", v, { numeric: false }, [], this.sub(o, "{?}"))
          this.copy(d, v)
          break
        }
        default: p satisfies never
      }
    }
    if (inst) this.is(d, { is: "inst", type: o.text })
    const t = this.p.any("way", ways.tag) ? this.c.getContextualType(e) : undefined
    for (const p of t && !(t.flags & T.Any) ? e.properties : []) {
      const k = p.name && this.p.keyOfName(p.name)
      if (k && "name" in k) for (const [what, name] of this.told(this.c.getPropertyOfType(t!, k.name))) this.call(p, { is: "known", f: { unit: "library", word: "", text: `library doc given ${what}` } }, [none, this.value({ is: "text", text: name }), this.sub(o, path(k))])
    }
    return d
  }
  /** Is this never undefined? */
  sure(e: ts.Expression): boolean {
    const t = this.type(e)
    return (t.isUnion() ? t.types : [t]).every(x => !(x.flags & (T.Undefined | T.Void | T.Any | T.Unknown)))
  }
  arrayLiteral(e: ts.ArrayLiteralExpression): Name {
    const o = this.literal(e), d = { ...o, text: `${o.text} value` }
    this.is(d, { is: "obj", at: o, size: e.elements.length })
    let moved = false
    e.elements.forEach((x, i) => {
      if (ts.isSpreadElement(x)) moved = true
      const v = this.expr(x)
      this.copy(this.sub(o, moved ? "[?]" : `[${i}]`), v); this.copy(this.sub(o, "[*]"), v)
    })
    return d
  }

  binary(e: ts.BinaryExpression): Name {
    const k = e.operatorToken.kind
    switch (k) {
      case K.EqualsToken: { const v = this.expr(e.right); this.assign(e.left, v); return v }
      case K.CommaToken: this.expr(e.left); return this.expr(e.right)
      case K.BarBarToken: case K.AmpersandAmpersandToken: case K.QuestionQuestionToken: return this.both(this.expr(e.left), this.expr(e.right))
      case K.BarBarEqualsToken: case K.AmpersandAmpersandEqualsToken: case K.QuestionQuestionEqualsToken: { const v = this.both(this.expr(e.left), this.expr(e.right)); this.assign(e.left, v); return v }
      case K.PlusToken: case K.PlusEqualsToken: {
        const a = k === K.PlusEqualsToken && this.before(bare(e.left)) || this.text(e.left), b = this.text(e.right)
        const t = this.type(e).flags & (T.NumberLike | T.BigIntLike) ? none : this.join(a, b)
        if (k === K.PlusEqualsToken) this.assign(e.left, t)
        return t
      }
      case K.EqualsEqualsEqualsToken: case K.ExclamationEqualsEqualsToken: this.exprs(e.left, e.right); return none
      case K.InstanceOfKeyword: { const a = this.expr(e.left), c = this.expr(e.right); this.own(e, c, "@@hasInstance", [a]); return none }
      case K.InKeyword: { if (!ts.isPrivateIdentifier(e.left)) this.text(e.left); this.accessor(e, "has", this.expr(e.right), { numeric: false }, [], none); return none }
      case K.EqualsEqualsToken: case K.ExclamationEqualsToken: case K.LessThanToken: case K.LessThanEqualsToken: case K.GreaterThanToken: case K.GreaterThanEqualsToken:
      case K.MinusToken: case K.AsteriskToken: case K.AsteriskAsteriskToken: case K.SlashToken: case K.PercentToken: case K.LessThanLessThanToken: case K.GreaterThanGreaterThanToken: case K.GreaterThanGreaterThanGreaterThanToken: case K.AmpersandToken: case K.BarToken: case K.CaretToken:
        this.text(e.left); this.text(e.right); return none
      default:
        this.text(e.left); this.text(e.right)
        if (isAssign(k)) { this.assign(e.left, none); return none }
        return this.any(`operator ${K[k]}`)
    }
  }

  jsx(e: ts.JsxElement | ts.JsxSelfClosingElement | ts.JsxFragment): Name {
    const [d, o] = this.object()
    const open = ts.isJsxElement(e) ? e.openingElement : ts.isJsxSelfClosingElement(e) ? e : undefined
    let tag = none
    if (open) {
      const t = open.tagName
      tag = ts.isJsxNamespacedName(t) || ts.isIdentifier(t) && /^[a-z]/.test(t.text) ? this.value({ is: "text", text: t.getText(this.f) }) : this.expr(t as ts.Expression)
      for (const a of open.attributes.properties) {
        if (ts.isJsxSpreadAttribute(a)) { const v = this.expr(a.expression); this.accessor(a, "get", v, { numeric: false }, [], this.sub(o, "{?}")); this.copy(d, v) }
        else if (a.initializer) this.set(o, { name: a.name.getText(this.f) }, this.expr(a.initializer))
      }
    }
    const kids = ts.isJsxSelfClosingElement(e) ? [] : e.children.map(c => ts.isJsxExpression(c) && c.dotDotDotToken && c.expression ? this.iterate(c, this.expr(c.expression), false) : this.expr(c as ts.Expression))
    if (kids.length) this.set(o, { name: "children" }, this.list(this.both(...kids)))
    const made = this.maker(e)
    const out = this.fresh()
    if (!made) { this.call(e, { is: "known", f: { unit: "library", word: "", text: "library JSX" } }, [none, tag, d, ...kids]); return this.value({ is: "obj", at: this.library, size: 0 }) }
    const [c, xs] = typeof made === "object" && "kind" in made ? this.callee(made, [tag, d, ...kids], false) : [made, [none, tag, d, ...kids]] as [Callee, Name[]]
    return this.call(e, c, xs, out)
  }
  /** The function in the project that makes an element, if the options or the file name one. */
  maker(e: ts.Node): ts.Expression | Callee | undefined {
    const o = this.p.program.getCompilerOptions()
    if (this.p.jsxSource(this.f)) {
      const m = this.p.jsxModule(this.f), s = m && this.c.getSymbolAtLocation(m)
      const fs = s ? this.c.getExportsOfModule(s).map(x => this.fnOf(this.p.meant(x))).filter(x => !!x) : []
      if (fs.length) return { is: "value", p: this.both(...fs.map(f => this.value({ is: "func", func: this.fn(f) }))) }
      return
    }
    const name = this.p.pragma(this.f, "jsx") ?? o.jsxFactory ?? `${o.reactNamespace ?? "React"}.createElement`
    const [first, ...rest] = name.split(".")
    const s = this.p.meant((this.c as unknown as { resolveName(n: string, at: ts.Node, m: number, x: boolean): ts.Symbol | undefined }).resolveName(first!, e, F.Value, false))
    if (!s || this.isLibrary(s) || !s.valueDeclaration) return
    const g = !rest.length && this.fnOf(s)
    if (g) return { is: "known", f: this.fn(g) }
    let v = this.of(s, e)
    for (const r of rest) v = this.read(e, v, { name: r })
    return { is: "value", p: v }
  }

  // ---- statements
  stmt(s: ts.Node): void {
    this.here = s
    switch (s.kind) {
      case K.InterfaceDeclaration: case K.TypeAliasDeclaration: case K.EmptyStatement: case K.BreakStatement: case K.ContinueStatement: case K.DebuggerStatement: case K.NamespaceExportDeclaration: return
      case K.Block: case K.ModuleBlock: (s as ts.Block).statements.forEach(x => this.stmt(x)); return
      case K.ExpressionStatement: this.expr((s as ts.ExpressionStatement).expression); return
      case K.VariableStatement: return this.declare((s as ts.VariableStatement).declarationList)
      case K.VariableDeclarationList: return this.declare(s as ts.VariableDeclarationList)
      case K.FunctionDeclaration: if ((s as ts.FunctionDeclaration).body) this.define(s as ts.FunctionDeclaration); return
      case K.ClassDeclaration: if (!this.ambient(s)) this.class_(s as ts.ClassDeclaration); return
      case K.IfStatement: { const i = s as ts.IfStatement; this.expr(i.expression); this.stmt(i.thenStatement); if (i.elseStatement) this.stmt(i.elseStatement); return }
      case K.WhileStatement: case K.DoStatement: { const w = s as ts.WhileStatement; this.expr(w.expression); return this.stmt(w.statement) }
      case K.ForStatement: {
        const f = s as ts.ForStatement
        if (f.initializer) { if (ts.isVariableDeclarationList(f.initializer)) this.declare(f.initializer); else this.expr(f.initializer) }
        this.exprs(f.condition, f.incrementor)
        return this.stmt(f.statement)
      }
      case K.ForOfStatement: case K.ForInStatement: {
        const f = s as ts.ForOfStatement | ts.ForInStatement
        const x = this.expr(f.expression)
        let v: Name
        if (ts.isForOfStatement(f)) v = this.iterate(f, x, !!f.awaitModifier)
        else { this.accessor(f, "keys", x, { numeric: false }, [], none); v = this.other() }
        if (ts.isVariableDeclarationList(f.initializer)) { for (const d of f.initializer.declarations) { this.bind(d, d.name, v); this.dispose(f.initializer, v) } } else this.assign(f.initializer, v)
        return this.stmt(f.statement)
      }
      case K.ReturnStatement: { const e = (s as ts.ReturnStatement).expression; if (e) this.result(e, this.expr(e)); return }
      case K.ThrowStatement: this.copy(this.far("thrown", "throw"), this.expr((s as ts.ThrowStatement).expression)); return
      case K.TryStatement: {
        const t = s as ts.TryStatement
        this.stmt(t.tryBlock)
        if (t.catchClause) {
          const v = t.catchClause.variableDeclaration
          if (v) { const x = this.both(this.far("thrown", "throw"), { unit: "", word: "", text: "‹shared› thrown.it" }); /* the second: what a promise fails with, see `fails` of the rows */ this.is(x, outside); this.bind(v, v.name, x) }
          this.stmt(t.catchClause.block)
        }
        if (t.finallyBlock) this.stmt(t.finallyBlock)
        return
      }
      case K.SwitchStatement: {
        const w = s as ts.SwitchStatement
        this.expr(w.expression)
        for (const c of w.caseBlock.clauses) { if (ts.isCaseClause(c)) this.expr(c.expression); c.statements.forEach(x => this.stmt(x)) }
        return
      }
      case K.LabeledStatement: return this.stmt((s as ts.LabeledStatement).statement)
      case K.WithStatement: { // each name in it can be a part of the object
        const w = s as ts.WithStatement
        const x = this.expr(w.expression)
        const d = this.read(w, x, { numeric: false })
        this.call(w, { is: "value", p: d }, [x])
        return this.stmt(w.statement)
      }
      case K.EnumDeclaration: {
        const o = this.place(s)
        for (const m of (s as ts.EnumDeclaration).members) { const k = this.p.keyOfName(m.name); if (m.initializer) this.expr(m.initializer); this.set(o, k, this.of(this.c.getSymbolAtLocation(m.name), m)); if ("name" in k) for (const x of ["[*]", "[?]"]) this.is(this.sub(o, x), { is: "text", text: k.name }) } // `E[0]` is the name
        return
      }
      case K.ModuleDeclaration: {
        const m = s as ts.ModuleDeclaration
        if (this.ambient(m) || !m.body) return
        this.stmt(m.body)
        // A namespace can be one with a class, a function or an enum.
        const y = this.c.getSymbolAtLocation(m.name), q = y?.valueDeclaration
        const o = q && ts.isClassLike(q) ? this.obj(q, true) : isFn(q) ? this.objectOf(q) : this.place(q ?? m)
        for (const e of y?.exports?.values() ?? []) { const x = this.p.meant(e); if (x && x.flags & F.Value) this.set(o, { name: e.name }, this.of(x, m)) }
        return
      }
      case K.ImportDeclaration: case K.ExportDeclaration: {
        const i = s as ts.ImportDeclaration
        if (i.importClause?.phaseModifier === K.TypeKeyword || !i.moduleSpecifier) return
        const m = this.p.moduleOf(i.moduleSpecifier, this.f)
        if (m) this.runs(s, m)
        return
      }
      case K.ImportEqualsDeclaration: { const r = (s as ts.ImportEqualsDeclaration).moduleReference; const m = ts.isExternalModuleReference(r) ? this.p.moduleOf(r.expression, this.f) : undefined; if (m) this.runs(s, m); return }
      case K.ExportAssignment: { const e = (s as ts.ExportAssignment).expression; const v = this.expr(e); this.copy(this.place(s), v); if ((s as ts.ExportAssignment).isExportEquals) this.copy(this.local(" module.exports"), v); return }
      default: this.call(s, { is: "value", p: this.any(`statement ${K[s.kind]}`) }, [])
    }
  }
  declare(l: ts.VariableDeclarationList) {
    for (const d of l.declarations) {
      if (!d.initializer) continue
      const i = bare(d.initializer)
      const quiet = ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const && ts.isIdentifier(d.name)
      if (quiet && isFn(i)) { if (!this.done.has(i)) { this.done.add(i); this.define(i) } continue } // `of` gives it where it is used
      const v = this.expr(d.initializer)
      this.bind(d, d.name, v)
      this.dispose(l, v)
    }
  }
  /** `using`: a call at the end of the block. */
  dispose(l: ts.VariableDeclarationList, v: Name) {
    const k = l.flags & ts.NodeFlags.BlockScoped
    if (k !== ts.NodeFlags.Using && k !== ts.NodeFlags.AwaitUsing) return
    this.own(l, v, "@@dispose")
    if (k === ts.NodeFlags.AwaitUsing) this.wait(l, this.own(l, v, "@@asyncDispose"))
  }
}

const isExports = (e: ts.Node) => ts.isIdentifier(e) && e.text === "exports" || ts.isPropertyAccessExpression(e) && e.name.text === "exports" && ts.isIdentifier(e.expression) && e.expression.text === "module"
const globalThis_: Name = { unit: "library", word: "globalThis", text: "library js.globalThis" }
/** A file without `import` and `export` can be one of CommonJS, whatever the settings say. */
const isCommon = (f: ts.SourceFile) => !f.statements.some(s => ts.isImportDeclaration(s) || ts.isExportDeclaration(s) || ts.isExportAssignment(s) && !s.isExportEquals || ts.canHaveModifiers(s) && ts.getModifiers(s)?.some(m => m.kind === K.ExportKeyword))

/** `this` among the parameters only has a type. */
const real = (n: { parameters: ts.NodeArray<ts.ParameterDeclaration> }) => n.parameters.filter(p => !(ts.isIdentifier(p.name) && p.name.text === "this"))

function usesArguments(n: ts.Node): boolean {
  if (!("body" in n) || !n.body || ts.isArrowFunction(n)) return false
  let has = false
  const go = (x: ts.Node) => { if (has) return; if (ts.isIdentifier(x) && x.text === "arguments") has = true; else if (!isFn(x) || ts.isArrowFunction(x)) ts.forEachChild(x, go) }
  go(n.body as ts.Node)
  return has
}
