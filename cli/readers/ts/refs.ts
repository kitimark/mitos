// What a file declares, which of its names mean which declaration, and what it could not say. None of it is a step of a run.
import { isBuiltin } from "node:module"
import ts from "typescript"
import { bare, ways } from "./facts.ts"
import { isPage } from "./files.ts"
import { type Named, type Names, isTest, memberName } from "./names.ts"
import type { Decl, Gap, Name, Ref, Unit } from "./pen.ts"
import { type Project, isFn } from "./project.ts"

const F = ts.SymbolFlags

export function declare(p: Project, u: string, f: ts.SourceFile, unit: Unit): void {
  const names = p.namesOf(f)!, test = isTest(u, p.said.of(u).specs)
  const at = (n: ts.Node) => f.getLineAndCharacterOfPosition(n.getStart(f)).line + 1
  // What a file has is no part of it for who asks, so the file itself has no lines.
  p.rests.add(`outside ${u}`)
  const exported = handed(p, f), given = !test && p.said.isOutside(u) ? exported : new Set<ts.Node>()
  // A module that is no library can be imported all the same, by a test or a script that is not here. Nobody outside can name the rest of it. What a page, a script without an export or a
  // text that is run gets to is not in the exports, so then nothing is said.
  if (ts.isExternalModule(f) && !isPage(u) && !/\beval\b|\bFunction\s*\(/.test(f.text)) unit.sets.push({ is: importable, names: [...new Map([...names.all.filter(d => exported.has(d.node)).map(d => d.name), ...[...exported].filter(n => isFn(n) || ts.isClassLike(n)).flatMap(n => [p.fn(n), { ...p.fn(n), text: `${p.fn(n).text} call` }])].map(n => [n.text, n])).values()] })
  for (const d of names.all) unit.decls.push({ name: d.name, shown: d.shown, file: u, first: d.node === f ? 0 : at(d.lines), last: d.node === f ? 0 : f.getLineAndCharacterOfPosition(d.lines.end).line + 1, kind: d.kind, test, registered: false, note: "", outside: given.has(d.node) } satisfies Decl)
  const refs = new Refs(p, u, f, unit, names)
  refs.go(f, names.all[0]!, false)
  refs.markup(p.files.code(u)?.rest ?? p.files.read(u))
}

/** What code outside gets with the exports of a file: each of them, the public members of a class, and what an object, a list or a result has in it. */
function handed(p: Project, f: ts.SourceFile): Set<ts.Node> {
  const c = p.checker, out = new Set<ts.Node>(), module = c.getSymbolAtLocation(f) ?? (f as { symbol?: ts.Symbol }).symbol // the checker gives none for `module.exports`
  const named = (s: ts.Symbol | undefined) => { for (const d of p.meant(s)?.declarations ?? []) if (d.getSourceFile() === f) give(d) }
  const give = (n: ts.Node | undefined): void => {
    if (!n || out.has(n)) return
    out.add(n)
    if (ts.isClassLike(n)) { for (const m of n.members) if (!(ts.getCombinedModifierFlags(m) & ts.ModifierFlags.Private) && !(m.name && ts.isPrivateIdentifier(m.name))) give(m) }
    else if (ts.isParameter(n)) return
    else if (ts.isModuleDeclaration(n)) for (const s of c.getSymbolAtLocation(n.name)?.exports?.values() ?? []) named(s)
    else if (isFn(n)) { if (n.body) ts.isBlock(n.body) ? results(n.body) : value(n.body) }
    else if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) give(n.parent) // the left side of `exports.get = …`
    else if (ts.isBinaryExpression(n)) value(n.right)
    else if (ts.isExportAssignment(n)) value(n.expression)
    else if (ts.isShorthandPropertyAssignment(n)) named(c.getShorthandAssignmentValueSymbol(n))
    else if (ts.isVariableDeclaration(n) || ts.isPropertyAssignment(n) || ts.isPropertyDeclaration(n)) value(n.initializer)
  }
  const results = (n: ts.Node): void => { if (ts.isReturnStatement(n)) value(n.expression); else if (!isFn(n) && !ts.isClassLike(n)) ts.forEachChild(n, results) }
  const value = (e: ts.Node | undefined): void => {
    if (!e || ts.isTypeNode(e)) return
    if (isFn(e) || ts.isClassLike(e) || ts.isObjectLiteralElementLike(e) && !ts.isSpreadAssignment(e)) give(e)
    else if (ts.isIdentifier(e)) named(c.getSymbolAtLocation(e))
    else if (ts.isPropertyAccessExpression(e)) { named(c.getSymbolAtLocation(e.name)); value(e.expression) }
    else if (ts.isCallExpression(e) && (ts.isIdentifier(e.expression) || ts.isPropertyAccessExpression(e.expression))) e.arguments.forEach(value)
    else ts.forEachChild(e, value)
  }
  for (const s of module ? [...c.getExportsOfModule(module), module.exports?.get("export=" as ts.__String)] : []) named(s)
  return out
}
/** How one function is inside of another one. `Cli/Found/Basic.lean` has the same words. */
const encloses = { named: "encloses", nameless: "encloses, without a name" }
/** The name of a set of a unit, which the bridge knows. */
const importable = "what others can import"

const asset = /\.(css|scss|sass|less|svg|png|jpe?g|gif|webp|avif|ico|woff2?|ttf|json|html|md|txt|wasm|graphql|gql|sql|ya?ml|toml|csv)(\?.*)?$/i

/** What is missing in this file. A file of the project can use anything, and a package only what it gets. */
export function gaps(p: Project, u: string, f: ts.SourceFile): Gap[] {
  const out: Gap[] = [], src: Name = { unit: "", word: "", text: "" }
  const put = (why: string, at: number, dst: Name[] = []) => { out.push({ src, dst, why, at: `${u}:${f.getLineAndCharacterOfPosition(at).line + 1}` }) }
  const conf = p.files.confOf(u)
  if (conf.error) put(`its settings are not understood: ${conf.error}`, 0)
  const [bad] = (f as unknown as { parseDiagnostics: readonly ts.DiagnosticWithLocation[] }).parseDiagnostics
  if (bad) put(`does not compile: ${ts.flattenDiagnosticMessageText(bad.messageText, " ")}`, bad.start)
  const go = (n: ts.Node): void => {
    const call = ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || ts.isIdentifier(n.expression) && n.expression.text === "require")
    const s = call ? n.arguments[0] : ts.isImportDeclaration(n) || ts.isExportDeclaration(n) ? n.moduleSpecifier : ts.isExternalModuleReference(n) ? n.expression : undefined
    if (s && ts.isStringLiteralLike(s)) {
      if (!asset.test(s.text) && !isBuiltin(s.text) && !p.files.resolve(s.text, u) && !p.checker.getSymbolAtLocation(s)) put(`imports ${s.text}, which is not found${/^[./]/.test(s.text) || p.files.installed() ? "" : ". There is no node_modules, so install the packages first"}`, n.getStart(f), /^[./#~]/.test(s.text) || p.files.isOwnPackage(s.text) ? [] : [{ unit: "library", word: "", text: `library ${s.text}` }])
    } else if (call && s) put("loads a module by a name that is not known", n.getStart(f))
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "eval") put("runs a text with eval", n.getStart(f))
    ts.forEachChild(n, go)
  }
  go(f)
  return out
}

/** Is this literal the left side of an assignment, so that it takes members and makes none? */
function isTarget(n: ts.Node): boolean {
  const q = n.parent
  if (ts.isParenthesizedExpression(q) || ts.isArrayLiteralExpression(q) || ts.isSpreadElement(q) || ts.isSpreadAssignment(q)) return isTarget(q)
  if (ts.isPropertyAssignment(q)) return isTarget(q.parent)
  if (ts.isForOfStatement(q)) return q.initializer === n
  return ts.isBinaryExpression(q) && q.operatorToken.kind === ts.SyntaxKind.EqualsToken && (q.left === n || ts.isPropertyAssignment(q.parent) && q.parent.initializer === q && isTarget(q.parent.parent) && q.left === n)
}

class Refs {
  private seen = new Set<string>()
  private p: Project; private u: string; private f: ts.SourceFile; private unit: Unit; private names: Names
  constructor(p: Project, u: string, f: ts.SourceFile, unit: Unit, names: Names) { this.p = p; this.u = u; this.f = f; this.unit = unit; this.names = names }

  private put(src: Named, dst: Name, how: string, n: ts.Node) {
    const at = `${this.u}:${this.f.getLineAndCharacterOfPosition(n.getStart(this.f)).line + 1}`, k = `${src.name.text}\0${dst.unit}\0${dst.text || dst.word}\0${how}\0${at}`
    if (this.seen.has(k)) return
    this.seen.add(k)
    this.unit.refs.push({ src: src.name, dst, how, at } satisfies Ref)
  }
  /** Each declaration that a symbol has in the project. It is false if nothing is known of it. */
  private to(src: Named, s: ts.Symbol | undefined, n: ts.Node): boolean {
    const m = s && this.p.meant(s)
    for (const d of m?.declarations ?? []) { const x = this.named(d); if (x && x.node !== n.parent) this.put(src, x.name, "uses", n) }
    return !!m?.declarations?.length || !!m && !(m.flags & F.Transient && m.escapedName === "unknown") && !(m.flags & F.Alias)
  }
  private named(d: ts.Node): Named | undefined { return this.p.namesOf(d.getSourceFile())?.at(d) }
  /** A place with this text, and the checker does not say what it means. It matters if something of the project has this name. */
  private written(src: Named, w: string, n: ts.Node) { if (/^[\p{ID_Start}$_#][\p{ID_Continue}$-]*$/u.test(w) && (this.p.any("names", w) || this.p.any("makes", w))) this.put(src, { unit: "", word: w, text: "" }, "uses", n) }
  /** `x.f()`, and nobody knows what `x` is: an export or a member with this name can be something that has another name of its own, as with `{ f: target }`. */
  private member(src: Named, w: string, n: ts.Node) { for (const x of this.p.said.also(w, this.p.rests)) this.written(src, x, n) }

  /** Here the code gets to parts of an object and does not name them, so each one can be meant. With `reads` it takes only what is there, and that runs an accessor. */
  private unnamed(src: Named, n: ts.Node, reads = false) { if (!reads || this.p.any("way", ways.accessor)) this.put(src, { unit: "", word: "", text: "" }, "uses", n) }
  /** `x[k]`, also in a pattern. A number in a list names nothing, and what a library declares has no part of the project. */
  private computed(src: Named, of: ts.Type, k: ts.Expression) {
    const c = this.p.checker, T = ts.TypeFlags, key = c.getTypeAtLocation(k), all = (t: ts.Type, f: (t: ts.Type) => boolean): boolean => t.isUnion() ? t.types.every(x => all(x, f)) : f(t)
    of = c.getNonNullableType(of)
    if (of.flags & T.TypeParameter) of = c.getBaseConstraintOfType(of) ?? of
    const listed = (t: ts.Type) => !(t.flags & (T.Any | T.Unknown | T.Never)) && (!!(t.flags & T.StringLike) || c.isArrayLikeType(t) || !!t.symbol?.declarations?.length && !!(t.symbol.flags & (F.Class | F.Interface)) && t.symbol.declarations.every(d => this.p.outside(d)))
    if (all(of, listed) || ts.isElementAccessExpression(k.parent) && this.p.ofPackage(k.parent.expression)) return
    // The type of the key says which ones, as long as no cast stands here.
    let e = k
    while (ts.isParenthesizedExpression(e)) e = e.expression
    if (bare(e) === e && all(key, t => t.isStringLiteral() || t.isNumberLiteral() || !!(t.flags & T.UniqueESSymbol))) {
      const ks = key.isUnion() ? key.types : [key], known = ks.map(t => t.isStringLiteral() ? this.part(of, t.value) : [])
      if (known.every((ss, i) => ss.length || !ks[i]!.isStringLiteral())) { for (const s of known.flat()) this.to(src, s, k); return }
    }
    const plain = (t: ts.Type) => !!(t.flags & (T.StringLike | T.NumberLike | T.BooleanLike | T.BigIntLike | T.Null | T.Undefined | T.ESSymbolLike))
    this.unnamed(src, k, bare(e) === e && !(of.flags & (T.Any | T.Unknown)) && all((ts.isElementAccessExpression(k.parent) ? c.getTypeAtLocation(k.parent) : c.getAnyType()), plain))
  }
  /** `Object.values(x)` and the like get to all that `x` has. */
  private reflects(src: Named, n: ts.CallExpression) {
    const d = this.p.checker.getResolvedSignature(n)?.declaration, q = d?.parent
    if (!d || !q || !this.p.outside(d)) return
    const of = ts.isInterfaceDeclaration(q) ? q.name.text : ts.isModuleBlock(q) ? q.parent.name.getText() : "", w = (d as ts.NamedDeclaration).name?.getText() ?? ""
    const gets = of === "ObjectConstructor" ? /^(values|entries|getOwnPropertyDescriptors?)$/ : of === "Reflect" ? /^(get|getOwnPropertyDescriptor)$/ : undefined
    const at = n.arguments[1] && bare(n.arguments[1])
    if (gets?.test(w) && n.arguments.length) { if (!at || !ts.isStringLiteralLike(at)) this.unnamed(src, n) } // a text is a place by itself
    else if (of === "ObjectConstructor" && w === "assign" || of === "JSON" && w === "stringify") this.unnamed(src, n, true)
  }
  private part(t: ts.Type, w: string) { return t.isUnion() ? t.types.map(x => this.p.checker.getPropertyOfType(x, w)).filter(x => !!x) : [this.p.checker.getPropertyOfType(t, w)].filter(x => !!x) }

  /** Each word of what is not read can mean something. */
  markup(rest: string) { for (const w of new Set(rest.match(/[\p{ID_Start}$_][\p{ID_Continue}$-]*/gu) ?? [])) for (const x of new Set([w, w.replace(/-(\w)/g, (_, c: string) => c.toUpperCase()), w.replace(/(?:^|-)(\w)/g, (_, c: string) => c.toUpperCase())])) this.written(this.names.all[0]!, x, this.f) }

  /** `get("one", "name")` names the member, if the parameter is a `keyof Api`, also by a type parameter. */
  private keyed(n: ts.StringLiteralLike): ts.Symbol[] {
    const c = this.p.checker, call = n.parent
    if (!ts.isCallExpression(call) && !ts.isNewExpression(call)) return []
    const d = c.getResolvedSignature(call)?.declaration, ps = d && !ts.isJSDocSignature(d) ? d.parameters.filter(p => p.name.getText() !== "this") : []
    const named = (t: ts.TypeNode | undefined) => t && ts.isTypeReferenceNode(t) ? c.getSymbolAtLocation(t.typeName)?.declarations?.find(ts.isTypeParameterDeclaration) : undefined
    const t = ps[call.arguments!.indexOf(n)]?.type, k = named(t)?.constraint ?? t
    if (!k || !ts.isTypeOperatorNode(k) || k.operator !== ts.SyntaxKind.KeyOfKeyword) return []
    const of = named(k.type), i = of ? ps.findIndex(p => named(p.type) === of) : -1
    if (of && i < 0) return []
    return this.part(c.getNonNullableType(of ? c.getTypeAtLocation(call.arguments![i] ?? call) : c.getTypeFromTypeNode(k.type)), n.text)
  }

  /** `flat`: what is in a function in here belongs to `src` too. */
  go(n: ts.Node, src: Named, type: boolean, flat = false): void {
    const c = this.p.checker
    const own = this.names.at(n)
    // A use belongs to the nearest function. The one around it says that it has it inside.
    if (own && own !== src && !(flat && own.kind === "inner")) {
      if (own.kind === "inner" || src.kind === "inner") this.put(src, own.name, this.names.nameless.has(own) ? encloses.nameless : encloses.named, n)
      src = own
    }
    if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) type = true
    if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) { this.name(n, src, type); return }
    if (ts.isElementAccessExpression(n)) {
      const k = bare(n.argumentExpression)
      if (ts.isStringLiteralLike(k)) { const ss = this.part(c.getTypeAtLocation(n.expression), k.text); if (!ss.length && !this.p.ofPackage(n.expression)) this.member(src, k.text, k); for (const s of ss) this.to(src, s, k) }
      else this.computed(src, c.getTypeAtLocation(n.expression), n.argumentExpression)
    } else if (ts.isStringLiteralLike(n) && !ts.isLiteralTypeNode(n.parent) && !ts.isElementAccessExpression(n.parent) && !((n.parent as ts.NamedDeclaration).name === n)) { const ss = this.keyed(n); if (!ss.length) this.written(src, n.text, n); for (const s of ss) this.to(src, s, n) }
    else if (ts.isObjectLiteralExpression(n)) this.gives(n, src)
    else if (ts.isSpreadAssignment(n)) this.unnamed(src, n, true)
    else if (ts.isComputedPropertyName(n) && !ts.isStringLiteralLike(bare(n.expression))) {
      const q = n.parent
      if (ts.isBindingElement(q)) this.computed(src, c.getTypeAtLocation(q.parent), n.expression)
      else if (ts.isPropertyAssignment(q) && isTarget(q.parent)) this.computed(src, c.getTypeAtLocation(q.parent), n.expression)
    }
    else if (ts.isImportDeclaration(n) || ts.isExportDeclaration(n) || ts.isExternalModuleReference(n) || ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || ts.isIdentifier(n.expression) && n.expression.text === "require")) {
      const s = ts.isCallExpression(n) ? n.arguments[0] : ts.isExternalModuleReference(n) ? n.expression : n.moduleSpecifier, m = s && this.p.moduleOf(s, this.f)
      if (m) this.put(src, this.p.fn(m), "uses", n)
    }
    else if (ts.isClassLike(n) || ts.isInterfaceDeclaration(n)) this.above(n)
    // `new this()` in a static method is one of its class.
    if (ts.isNewExpression(n) && bare(n.expression).kind === ts.SyntaxKind.ThisKeyword) this.to(src, c.getTypeAtLocation(n.expression).symbol, n.expression)
    if (ts.isCallExpression(n)) this.reflects(src, n)
    // `const { a, b } = f()`: each of the names needs what `f` is.
    const parts = ts.isVariableDeclaration(n) && !ts.isIdentifier(n.name) ? this.names.within(n.name) : []
    ts.forEachChild(n, x => { if (parts.length && x === (n as ts.VariableDeclaration).initializer) { for (const d of parts) this.go(x, d, type, true); this.go(x, parts[0]!, type) } else this.go(x, src, type, flat) })
  }

  private name(n: ts.Identifier | ts.PrivateIdentifier, src: Named, type: boolean): void {
    const q = n.parent, c = this.p.checker
    // The name of what is declared here is no use of it.
    if (ts.isBindingElement(q) && ts.isObjectBindingPattern(q.parent)) {
      if (q.dotDotDotToken || (q.propertyName ?? q.name) !== n) return
      const ss = this.part(c.getTypeAtLocation(q.parent), n.text)
      if (!ss.length && !(ts.isVariableDeclaration(q.parent.parent) && q.parent.parent.initializer && this.p.ofPackage(q.parent.parent.initializer))) this.member(src, n.text, n)
      for (const s of ss) this.to(src, s, n)
      return
    }
    // `({ target: f } = x)` and `for ({ target: f } of xs)` take a member.
    if ((ts.isPropertyAssignment(q) || ts.isShorthandPropertyAssignment(q)) && q.name === n && isTarget(q.parent)) {
      const s = ts.isIdentifier(n) ? c.getPropertySymbolOfDestructuringAssignment(n) : undefined
      if (!s || !this.to(src, s, n)) this.member(src, n.text, n)
      if (ts.isPropertyAssignment(q)) return
    }
    if (ts.isShorthandPropertyAssignment(q) && q.name === n) { this.to(src, c.getShorthandAssignmentValueSymbol(q), n); return }
    if ((q as ts.NamedDeclaration).name === n && !ts.isPropertyAccessExpression(q) && !ts.isImportSpecifier(q) && !ts.isExportSpecifier(q) && !ts.isImportClause(q) && !ts.isJsxAttribute(q) && !ts.isMetaProperty(q)) return
    if (ts.isLabeledStatement(q) || ts.isBreakOrContinueStatement(q)) return
    const runs = !(ts.isImportSpecifier(q) || ts.isImportClause(q) || ts.isExportSpecifier(q) || type)
    const s = ts.isExportSpecifier(q) ? c.getExportSpecifierLocalTargetSymbol(q) : c.getSymbolAtLocation(n)
    if (this.to(src, s, n)) { if (runs) this.library(src, s, n); return }
    if (n.text === "undefined" || n.text === "arguments" || (ts.isPropertyAccessExpression(q) && q.name === n ? this.p.ofPackage(q.expression) : this.p.ofPackage(n))) return
    if (ts.isPropertyAccessExpression(q) && q.name === n) this.member(src, n.text, n); else this.written(src, n.text, n)
  }
  /** Something of a package, by the name that a call of it has. What a value of a library has, such as `map` of a list, is left out. */
  private library(src: Named, s: ts.Symbol | undefined, n: ts.Node) {
    const m = this.p.meant(s), d = m?.declarations?.[0]
    if (!m || !d || !m.declarations!.every(x => this.p.outside(x)) || ts.isParameter(d) || ts.isTypeElement(d) || ts.isClassElement(d) || !(m.flags & F.Value)) return
    this.put(src, this.p.outer(m, m.name), "uses", n)
  }

  /** `{ get: f }` where an `Api` is asked for gives it a `get`. Who changes `Api.get` has to look at it, and who calls it can come here. */
  private gives(n: ts.ObjectLiteralExpression, src: Named) {
    const t = n.properties.length ? this.p.checker.getContextualType(n) : undefined
    if (!t || t.flags & ts.TypeFlags.Any) return
    for (const m of n.properties) {
      const w = memberName(m.name), own = this.names.at(m)
      for (const s of w === undefined ? [] : this.part(t, w)) for (const d of s.declarations ?? []) {
        const x = d === m ? undefined : this.named(d)
        if (!x) continue
        this.put(own ?? src, x.name, "uses", m)
        if (own) this.put(x, own.name, "can-be", m)
      }
    }
  }
  /** A member of a class or an interface stands for the one of the same name in each type that it comes from. */
  private above(n: ts.ClassLikeDeclaration | ts.InterfaceDeclaration) {
    const c = this.p.checker, seen = new Set<ts.Node>([n])
    const up = (k: ts.ClassLikeDeclaration | ts.InterfaceDeclaration) => {
      for (const h of k.heritageClauses ?? []) for (const e of h.types) {
        const t = c.getTypeAtLocation(e)
        for (const m of n.members) {
          const w = memberName(m.name), own = this.names.at(m)
          if (own && w !== undefined) for (const s of this.part(t, w)) for (const d of s.declarations ?? []) { const x = this.named(d); if (x && x !== own) this.put(x, own.name, "can-be", m) }
        }
        for (const d of t.symbol?.declarations ?? []) if ((ts.isClassLike(d) || ts.isInterfaceDeclaration(d)) && !seen.has(d)) { seen.add(d); up(d) }
      }
    }
    up(n)
  }
}
