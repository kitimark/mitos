// What a file declares, which of its names mean which declaration, and what it could not say. None of it is a step of a run.
import { isBuiltin } from "node:module"
import ts from "typescript"
import { bare } from "./facts.ts"
import { type Named, type Names, isTest, memberName } from "./names.ts"
import { isPage } from "./files.ts"
import type { Decl, Gap, Name, Ref, Unit } from "./pen.ts"
import type { Project } from "./project.ts"

const F = ts.SymbolFlags

export function declare(p: Project, u: string, f: ts.SourceFile, unit: Unit): void {
  const names = p.namesOf(f)!, test = isTest(u, p.said.of(u).specs)
  const at = (n: ts.Node) => f.getLineAndCharacterOfPosition(n.getStart(f)).line + 1
  for (const d of names.all) unit.decls.push({ name: d.name, shown: d.shown, file: u, first: at(d.lines), last: f.getLineAndCharacterOfPosition(d.lines.end).line + 1, kind: d.kind, test, registered: false, note: "" } satisfies Decl)
  const refs = new Refs(p, u, f, unit, names)
  refs.go(f, names.all[0]!, false)
  refs.markup(p.said.of(u).rest)
}

const asset = /\.(css|scss|sass|less|svg|png|jpe?g|gif|webp|avif|ico|woff2?|ttf|json|html|md|txt|wasm|graphql|gql|sql|ya?ml|toml|csv)(\?.*)?$/i

/** What is missing in this file, and can use anything. */
export function gaps(p: Project, u: string, f: ts.SourceFile): Gap[] {
  const out: Gap[] = [], src: Name = { unit: "", word: "", text: "" }
  const put = (why: string, at: number) => { out.push({ src, dst: [], why, at: `${u}:${f.getLineAndCharacterOfPosition(at).line + 1}` }) }
  const conf = p.files.confOf(u)
  if (conf.error) put(`its settings are not understood: ${conf.error}`, 0)
  if (!p.files.code(u)) put("a tool wrote this file, and it is not read", 0)
  if (isPage(u)) put("its markup is not read", 0)
  const [bad] = (f as unknown as { parseDiagnostics: readonly ts.DiagnosticWithLocation[] }).parseDiagnostics
  if (bad) put(`an error: ${ts.flattenDiagnosticMessageText(bad.messageText, " ")}`, bad.start)
  const go = (n: ts.Node): void => {
    const call = ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || ts.isIdentifier(n.expression) && n.expression.text === "require")
    const s = call ? n.arguments[0] : ts.isImportDeclaration(n) || ts.isExportDeclaration(n) ? n.moduleSpecifier : ts.isExternalModuleReference(n) ? n.expression : undefined
    if (s && ts.isStringLiteralLike(s)) {
      if (!asset.test(s.text) && !isBuiltin(s.text) && !p.files.resolve(s.text, u) && !p.checker.getSymbolAtLocation(s)) put(`imports ${s.text}, which is not found${/^[./]/.test(s.text) || p.files.installed() ? "" : ". There is no node_modules, so install the packages first"}`, n.getStart(f))
    } else if (call && s) put("loads a module by a name that is not known", n.getStart(f))
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "eval") put("runs a text with eval", n.getStart(f))
    ts.forEachChild(n, go)
  }
  go(f)
  return out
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
  private to(src: Named, s: ts.Symbol | undefined, how: string, n: ts.Node): boolean {
    const m = s && this.p.meant(s)
    for (const d of m?.declarations ?? []) { const x = this.named(d); if (x && x.node !== n.parent) this.put(src, x.name, how, n) }
    return !!m?.declarations?.length || !!m && !(m.flags & F.Transient && m.escapedName === "unknown") && !(m.flags & F.Alias)
  }
  private named(d: ts.Node): Named | undefined { return this.p.namesOf(d.getSourceFile())?.at(d) }
  private written(src: Named, w: string, n: ts.Node, how = "written") { if (/^[\p{ID_Start}$_#][\p{ID_Continue}$-]*$/u.test(w)) this.put(src, { unit: "", word: w, text: "" }, how, n) }
  private part(t: ts.Type, w: string) { return t.isUnion() ? t.types.map(x => this.p.checker.getPropertyOfType(x, w)).filter(x => !!x) : [this.p.checker.getPropertyOfType(t, w)].filter(x => !!x) }

  /** Each word of the markup can mean something. */
  markup(rest: string) { for (const w of new Set(rest.match(/[\p{ID_Start}$_][\p{ID_Continue}$-]*/gu) ?? [])) for (const x of new Set([w, w.replace(/-(\w)/g, (_, c: string) => c.toUpperCase()), w.replace(/(?:^|-)(\w)/g, (_, c: string) => c.toUpperCase())])) this.written(this.names.all[0]!, x, this.f, "markup") }

  go(n: ts.Node, src: Named, type: boolean): void {
    const c = this.p.checker
    const own = this.names.at(n)
    if (own && own.kind !== "inner") src = own
    if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) type = true
    if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) { this.name(n, src, type); return }
    if (ts.isElementAccessExpression(n)) {
      const k = bare(n.argumentExpression)
      if (ts.isStringLiteralLike(k)) { const ss = this.part(c.getTypeAtLocation(n.expression), k.text); if (!ss.length) this.written(src, k.text, k); for (const s of ss) this.to(src, s, "uses", k) }
    } else if (ts.isStringLiteralLike(n) && !ts.isLiteralTypeNode(n.parent) && !ts.isElementAccessExpression(n.parent) && !((n.parent as ts.NamedDeclaration).name === n)) this.written(src, n.text, n, "text")
    else if (ts.isObjectLiteralExpression(n)) this.gives(n, src)
    else if (ts.isImportDeclaration(n) || ts.isExportDeclaration(n) || ts.isExternalModuleReference(n) || ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || ts.isIdentifier(n.expression) && n.expression.text === "require")) {
      const s = ts.isCallExpression(n) ? n.arguments[0] : ts.isExternalModuleReference(n) ? n.expression : n.moduleSpecifier, m = s && this.p.moduleOf(s, this.f)
      if (m) this.put(src, this.p.fn(m), "imports", n)
    }
    else if (ts.isClassLike(n) || ts.isInterfaceDeclaration(n)) this.above(n)
    // `const { a, b } = f()`: each of the names needs what `f` is.
    const parts = ts.isVariableDeclaration(n) && !ts.isIdentifier(n.name) ? this.names.within(n.name) : []
    ts.forEachChild(n, x => { if (parts.length && x === (n as ts.VariableDeclaration).initializer) for (const d of parts) this.go(x, d, type); else this.go(x, src, type) })
  }

  private name(n: ts.Identifier | ts.PrivateIdentifier, src: Named, type: boolean): void {
    const q = n.parent, c = this.p.checker
    // The name of what is declared here is no use of it.
    if (ts.isBindingElement(q) && ts.isObjectBindingPattern(q.parent)) {
      if (q.dotDotDotToken || (q.propertyName ?? q.name) !== n) return
      const ss = this.part(c.getTypeAtLocation(q.parent), n.text)
      if (!ss.length) this.written(src, n.text, n)
      for (const s of ss) this.to(src, s, "uses", n)
      return
    }
    if (ts.isShorthandPropertyAssignment(q) && q.name === n) { this.to(src, c.getShorthandAssignmentValueSymbol(q), "uses", n); return }
    if ((q as ts.NamedDeclaration).name === n && !ts.isPropertyAccessExpression(q) && !ts.isImportSpecifier(q) && !ts.isExportSpecifier(q) && !ts.isImportClause(q) && !ts.isJsxAttribute(q) && !ts.isMetaProperty(q)) return
    if (ts.isLabeledStatement(q) || ts.isBreakOrContinueStatement(q)) return
    const how = ts.isImportSpecifier(q) || ts.isImportClause(q) || ts.isExportSpecifier(q) ? "imports" : type || ts.isExpressionWithTypeArguments(q) && ts.isHeritageClause(q.parent) && !ts.isClassLike(q.parent.parent) ? "type" : "uses"
    const s = ts.isExportSpecifier(q) ? c.getExportSpecifierLocalTargetSymbol(q) : c.getSymbolAtLocation(n)
    if (this.to(src, s, how, n)) { if (!type && how === "uses") this.library(src, s, n); return }
    if (n.text !== "undefined" && n.text !== "arguments") this.written(src, n.text, n)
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
        this.put(own ?? src, x.name, "gives", m)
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
