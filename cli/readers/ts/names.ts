// The name that a person types for each thing that the source declares (`../readers/README.md`, Names in TypeScript). No type is asked.
import ts from "typescript"
import { bare } from "./facts.ts"
import type { Name } from "./pen.ts"
import { type Project, isFn } from "./project.ts"
import { spot } from "./shape.ts"

const K = ts.SyntaxKind
export type Named = { name: Name; shown: string; kind: string; node: ts.Node; lines: ts.Node }

/** The expression with all that is only around it for the types. */
const whole = (n: ts.Node): ts.Node => { while (bare(n.parent) !== n.parent) n = n.parent; return n }
const atTop = (n: ts.Node) => ts.isSourceFile(n.parent) || ts.isModuleBlock(n.parent)
const isSet = (n: ts.Node): n is ts.BinaryExpression => ts.isBinaryExpression(n) && n.operatorToken.kind === K.EqualsToken

/** `submit`, `#x`, `@@iterator`, `[key]`, or nothing for a name that would look like two. */
export function memberName(n: ts.Node | undefined): string | undefined {
  if (!n) return
  if (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) return n.text
  if (ts.isStringLiteralLike(n)) return /^[^./\s]+$/.test(n.text) ? n.text : undefined
  if (!ts.isComputedPropertyName(n)) return
  const e = n.expression
  if (ts.isStringLiteralLike(e)) return memberName(e)
  if (ts.isIdentifier(e)) return `[${e.text}]`
  return ts.isPropertyAccessExpression(e) && e.expression.getText() === "Symbol" ? `@@${e.name.text}` : undefined
}

/** Is this a member of something? Then `default` is its own name. */
const held = (n: ts.Node) => ts.isClassElement(n) || ts.isTypeElement(n) || ts.isObjectLiteralElement(n) || ts.isEnumMember(n) || ts.isBindingElement(n)

/** `["app", "use"]` for `app.use`. */
function pathOf(e: ts.Node): string[] | undefined {
  if (ts.isIdentifier(e)) return [e.text]
  const last = ts.isPropertyAccessExpression(e) ? memberName(e.name) : ts.isElementAccessExpression(e) ? memberName(e.argumentExpression) : undefined
  const first = last !== undefined && pathOf((e as ts.PropertyAccessExpression).expression)
  return first ? [...first, last!] : undefined
}
/** What `exports.get = …`, `X.prototype.get = …` or `app.use = …` names at the top of a file. It is empty for `module.exports = …`. */
function given(n: ts.BinaryExpression): string[] | undefined {
  let up = whole(n).parent
  while (isSet(up)) up = whole(up).parent
  if (!(ts.isExpressionStatement(up) ? ts.isSourceFile(up.parent) : ts.isVariableDeclaration(up) && ts.isVariableStatement(up.parent.parent) && ts.isSourceFile(up.parent.parent.parent))) return
  const path = pathOf(n.left)
  const own = path?.[0] === "exports" ? path.slice(1) : path?.[0] === "module" && path[1] === "exports" ? path.slice(2) : path && path.length > 1 ? path : undefined
  return own?.filter(x => x !== "prototype")
}

export const stem = (f: string) => f.replace(/\.d\.[cm]?ts$|\.[cm]?[jt]sx?$|\.(vue|svelte|astro|mdx|html)$/, "")

/** All names of one file. */
export class Names {
  all: Named[] = []
  /** The functions that the code gives no name. */
  nameless = new Set<Named>()
  private of = new Map<ts.Node, Named>()
  private p: Project; private f: ts.SourceFile; private u: string
  constructor(p: Project, f: ts.SourceFile, u: string) {
    this.p = p; this.f = f; this.u = u
    const top = this.put(f, p.shownOf(u), "module", p.fn(f))
    this.go(f, top, top)
  }

  /** The names that a pattern makes. */
  within(b: ts.BindingName): Named[] { return ts.isIdentifier(b) ? [] : b.elements.flatMap(e => { const d = this.of.get(e); return ts.isOmittedExpression(e) ? [] : d ? [d] : this.within(e.name) }) }
  /** The name of what is declared here. */
  at(d: ts.Node): Named | undefined {
    const x = this.of.get(d)
    if (x) return x
    // In JavaScript the left side of `exports.get = …` declares.
    return ts.isBinaryExpression(d.parent) && d.parent.left === d ? this.of.get(d.parent) : undefined
  }

  private put(node: ts.Node, shown: string, kind: string, name?: Name, lines = node): Named {
    const word = shown.slice(Math.max(shown.lastIndexOf("."), shown.lastIndexOf("/")) + 1)
    const d = { name: name ?? { unit: this.u, word: word === "default" && !held(node) ? `default ${this.u}` : word, text: `${this.u} ${word}@${spot(this.f, node)}` }, shown, kind, node, lines }
    this.of.set(node, d); this.all.push(d)
    return d
  }

  /** `held`: the named thing whose value `n` is part of. Its members have a name of their own. */
  private go(n: ts.Node, around: Named, held: Named | undefined): void {
    ts.forEachChild(n, c => this.visit(c, around, held))
  }
  private visit(n: ts.Node, around: Named, held: Named | undefined): void {
    const under = (w: string | undefined) => `${around.shown}.${w ?? "default"}`
    const next = (d: Named) => this.go(n, d, d)
    if (ts.isModuleDeclaration(n)) return ts.isIdentifier(n.name) && !(n.flags & ts.NodeFlags.GlobalAugmentation) ? next(this.put(n, under(n.name.text), "const")) : this.go(n, around, held)
    if (ts.isExportAssignment(n)) return this.value(n, n.expression, under("default"))
    if ((ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n)) && atTop(n)) { const d = this.put(n, under(n.name?.text), ts.isClassDeclaration(n) ? "type" : "func", ts.isClassDeclaration(n) || n.body ? this.fn(n) : undefined); return this.go(n, d, ts.isClassDeclaration(n) ? d : undefined) }
    if ((ts.isEnumDeclaration(n) || ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n)) && atTop(n)) return next(this.put(n, under(n.name.text), "type"))
    if (ts.isVariableDeclaration(n) && ts.isVariableStatement(n.parent.parent) && atTop(n.parent.parent)) {
      if (ts.isIdentifier(n.name)) return this.value(n, n.initializer, under(n.name.text), (n.parent as ts.VariableDeclarationList).declarations.length === 1 ? n.parent.parent : n)
      const bound = (b: ts.BindingName): void => { if (!ts.isIdentifier(b)) for (const e of b.elements) if (!ts.isOmittedExpression(e)) { if (ts.isIdentifier(e.name)) this.put(e, under(e.name.text), "const"); else bound(e.name) } }
      bound(n.name)
      return this.go(n, around, undefined)
    }
    if (isSet(n)) {
      const path = given(n), f = bare(n.right)
      if (path) {
        const last = (ts.isFunctionExpression(f) || ts.isClassExpression(f)) && f.name?.text || "default"
        return this.value(n, n.right, [this.p.shownOf(this.u), ...path.length ? path : [last]].join("."), ts.isExpressionStatement(n.parent) ? n.parent : n, path.length ? undefined : this.p.shownOf(this.u))
      }
    }
    const inside = held && held.node !== this.f
    if (inside && (ts.isClassElement(n) || ts.isTypeElement(n) || ts.isObjectLiteralElement(n) || ts.isEnumMember(n)) && !ts.isConstructorDeclaration(n)) {
      const w = memberName(n.name)
      if (w !== undefined) {
        const t = `${held.shown}.${w}`
        if (isFn(n)) { const d = this.put(n, t, "method", this.fn(n)); return this.go(n, d, undefined) }
        if (ts.isMethodSignature(n) || ts.isMethodDeclaration(n) || ts.isAccessor(n)) { const d = this.put(n, t, "method"); return this.go(n, d, undefined) }
        if (ts.isPropertySignature(n)) { const d = this.put(n, t, "field"); return this.go(n, d, undefined) }
        return this.value(n, ts.isPropertyAssignment(n) || ts.isPropertyDeclaration(n) || ts.isEnumMember(n) ? n.initializer : undefined, t, n, t, "field")
      }
    }
    if (ts.isParameter(n) && ts.isParameterPropertyDeclaration(n, n.parent) && held && ts.isIdentifier(n.name)) { this.put(n, `${held.shown}.${n.name.text}`, "field"); return this.go(n, around, undefined) }
    if (isFn(n) && !ts.isConstructorDeclaration(n) || ts.isClassLike(n)) {
      // `const help = (x) => …` has the name of its variable, and who uses the variable uses the function.
      const up = whole(n).parent, holder = ts.isVariableDeclaration(up) && ts.isIdentifier(up.name) ? up : undefined
      const { line, character } = this.f.getLineAndCharacterOfPosition(n.getStart(this.f)), w = memberName((n as ts.NamedDeclaration).name ?? holder?.name)
      const d = this.put(n, `${around.shown}.${w ?? "func"}@${line + 1}:${character + 1}`, "inner", this.fn(n))
      if (holder) this.of.set(holder, d)
      if (w === undefined) this.nameless.add(d)
      return this.go(n, ts.isClassLike(n) ? d : around, ts.isClassLike(n) ? d : undefined)
    }
    const passes = ts.isObjectLiteralExpression(n) || ts.isConstructorDeclaration(n) && held || ts.isVariableDeclarationList(n) || ts.isVariableStatement(n) || ts.isModuleBlock(n) || ts.isTypeLiteralNode(n) || ts.isExpressionStatement(n) && ts.isSourceFile(n.parent) || bare(n) !== n
    this.go(n, around, passes ? held : undefined)
  }
  /** A thing that holds a value. If that is a function or a class, the two are one. */
  private value(n: ts.Node, e: ts.Expression | undefined, shown: string, lines: ts.Node = n, members = shown, kind = "const"): void {
    const f = e && bare(e)
    if (f && (isFn(f) || ts.isClassExpression(f))) {
      const d = this.put(n, shown, ts.isClassExpression(f) ? "type" : kind === "field" ? "method" : "func", this.fn(f), lines)
      this.of.set(f, d)
      return this.go(f, d, ts.isClassExpression(f) ? d : undefined)
    }
    const d = this.put(n, shown, kind, undefined, lines)
    ts.forEachChild(n, c => this.visit(c, d, kind === "field" ? undefined : members === shown ? d : { ...d, shown: members })) // what is in a part has no name
  }
  private fn(n: ts.Node) { return this.p.fn(n) }
}

export function isTest(f: string, specs: Iterable<string>): boolean {
  if (/\.(test|spec)\.[^/]+$|(^|\/)__tests__\//.test(f)) return true
  // What a runner loads before the tests, by the name that Create React App and the guides of Jest and Vitest give it.
  if (/(^|\/)(setup-?(tests?|jest|vitest)|(jest|vitest)[.-]setup)\.[cm]?[jt]sx?$/i.test(f)) return true
  for (const s of specs) if (/^(vitest|jest|@jest\/globals|mocha|chai|ava|tap|uvu|jasmine|cypress|node:test|bun:test|@playwright\/test|@testing-library\/.*)$/.test(s)) return true
  return false
}
