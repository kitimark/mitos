// Calls that the language makes, and that no code names: `for (const x of list)` runs `list[Symbol.iterator]`, and `${x}` runs `x.toString`.
import ts from "typescript";
import { bare, isAssignment, memberName, whole } from "./names.js";
import { isRequire, type Owner, type Program } from "./program.js";

const iterates = ["@@iterator"];
const asText = ["@@toPrimitive", "toString", "valueOf"];
/** What a library can run of a value that it gets. */
const byLibrary = ["@@iterator", "@@asyncIterator", "next", "then", "toJSON", ...asText];
const watched = new Set([...byLibrary, "return", "throw", "@@dispose", "@@asyncDispose", "@@hasInstance"]);

/** A member of the repository that the language can run, with the type of the class or the object that has it. */
interface Candidate { member: ts.Declaration; type: ts.Type }

export class Implicit {
  private readonly candidates = new Map<string, Candidate[]>();
  private readonly known = new Map<ts.Type, Map<string, ts.Declaration[]>>();

  /** Only what the repository defines itself matters. In most of them that is little. */
  constructor(private readonly p: Program) {
    const visit = (n: ts.Node): void => {
      if ((ts.isClassElement(n) || ts.isObjectLiteralElement(n)) && (ts.isClassLike(n.parent) || ts.isObjectLiteralExpression(n.parent))) {
        const name = memberName(n.name);
        if (name !== undefined && watched.has(name) && this.isCalled(n)) this.add(name, n);
      }
      ts.forEachChild(n, visit);
    };
    for (const sf of p.program.getSourceFiles()) if (p.names.isInside(sf)) visit(sf);
  }

  /** `next: "a"` is only data. */
  private isCalled(m: ts.ClassElement | ts.ObjectLiteralElement): boolean {
    const t = this.p.checker.getTypeAtLocation(m);
    return ts.isMethodDeclaration(m) || this.p.callable(t) || this.p.isAny(t);
  }

  private add(name: string, member: ts.ClassElement | ts.ObjectLiteralElement): void {
    const { checker } = this.p;
    const c = member.parent;
    const t = checker.getTypeAtLocation(c);
    const isStatic = ts.isClassLike(c) && ts.getCombinedModifierFlags(member) & ts.ModifierFlags.Static;
    const type = ts.isClassLike(c) && !isStatic ? (t.getConstructSignatures()[0]?.getReturnType() ?? (c.name && checker.getSymbolAtLocation(c.name) ? checker.getDeclaredTypeOfSymbol(checker.getSymbolAtLocation(c.name)!) : t)) : t;
    const list = this.candidates.get(name);
    if (list) list.push({ member, type });
    else this.candidates.set(name, [{ member, type }]);
  }

  read(node: ts.Node, from: Owner): void {
    if (!this.candidates.size) return;
    if (ts.isForOfStatement(node)) this.iterate(node.expression, node.awaitModifier !== undefined, from);
    else if (ts.isSpreadElement(node)) this.iterate(node.expression, false, from);
    else if (ts.isYieldExpression(node) && node.asteriskToken && node.expression) this.iterate(node.expression, true, from);
    else if (ts.isArrayBindingPattern(node)) this.pattern(node, from);
    else if (isAssignment(node) && ts.isArrayLiteralExpression(node.left)) this.iterate(node.right, false, from);
    else if (ts.isTemplateExpression(node) && !ts.isTaggedTemplateExpression(node.parent)) for (const s of node.templateSpans) this.run(s.expression, asText, from, "makes a text of");
    else if (ts.isBinaryExpression(node)) this.operator(node, from);
    else if (ts.isPrefixUnaryExpression(node) && /^[-+~]$/.test(ts.tokenToString(node.operator) ?? "")) this.run(node.operand, asText, from, "makes a number of");
    else if (ts.isElementAccessExpression(node)) this.run(node.argumentExpression, asText, from, "makes a key of");
    else if (ts.isComputedPropertyName(node)) this.run(node.expression, asText, from, "makes a key of");
    else if (ts.isAwaitExpression(node)) this.run(node.expression, ["then"], from, "awaits");
    else if (ts.isVariableDeclarationList(node)) this.using(node, from);
    else if (ts.isCallExpression(node) || ts.isNewExpression(node)) {
      this.written(node, from);
      this.library(node, from);
    }
  }

  private operator(node: ts.BinaryExpression, from: Owner): void {
    const op = ts.tokenToString(node.operatorToken.kind) ?? "";
    if (op === "instanceof") this.run(node.right, ["@@hasInstance"], from, "asks");
    else if (/^(\+|-|\*\*?|\/|%|<=?|>=?|<<|>>>?|&|\||\^|[=!]=)=?$/.test(op) && !/^[=!]==$/.test(op)) for (const e of [node.left, node.right]) this.run(e, asText, from, "computes with");
  }

  private using(node: ts.VariableDeclarationList, from: Owner): void {
    const kind = node.flags & ts.NodeFlags.BlockScoped;
    if (kind !== ts.NodeFlags.Using && kind !== ts.NodeFlags.AwaitUsing) return;
    for (const d of node.declarations) if (d.initializer) this.run(d.initializer, ["@@dispose", "@@asyncDispose"], from, "disposes of");
  }

  private pattern(node: ts.ArrayBindingPattern, from: Owner): void {
    const value = ts.isVariableDeclaration(node.parent) ? node.parent.initializer : undefined;
    if (value) this.iterate(value, false, from);
    else this.runType(this.p.checker.getTypeAtLocation(node), iterates, from, node, "takes apart");
  }

  private iterate(e: ts.Expression, isAsync: boolean, from: Owner): void {
    this.run(e, isAsync ? ["@@asyncIterator", ...iterates] : iterates, from, "goes through");
  }

  /** `x.toString()`, where only the language declares it: each object has one. */
  private written(node: ts.CallExpression | ts.NewExpression, from: Owner): void {
    const f = bare(node.expression);
    const name = ts.isPropertyAccessExpression(f) ? f.name.text : ts.isElementAccessExpression(f) ? memberName(ts.factory.createComputedPropertyName(f.argumentExpression)) : undefined;
    if (name === undefined || !this.candidates.has(name) || !(ts.isPropertyAccessExpression(f) || ts.isElementAccessExpression(f))) return;
    const t = this.p.checker.getTypeAtLocation(f.expression);
    if (!this.p.isAny(t) && !this.declared(t, name).length) this.run(f.expression, [name], from, `runs ${name} of`);
  }

  /** A library can run these members of what it gets, and of what is in it: `String(x)`, `[x].join()`, `JSON.stringify({ x })`. */
  private library(node: ts.CallExpression | ts.NewExpression, from: Owner): void {
    if (isRequire(node)) return;
    const d = this.p.checker.getResolvedSignature(node)?.declaration;
    if (!d || this.p.names.isInside(d)) return;
    const f = bare(node.expression);
    for (const e of [...(node.arguments ?? []), ...(ts.isPropertyAccessExpression(f) ? [f.expression] : [])]) {
      for (const t of this.inside(this.p.checker.getTypeAtLocation(ts.isSpreadElement(e) ? e.expression : e))) {
        for (const m of byLibrary) this.runAll(this.declared(t, m), m, from, e);
      }
    }
  }

  /** The types of the repository that a value has in it, not far down. */
  private inside(t: ts.Type): Set<ts.Type> {
    const all = new Set<ts.Type>();
    const visit = (x: ts.Type, depth: number): void => {
      if (depth === 0 || all.has(x)) return;
      if (x.isUnionOrIntersection()) return x.types.forEach((y) => visit(y, depth));
      if (!(x.flags & ts.TypeFlags.Object)) return;
      const own = x.symbol?.declarations?.some((d) => this.p.names.isInside(d));
      if (own) all.add(x);
      for (const a of this.p.typeArguments(x)) visit(a, depth - 1);
      if (own && !(x.symbol.flags & ts.SymbolFlags.Class)) for (const s of this.p.checker.getPropertiesOfType(x)) visit(this.p.checker.getTypeOfSymbol(s), depth - 1);
    };
    visit(t, 3);
    return all;
  }

  private run(e: ts.Expression, members: readonly string[], from: Owner, does: string): void {
    if (members.some((m) => this.candidates.has(m))) this.runType(this.p.checker.getTypeAtLocation(e), members, from, e, does);
  }

  /** Link to each member that can run. `does` is what the code does with the value. */
  private runType(t: ts.Type, members: readonly string[], from: Owner, node: ts.Node, does: string): void {
    for (const x of parts(this.p, t)) {
      if (x.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.NonPrimitive | ts.TypeFlags.TypeParameter) || isEmpty(this.p, x)) {
        const words = members.filter((m) => this.candidates.has(m));
        if (words.length) this.p.unknown(from, { kind: "code named", words }, `${this.p.at(node)} ${does} ${whole(node).getText().replace(/\\s+/g, " ").slice(0, 40)}, and nobody knows what that is`);
        continue;
      }
      if (!(x.flags & ts.TypeFlags.Object)) continue;
      for (const m of members) this.runAll(this.of(x, m), m, from, node);
    }
  }

  private runAll(found: readonly ts.Declaration[], name: string, from: Owner, node: ts.Node): void {
    for (const d of found) {
      this.p.link(from, "uses", this.p.declared(d), node);
      // What `[Symbol.iterator]` gives is asked for the next value.
      if (/[iI]terator$/.test(name)) this.steps(d, from, node);
    }
  }

  private steps(d: ts.Declaration, from: Owner, node: ts.Node): void {
    const result = this.p.checker.getTypeAtLocation(d).getCallSignatures()[0]?.getReturnType();
    if (result) for (const x of parts(this.p, result)) if (x.flags & ts.TypeFlags.Object) for (const m of ["next", "return"]) for (const y of this.of(x, m)) this.p.link(from, "uses", this.p.declared(y), node);
  }

  /** The members of the repository with this name that a value of this type can have. */
  private of(t: ts.Type, name: string): ts.Declaration[] {
    let byName = this.known.get(t);
    if (!byName) this.known.set(t, (byName = new Map()));
    let all = byName.get(name);
    if (all) return all;
    // What the type declares leads to all that can be there. If it declares nothing, each value that fits the type can have it.
    all = this.declared(t, name);
    if (!all.length) all = ((this.candidates.get(name) ?? []).filter((c) => this.p.checker.isTypeAssignableTo(c.type, t)).map((c) => c.member));
    byName.set(name, all);
    return all;
  }

  /** The member of the repository that this type has by itself, or from a class above it. */
  private declared(t: ts.Type, name: string): ts.Declaration[] {
    if (!this.candidates.has(name)) return [];
    const own = this.p.checker.getPropertiesOfType(t).find((s) => s.declarations?.some((d) => memberName(ts.getNameOfDeclaration(d)) === name));
    return (own?.declarations ?? []).filter((d) => this.p.names.isInside(d) && this.p.isCode(d, own));
  }
}

/** The parts of a union. A type parameter counts as what it has to be. */
function parts(p: Program, t: ts.Type): ts.Type[] {
  if (t.isUnion()) return t.types.flatMap((x) => parts(p, x));
  if (t.flags & ts.TypeFlags.Instantiable) {
    const c = p.checker.getBaseConstraintOfType(t);
    return c && c !== t ? parts(p, c) : [t];
  }
  return [t];
}

/** `{}`, which everything fits. */
const isEmpty = (p: Program, t: ts.Type): boolean =>
  (t.flags & ts.TypeFlags.Object) !== 0 && t.symbol !== undefined && (t.symbol.flags & ts.SymbolFlags.TypeLiteral) !== 0 && p.checker.getPropertiesOfType(t).length === 0 &&
  t.getCallSignatures().length === 0 && p.checker.getIndexInfosOfType(t).length === 0;
