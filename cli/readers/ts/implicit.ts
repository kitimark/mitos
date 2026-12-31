// Calls that the language makes, and that no code names: `for (const x of list)` runs `list[Symbol.iterator]`, and `${x}` runs `x.toString`.
import ts from "typescript";
import { bare, isAssignment, memberName, whole } from "./names.js";
import { isRequire, type Owner, type Program } from "./program.js";

const iterates = ["@@iterator"];
const asText = ["@@toPrimitive", "toString", "valueOf", "@@toStringTag"];
/** What a text runs of the pattern that it gets: `"a".replace(x, "b")` runs `x[Symbol.replace]`. */
const ofPattern = new Map([["match", "@@match"], ["matchAll", "@@matchAll"], ["replace", "@@replace"], ["replaceAll", "@@replace"], ["search", "@@search"], ["split", "@@split"]]);
/** Methods of a list or a promise that make another one, with the class that `Symbol.species` gives. */
const makesAnother = /^(concat|filter|flat|flatMap|map|slice|splice|then|catch|finally|subarray)$/;
/** What reads each member of the object that it gets. */
const readsAll = /^(JSON\.stringify|Object\.(values|entries|assign)|structuredClone)$/;
/** What a library can run of a value that it gets. */
const byLibrary = ["@@iterator", "@@asyncIterator", "next", "then", "toJSON", ...asText];
const watched = new Set([...byLibrary, "toLocaleString", "return", "throw", "@@dispose", "@@asyncDispose", "@@hasInstance", "@@species", "@@isConcatSpreadable", "@@unscopables", ...ofPattern.values()]);

/** A member of the repository that the language can run, with the type of the class or the object that has it. */
interface Candidate { member: ts.Declaration; type: ts.Type; isStatic: boolean }

export class Implicit {
  private readonly candidates = new Map<string, Candidate[]>();
  private readonly known = new Map<ts.Type, Map<string, ts.Declaration[]>>();

  /** Only what the repository defines itself matters. In most of them that is little. */
  constructor(private readonly p: Program) {
    const visit = (n: ts.Node): void => {
      if ((ts.isClassElement(n) || ts.isObjectLiteralElement(n)) && (ts.isClassLike(n.parent) || ts.isObjectLiteralExpression(n.parent))) {
        const name = memberName(n.name);
        if (name !== undefined && watched.has(name) && (ts.isAccessor(n) || this.isCalled(n))) this.add(name, n);
        if (name !== undefined && ts.isAccessor(n)) p.accessors.add(name);
      }
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "defineProperty" && n.arguments[1] && ts.isStringLiteralLike(n.arguments[1])) p.accessors.add(n.arguments[1].text);
      if (ts.isNewExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "Proxy" && n.arguments?.[0]) for (const s of p.checker.getPropertiesOfType(p.checker.getTypeAtLocation(n.arguments[0]))) p.accessors.add(s.name);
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
    const isStatic = ts.isClassLike(c) && (ts.getCombinedModifierFlags(member) & ts.ModifierFlags.Static) !== 0;
    // Who asks a list for its species has the list, and not the class.
    const type = ts.isClassLike(c) && (!isStatic || name === "@@species") ? (t.getConstructSignatures()[0]?.getReturnType() ?? (c.name && checker.getSymbolAtLocation(c.name) ? checker.getDeclaredTypeOfSymbol(checker.getSymbolAtLocation(c.name)!) : t)) : t;
    const list = this.candidates.get(name);
    if (list) list.push({ member, type, isStatic });
    else this.candidates.set(name, [{ member, type, isStatic }]);
  }

  read(node: ts.Node, from: Owner): void {
    if (ts.isSpreadAssignment(node) || ts.isJsxSpreadAttribute(node)) this.p.takesAll(from, node.expression, node);
    if (ts.isSpreadAssignment(node) || ts.isJsxSpreadAttribute(node)) this.p.allMembers(from, this.p.checker.getTypeAtLocation(node.expression), node);
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.InKeyword) this.p.allMembers(from, this.p.checker.getTypeAtLocation(node.right), node);
    if (ts.isWithStatement(node)) { this.p.allMembers(from, this.p.checker.getTypeAtLocation(node.expression), node); this.run(node.expression, ["@@unscopables"], from, "takes the names from"); }
    if (ts.isForInStatement(node)) this.p.allMembers(from, this.p.checker.getTypeAtLocation(node.expression), node);
    if (ts.isCallExpression(node) && (this.p.accessors.size || this.candidates.has("toJSON"))) this.reads(node, from);
    if (ts.isForOfStatement(node)) this.loop(node, from);
    else if (ts.isSpreadElement(node)) this.iterate(node.expression, false, from);
    else if (ts.isYieldExpression(node) && node.asteriskToken && node.expression) this.iterate(node.expression, true, from);
    else if (ts.isArrayBindingPattern(node)) this.pattern(node, from);
    else if (isAssignment(node) && (ts.isArrayLiteralExpression(node.left) || ts.isObjectLiteralExpression(node.left))) this.takesApart(node.left, this.p.checker.getTypeAtLocation(node.right), from);
    else if (ts.isTemplateExpression(node) && !this.isTaggedHere(node)) for (const s of node.templateSpans) this.run(s.expression, asText, from, "makes a text of");
    else if (ts.isBinaryExpression(node)) this.operator(node, from);
    else if (ts.isPostfixUnaryExpression(node)) this.run(node.operand, asText, from, "makes a number of");
    else if (ts.isPrefixUnaryExpression(node) && /^([-+~]|\+\+|--)$/.test(ts.tokenToString(node.operator) ?? "")) this.run(node.operand, asText, from, "makes a number of");
    else if (ts.isElementAccessExpression(node)) this.run(node.argumentExpression, asText, from, "makes a key of");
    else if (ts.isComputedPropertyName(node)) this.run(node.expression, asText, from, "makes a key of");
    else if (ts.isAwaitExpression(node)) this.run(node.expression, ["then"], from, "awaits");
    else if (ts.isReturnStatement(node) && node.expression) this.given(node, node.expression, from);
    else if (ts.isArrowFunction(node) && !ts.isBlock(node.body)) this.given(node.body, node.body, from);
    else if (ts.isYieldExpression(node) && node.expression) this.given(node, node.expression, from);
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

  /** A tag of the repository gets the values themselves, and one of a library, such as `String.raw`, makes a text of them. */
  private isTaggedHere(node: ts.TemplateExpression): boolean {
    const d = ts.isTaggedTemplateExpression(node.parent) ? this.p.checker.getResolvedSignature(node.parent)?.declaration : undefined;
    return ts.isTaggedTemplateExpression(node.parent) && (!d || this.p.names.isInside(d));
  }

  private using(node: ts.VariableDeclarationList, from: Owner): void {
    const kind = node.flags & ts.NodeFlags.BlockScoped;
    if (kind !== ts.NodeFlags.Using && kind !== ts.NodeFlags.AwaitUsing) return;
    const members = ["@@dispose", "@@asyncDispose"];
    for (const d of node.declarations) {
      if (d.initializer) this.run(d.initializer, members, from, "disposes of");
      else if (this.has(members)) this.runType(this.p.checker.getTypeAtLocation(d), members, from, d, "disposes of");
    }
  }

  private has(members: readonly string[]): boolean { return this.candidates.size > 0 && members.some((m) => this.candidates.has(m)); }

  /** What an `async` function returns or yields is waited for. */
  private given(at: ts.Node, value: ts.Expression, from: Owner): void {
    if (!this.has(["then"])) return;
    let f: ts.Node = at;
    while (!ts.isFunctionLike(f)) { if (ts.isSourceFile(f)) return; f = f.parent; }
    if (ts.canHaveModifiers(f) && f.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) this.run(value, ["then"], from, "waits for");
  }

  private loop(node: ts.ForOfStatement, from: Owner): void {
    this.iterate(node.expression, node.awaitModifier !== undefined, from);
    const each = this.p.elementOf(this.p.checker.getTypeAtLocation(node.expression));
    if (each && node.awaitModifier && this.has(["then"])) this.runType(each, ["then"], from, node.expression, "waits for each of");
    if (each && !ts.isVariableDeclarationList(node.initializer)) this.takesApart(node.initializer, each, from);
  }

  /** `[[a], { b: [c] }] = value`: each list on the left goes through what it gets. */
  private takesApart(to: ts.Expression, t: ts.Type, from: Owner): void {
    const e = bare(to);
    if (isAssignment(e)) return this.takesApart(e.left, t, from);
    const { checker } = this.p;
    if (ts.isArrayLiteralExpression(e)) {
      if (this.has(iterates)) this.runType(t, iterates, from, e, "takes apart");
      const each = this.p.elementOf(t);
      if (each) for (const x of e.elements) this.takesApart(ts.isSpreadElement(x) ? x.expression : x, ts.isSpreadElement(x) ? t : each, from);
    } else if (ts.isObjectLiteralExpression(e)) {
      for (const m of e.properties) {
        const name = memberName(m.name);
        const s = name === undefined ? undefined : checker.getPropertyOfType(checker.getNonNullableType(t), name);
        this.p.member(from, s, m);
        if (s && ts.isPropertyAssignment(m)) this.takesApart(m.initializer, checker.getTypeOfSymbol(s), from);
      }
    }
  }

  /** `Object.values(x)` and the like run each getter of `x`. */
  private reads(node: ts.CallExpression, from: Owner): void {
    const text = bare(node.expression).getText();
    if (text !== "Object.keys" && !readsAll.test(text)) return;
    for (const a of node.arguments) {
      const t = this.p.checker.getTypeAtLocation(bare(a));
      this.p.allMembers(from, t, a);
      if (readsAll.test(text) && !/assign|values|entries/.test(text)) this.p.takesAll(from, a, a);
      // Nobody knows what it has. A getter without a line of its own cannot be there unnoticed.
      if (t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.NonPrimitive)) this.p.unknown(from, { kind: "code named", words: [...this.p.accessors, "toJSON"] }, `${this.p.at(a)} reads each member of ${a.getText().slice(0, 40)}, and nobody knows what that is`, "itself");
    }
  }

  private pattern(node: ts.ArrayBindingPattern, from: Owner): void {
    const value = ts.isVariableDeclaration(node.parent) ? node.parent.initializer : undefined;
    if (value) this.iterate(value, false, from);
    else this.runType(this.p.checker.getTypeAtLocation(node), iterates, from, node, "takes apart");
  }

  private iterate(e: ts.Expression, isAsync: boolean, from: Owner): void {
    for (const x of parts(this.p, this.p.checker.getTypeAtLocation(e))) if (x.flags & ts.TypeFlags.Object) for (const m of ["@@iterator", "@@asyncIterator"]) this.outside(x, m, from, e);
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
    const { checker } = this.p;
    const method = ts.isPropertyAccessExpression(f) ? f : undefined;
    for (const e of [...(node.arguments ?? []), ...(method ? [method.expression] : [])]) {
      const own = checker.getTypeAtLocation(bare(ts.isSpreadElement(e) ? e.expression : e));
      for (const t of this.inside(own)) for (const m of byLibrary) this.runAll(this.declared(t, m), m, from, e);
      // `Array.from(x)`, where `x` is any `Iterable`.
      if (e !== method?.expression) for (const x of parts(this.p, own)) if (x.flags & ts.TypeFlags.Object) for (const m of ["@@iterator", "@@asyncIterator", "then"]) if (this.candidates.has(m)) this.runAll(this.of(x, m, true), m, from, e);
      const each = this.p.elementOf(own);
      for (const x of [...parts(this.p, own), ...(each ? parts(this.p, each) : [])]) if (x.flags & ts.TypeFlags.Object) for (const m of ["@@iterator", "@@asyncIterator", "then"]) this.outside(x, m, from, e);
    }
    if (method) this.method(node, method, from);
    // What a callback of `then` gives is waited for.
    if (method && /^(then|catch|finally)$/.test(method.name.text) && this.has(["then"])) {
      for (const a of node.arguments ?? []) for (const s of checker.getTypeAtLocation(a).getCallSignatures()) this.runType(s.getReturnType(), ["then"], from, a, "waits for what comes from", true);
    }
  }

  /** What a method of a text or of a list asks for by a symbol. */
  private method(node: ts.CallExpression | ts.NewExpression, f: ts.PropertyAccessExpression, from: Owner): void {
    const name = f.name.text;
    const [first] = node.arguments ?? [];
    const t = this.p.checker.getNonNullableType(this.p.checker.getTypeAtLocation(f.expression));
    if (name === "toLocaleString") for (const x of this.inside(t)) this.runAll(this.declared(x, name), name, from, f);
    // `x.finally(f)` calls `x.then`.
    if (/^(catch|finally)$/.test(name) && t.flags & ts.TypeFlags.Object) this.outside(t, "then", from, f);
    if (name === "flatMap" && this.has(iterates) && first) for (const s of this.p.checker.getTypeAtLocation(first).getCallSignatures()) this.runType(s.getReturnType(), iterates, from, first, "goes through what comes from", true);
    const symbol = ofPattern.get(name);
    if (symbol && first && t.flags & ts.TypeFlags.StringLike) this.run(first, [symbol], from, "looks for");
    const spreads = "@@isConcatSpreadable";
    if (name === "concat" && this.candidates.has(spreads)) for (const a of node.arguments ?? []) for (const x of this.inside(this.p.checker.getTypeAtLocation(a))) this.runAll(this.declared(x, spreads), spreads, from, a);
    if (makesAnother.test(name)) for (const c of this.candidates.get("@@species") ?? []) if (this.p.checker.isTypeAssignableTo(c.type, t)) this.runAll([c.member], "@@species", from, f);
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
      for (const i of this.p.checker.getIndexInfosOfType(x)) visit(i.type, depth - 1);
      if (own && !(x.symbol.flags & ts.SymbolFlags.Class)) for (const s of this.p.checker.getPropertiesOfType(x)) visit(this.p.checker.getTypeOfSymbol(s), depth - 1);
    };
    visit(t, 3);
    return all;
  }

  private run(e: ts.Expression, members: readonly string[], from: Owner, does: string): void {
    if (!members.some((m) => this.candidates.has(m))) return;
    this.runType(this.p.checker.getTypeAtLocation(e), members, from, e, does);
    // `x as unknown as string` is still an `x`.
    if (bare(e) !== e) this.runType(this.p.checker.getTypeAtLocation(bare(e)), members, from, e, does, true);
    // `const x: any = { … }` is that object, or what somebody puts there later, and for that there is a hole.
    const v = bare(e);
    const d = ts.isIdentifier(v) && this.p.isAny(this.p.checker.getTypeAtLocation(v)) ? this.p.meaning(v).symbol?.valueDeclaration : undefined;
    if (d && ts.isVariableDeclaration(d) && d.initializer) this.runType(this.p.checker.getTypeAtLocation(bare(d.initializer)), members, from, e, does, true);
  }

  /** Link to each member that can run. `does` is what the code does with the value. */
  private runType(t: ts.Type, members: readonly string[], from: Owner, node: ts.Node, does: string, onlyKnown = false): void {
    for (const x of parts(this.p, t)) {
      if (onlyKnown && !(x.flags & ts.TypeFlags.Object)) continue;
      if (x.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.NonPrimitive | ts.TypeFlags.TypeParameter) || isEmpty(this.p, x)) {
        const words = members.filter((m) => this.candidates.has(m));
        if (words.length) this.p.unknown(from, { kind: "code named", words }, `${this.p.at(node)} ${does} ${whole(node).getText().replace(/\\s+/g, " ").slice(0, 40)}, and nobody knows what that is`, "itself");
        continue;
      }
      if (!(x.flags & ts.TypeFlags.Object)) continue;
      // The text of a list has the text of each thing in it. A list in a list is not looked at.
      const each = members === asText ? this.p.checker.getIndexTypeOfType(x, ts.IndexKind.Number) : undefined;
      if (each) this.runType(each, [...asText], from, node, does, true);
      for (const m of members) {
        this.runAll(this.of(x, m), m, from, node);
        this.outside(x, m, from, node);
      }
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

  /** A library declares this member, and something of the repository can stand there. */
  private outside(t: ts.Type, name: string, from: Owner, node: ts.Node): void {
    const s = this.p.byWord(t, name);
    if (s?.declarations?.some((d) => !this.p.names.isInside(d))) this.p.member(from, s, node);
  }

  /** The members of the repository with this name that a value of this type can have. With `ifThere` only if the type has such a member. */
  private of(t: ts.Type, name: string, ifThere = false): ts.Declaration[] {
    if (ifThere && !this.p.byWord(t, name)) return [];
    let byName = this.known.get(t);
    if (!byName) this.known.set(t, (byName = new Map()));
    let all = byName.get(name);
    if (all) return all;
    // What the type declares leads to all that can be there. If it declares nothing, each value that fits the type can have it.
    all = this.declared(t, name);
    if (!all.length) all = ((this.candidates.get(name) ?? []).filter((c) => !c.isStatic && this.p.checker.isTypeAssignableTo(c.type, t)).map((c) => c.member));
    byName.set(name, all);
    return all;
  }

  /** The member of the repository that this type has by itself, or from a class above it. */
  private declared(t: ts.Type, name: string): ts.Declaration[] {
    if (!this.candidates.has(name)) return [];
    const own = this.p.byWord(t, name);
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
