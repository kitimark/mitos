// What each step of the reader asks the type checker, and the lines that it prints about a piece of code.
import path from "node:path";
import ts from "typescript";
import type { End, Relation, Unknown } from "./lines.js";
import { hasCode } from "./flow.js";
import { bare, holdsFunction, isAssignment, isBody, isFunctionValue, isStore, memberName, whole, type Body, type Names } from "./names.js";
import type { Out } from "./out.js";

/** The repository, as far as each program needs it. */
export interface Repository {
  root: string;
  /** The files that Git does not ignore. */
  files: ReadonlySet<string>;
  /** The names of the packages that are in it. */
  packages: ReadonlySet<string>;
}

/** A file that was built. Its code is in another file. */
export interface Built { name: string; last: string; dir: string; at: string }

/** Behind each import. */
export interface Meaning {
  /** What the name stands for, if something declares it. */
  symbol: ts.Symbol | undefined;
  /** What declares the name in this file, such as an import. */
  local: ts.Declaration | undefined;
  /** Whether the checker knows the name at all. */
  known: boolean;
}

/** The names that a piece of code belongs to. */
export type Owner = readonly string[];

/** `require("x")` */
export const isRequire = (n: ts.Node): n is ts.CallExpression => ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "require" && n.arguments.length === 1;

export class Program {
  readonly checker: ts.TypeChecker;
  readonly options: ts.CompilerOptions;
  /** Members outside of the repository that the code uses. */
  readonly dynamic = new Set<ts.Declaration>();
  /** The types of the clients of Connect that the code makes. */
  readonly clients = new Set<ts.Type>();
  readonly built = new Map<string, Built>();
  /** Values without a name of their own that were put somewhere. Their code is read once more, for them alone. */
  readonly toRead: { node: ts.Node; name: string }[] = [];
  /** The one that is read now. */
  reading: ts.Node | undefined;
  /** The names of what runs code when a plain member is read or set: a getter, a setter, and each member of a proxy. */
  readonly accessors = new Set<string>();
  private readonly holding = new Map<ts.Type, boolean>();
  private readonly plain = new Map<ts.Type, boolean>();
  /** Whether a parameter is only called, and nothing if that is looked for now. */
  private readonly calledOnly = new Map<ts.ParameterDeclaration, boolean | undefined>();
  private readonly leaving = new Map<ts.Node, Map<ts.Symbol, boolean>>();
  /** Variables whose values are looked for now. */
  private readonly following = new Set<ts.Declaration>();

  constructor(readonly out: Out, readonly names: Names, readonly program: ts.Program, readonly repository: Repository) {
    this.checker = program.getTypeChecker();
    this.options = program.getCompilerOptions();
    names.holds = (m) => {
      const t = this.checker.getTypeAtLocation(m);
      return !this.isAny(t) && this.callable(t);
    };
  }

  // ### Lines

  at(node: ts.Node): string {
    const sf = node.getSourceFile();
    const file = this.names.inside(sf.fileName) ?? sf.fileName.replace(/^.*\/node_modules\//, "");
    return `${file}:${sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1}`;
  }

  /** `exact` says that the value is known, and not only its type. */
  link(from: Owner, rel: Relation, to: string | Owner, node: ts.Node, exact = false): void {
    for (const f of from) for (const t of typeof to === "string" ? [to] : to) if (f !== t) this.out.link(rel, f, t, this.at(node), exact);
  }

  hole(from: Owner, rel: Relation, why: string, end?: End): void {
    for (const f of from) this.out.hole(rel, f, why, end);
  }

  unknown(from: Owner, what: Unknown, why: string): void {
    for (const f of from) this.out.unknown(f, what, why);
  }

  /** Code uses something of a file of the repository that is not here, such as one that a tool makes. That file can send any HTTP request itself. */
  missingFile(from: Owner, why: string): void { for (const f of from) this.out.httpHole(f, why, undefined); }

  // ### Types

  isAny(t: ts.Type): boolean { return (t.flags & ts.TypeFlags.Any) !== 0; }

  callable(t: ts.Type): boolean {
    // The parts are not asked for their own type without null: for a type parameter that is an intersection with itself.
    const calls = (x: ts.Type): boolean =>
      x.isUnionOrIntersection() ? x.types.some(calls) : x.getCallSignatures().length + x.getConstructSignatures().length > 0 || isFunctionType(x);
    return calls(this.checker.getNonNullableType(t)) || calls(this.checker.getApparentType(t));
  }

  /** Whether the value of this expression can be called. */
  isCallable(e: ts.Node): boolean {
    // `f as any` is still `f`.
    return this.callable(this.checker.getTypeAtLocation(e)) || (ts.isExpression(e) && bare(e) !== e && this.callable(this.checker.getTypeAtLocation(bare(e))));
  }

  // ### Names in expressions

  /** Whether a value of type `any` comes out of a package that has no types. Then it is code of that package, as it is with types. */
  fromLibrary(value: ts.Expression, imported: (local: ts.Node | undefined) => boolean, depth = 8): boolean {
    const e = bare(value);
    if (depth === 0) return false;
    const next = (x: ts.Expression): boolean => this.fromLibrary(x, imported, depth - 1);
    if (ts.isCallExpression(e) && isRequire(e)) return imported(e);
    if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e) || ts.isCallExpression(e) || ts.isNewExpression(e) || ts.isAwaitExpression(e)) return next(e.expression);
    if (!ts.isIdentifier(e)) return false;
    const { local } = this.meaning(e);
    if (imported(local)) return true;
    const d = local && rootOf(local);
    return d !== undefined && ts.isVariableDeclaration(d) && d.initializer !== undefined && next(d.initializer);
  }

  /** Whether this expression is called where it stands. */
  isCalled(node: ts.Node): boolean {
    const n = whole(node);
    const p = n.parent;
    return ((ts.isCallExpression(p) || ts.isNewExpression(p)) && p.expression === n) || (ts.isTaggedTemplateExpression(p) && p.tag === n);
  }

  behind(s: ts.Symbol): ts.Symbol { return s.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(s) : s; }

  meaning(id: ts.Node): Meaning {
    // In `({ f = g } = x)` only `f` is the short name, and `g` is an expression.
    const here = ts.isShorthandPropertyAssignment(id.parent) && id.parent.name === id
      ? this.checker.getShorthandAssignmentValueSymbol(id.parent)
      : this.checker.getSymbolAtLocation(id);
    const symbol = here && this.behind(here);
    return { symbol: symbol?.declarations?.length ? symbol : undefined, local: here?.declarations?.[0], known: symbol !== undefined };
  }

  /** What `f` or `x.f` stands for. Other expressions name nothing by themselves. */
  named(e: ts.Expression): ts.Symbol | undefined {
    if (ts.isIdentifier(e)) return this.meaning(e).symbol;
    return ts.isPropertyAccessExpression(e) ? this.meaning(e.name).symbol : undefined;
  }

  /** Whether running this declaration runs code: a function, a class, a variable of a module, or a member that holds a function. */
  isCode(d: ts.Node, s: ts.Symbol | undefined): boolean {
    if (ts.isFunctionDeclaration(d) || ts.isClassLike(d) || ts.isMethodDeclaration(d) || ts.isMethodSignature(d)) return true;
    if (ts.isAccessor(d) || ts.isEnumDeclaration(d) || ts.isExportAssignment(d)) return true;
    if (isFunctionValue(d)) return true;
    if (ts.isVariableDeclaration(d) || ts.isBindingElement(d)) return this.names.hasOwn(d);
    // In JavaScript an assignment declares: `exports.get = …`, `X.prototype.get = …`, `this.get = …`.
    const assigns = ts.isPropertyAccessExpression(d) || ts.isElementAccessExpression(d) ? d.parent : d;
    if (isAssignment(assigns) && this.names.hasOwn(assigns)) return true;
    const holds = ts.isParameter(d)
      ? ts.isParameterPropertyDeclaration(d, d.parent)
      : isAssignment(assigns) || ts.isPropertyDeclaration(d) || ts.isPropertySignature(d) || ts.isPropertyAssignment(d) || ts.isShorthandPropertyAssignment(d);
    return holds && s !== undefined && this.callable(this.checker.getTypeOfSymbol(s));
  }

  /** The declarations of a symbol that are code. */
  code(s: ts.Symbol | undefined): ts.Declaration[] { return (s?.declarations ?? []).filter((d) => this.isCode(d, s)); }

  // ### Values without a name
  //
  // The code around such a function has all of its links, and is no value itself. So a function that is put somewhere gets a name,
  // `Story.func1`, and the links of its own code. What it takes from the code around it has to be among them.

  /** The code of this declaration, if it has no name of its own. */
  unnamed(d: ts.Node): Body | undefined {
    if (!this.names.isInside(d)) return undefined;
    let b: ts.Node = d;
    if (ts.isPropertyAssignment(d) || ts.isPropertyDeclaration(d) || ts.isVariableDeclaration(d)) {
      if (!d.initializer) return undefined;
      b = bare(d.initializer);
    } else if ((ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d)) && !d.body && d.name) {
      b = this.checker.getSymbolAtLocation(d.name)?.declarations?.find(isBody) ?? d;
    }
    return isBody(b) && !this.names.isNamed(b) ? b : undefined;
  }

  /** The name of a value that has none and is put somewhere. */
  value(n: ts.Node): string {
    const name = this.names.value(n);
    const file = this.names.inside(n.getSourceFile().fileName);
    if (file === undefined || !this.out.make(name, file)) return name;
    // The code around it has each link of it, but for a parameter that its callers have. So this is `takes`, as for a parameter.
    this.link(this.names.of(n), "takes", name, n);
    for (let up = n.parent; !ts.isSourceFile(up); up = up.parent) {
      if (!isBody(up) || this.names.isNamed(up)) continue;
      const around = this.names.value(up);
      this.out.whenMade(around, () => this.link([around], "takes", name, n));
    }
    this.toRead.push({ node: n, name });
    return name;
  }

  /** What a value can be that is declared here. A slot without a name of its own, such as a parameter, is the function that has it. */
  declared(d: ts.Node): Owner {
    const b = this.unnamed(d);
    return b ? [this.value(b)] : this.computed(d) ?? this.names.of(d);
  }

  /** `{ f: table.get("a")! }` in a function: `f` has no name of its own, and is what that expression gives. */
  private computed(d: ts.Node): Owner | undefined {
    const e = ts.isPropertyAssignment(d) ? d.initializer : ts.isShorthandPropertyAssignment(d) ? d.name : undefined;
    if (!e || this.names.hasOwn(d) || !this.names.isInside(d) || this.computing.has(d) || isBody(bare(e)) || !this.isCallable(e)) return undefined;
    this.computing.add(d);
    const all = this.functions(e);
    this.computing.delete(d);
    return all.length ? all : undefined;
  }
  private readonly computing = new Set<ts.Node>();

  /** What a named place starts with, if that is no plain name: who calls the place runs what the expression gives. */
  startsWith(d: ts.VariableDeclaration | ts.PropertyAssignment | ts.PropertyDeclaration | ts.ParameterDeclaration): void {
    const e = d.initializer && bare(d.initializer);
    if (ts.isParameter(d)) {
      const own = e && this.isCallable(e) ? this.parameter(d) : undefined;
      if (e && own !== undefined) this.link([own], "can-be", this.functions(e), e);
      return;
    }
    if (!e || isBody(e) || !this.names.hasOwn(d) || this.names.of(d).length !== 1 || !this.names.isInside(d) || this.isAny(this.checker.getTypeAtLocation(e)) || !this.isCallable(e)) return;
    this.canBe(d, this.functions(e).filter((x) => x !== this.names.one(d)), e);
  }

  /** The code names what is declared here. */
  use(from: Owner, d: ts.Declaration, node: ts.Node): void {
    const exact = isExact(node);
    const b = this.unnamed(d);
    if (b && this.reading) {
      if (!within(b, this.reading)) this.link(from, "uses", this.value(b), node);
      // Somebody who got the object can have put another function there.
      if (!ts.isFunctionDeclaration(d) && !ts.isClassLike(d)) for (const to of this.around(d)) this.link(from, "uses", to, node);
      return;
    }
    for (const to of this.names.of(d)) this.link(from, "uses", to, node, exact);
    for (const to of this.computed(d) ?? []) this.link(from, "uses", to, node);
    const name = b && this.names.value(b);
    if (name !== undefined) this.out.whenMade(name, () => this.link(from, "uses", name, node));
  }

  // ### Parameters
  //
  // What a caller hands over is in the parameter `run(f)`, and not in `run`. So who calls `run` does not use what the others hand over.
  // If `run` only calls it, `run` leads to it by `takes`: a caller has a link of its own to what it hands over. So who comes to `run` from one caller
  // does not get what the others hand over. If `run` keeps it, that is a plain use.

  /** The name of this parameter, if it can hold a function. */
  parameter(p: ts.Node | undefined): string | undefined {
    if (p && ts.isParameter(p) && ts.isParameterPropertyDeclaration(p, p.parent) && this.names.hasOwn(p)) return this.names.one(p);
    const name = this.parameterName(p);
    if (name === undefined || !p || !ts.isParameter(p)) return undefined;
    const file = this.names.inside(p.getSourceFile().fileName);
    // The member of an interface has no code that could keep it.
    if (file !== undefined && this.out.make(name, file)) this.out.called.push({ unit: this.out.unit, from: this.names.one(p.parent), to: name, at: this.at(p), keeps: !ts.isMethodSignature(p.parent) && !this.isOnlyCalled(p) });
    return name;
  }

  private parameterName(p: ts.Node | undefined): string | undefined {
    if (!p || !ts.isParameter(p) || !ts.isIdentifier(p.name) || p.dotDotDotToken || !this.isOfFunction(p)) return undefined;
    return `${this.names.one(p.parent)}(${p.name.text})`;
  }

  /** Whether this parameter can hold a function, and its function has one name of its own. */
  private isOfFunction(p: ts.ParameterDeclaration): boolean {
    const f = p.parent;
    if (ts.isMethodSignature(f)) {
      if (!this.names.isInside(f) || !this.names.hasOwn(f)) return false;
    } else if (!(isBody(f) || ts.isConstructorDeclaration(f)) || ts.isClassLike(f) || ts.isAccessor(f) || ts.isParameterPropertyDeclaration(p, f) || !this.names.isInside(f) || !this.isNamedFunction(f) || this.names.of(f).length !== 1) return false;
    const t = this.checker.getTypeAtLocation(p);
    return this.isAny(t) || this.callable(t);
  }

  private isOnlyCalled(p: ts.ParameterDeclaration): boolean {
    if (this.calledOnly.has(p)) return this.calledOnly.get(p) ?? false;
    this.calledOnly.set(p, undefined);
    const is = this.findOnlyCalled(p);
    this.calledOnly.set(p, is);
    return is;
  }

  private findOnlyCalled(p: ts.ParameterDeclaration): boolean {
    const f = p.parent;
    if (p.dotDotDotToken || !ts.isIdentifier(p.name) || !this.isOfFunction(p) || ts.isIndexSignatureDeclaration(f)) return false;
    // Next to the function there can be the types of other ways to call it, and nothing else.
    const own = !isFunctionValue(f) && "name" in f && f.name ? this.checker.getSymbolAtLocation(f.name) : undefined;
    if (own?.declarations?.some((d) => d !== f && (d.kind !== f.kind || isBody(d)))) return false;
    const s = this.checker.getSymbolAtLocation(p.name);
    const { text } = p.name;
    const fine = (n: ts.Node): boolean => {
      if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) return true;
      if (ts.isIdentifier(n) && n !== p.name) {
        if (n.text === "arguments") return false;
        if (n.text === text && this.meaning(n).symbol === s && !this.onlyCalls(n, p)) return false;
      }
      return !ts.forEachChild(n, (c) => !fine(c));
    };
    return fine(f);
  }

  /** Whether this use of the parameter calls it, looks whether it is there, or hands it on to a parameter that is only called. */
  private onlyCalls(id: ts.Identifier, own: ts.ParameterDeclaration): boolean {
    // A function around it has to end up in the same places, or somebody can keep it.
    for (let up: ts.Node = id.parent; up !== own.parent; up = up.parent) {
      if (ts.isClassLike(up)) return false;
      if (ts.isFunctionLike(up) && !(isFunctionValue(up) && (this.isCalled(up) || this.isGivenAway(up, own)))) return false;
    }
    if (this.isCalled(id) || this.isGivenAway(id, own)) return true;
    const e = whole(id);
    const up = e.parent;
    if (ts.isPropertyAccessExpression(up) && up.expression === e) return /^(name|length)$/.test(up.name.text) || (/^(call|apply)$/.test(up.name.text) && this.isCalled(up));
    if (ts.isTypeOfExpression(up) || ts.isIfStatement(up) || (ts.isConditionalExpression(up) && up.condition === e)) return true;
    if (ts.isPrefixUnaryExpression(up)) return up.operator === ts.SyntaxKind.ExclamationToken;
    return ts.isBinaryExpression(up) && (/^[!=]==?$/.test(up.operatorToken.getText()) || (up.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken && up.left === e));
  }

  /** Whether this is an argument for a parameter that is only called, or a function without a name that goes right into a library. */
  private isGivenAway(n: ts.Node, own: ts.ParameterDeclaration): boolean {
    const e = whole(n);
    const call = e.parent;
    if (!ts.isCallExpression(call) || call.expression === e) return false;
    const d = this.checker.getResolvedSignature(call)?.declaration;
    if (!d || ts.isJSDocSignature(d)) return false;
    if (!this.names.isInside(d)) return isFunctionValue(n);
    const i = call.arguments.findIndex((a) => a === e);
    const to = call.arguments.slice(0, i).some(ts.isSpreadElement) ? undefined : this.parametersOf(d)[i];
    return to !== undefined && (to === own || this.isOnlyCalled(to));
  }

  /** The parameters that a call gives something to. `this` is none of them. A function that is declared in more than one way has them
   * where its code is. */
  parametersOf(d: ts.SignatureDeclaration): ts.ParameterDeclaration[] {
    const code = (ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d)) && !d.body && d.name ? this.checker.getSymbolAtLocation(d.name)?.declarations?.find(isBody) : undefined;
    const of = code && ts.isFunctionLike(code) ? code : d;
    return of.parameters.filter((p) => !(ts.isIdentifier(p.name) && p.name.text === "this"));
  }

  /** The names that a function without a name of its own takes a parameter by. */
  private slotOf(p: ts.ParameterDeclaration): Owner {
    const own = this.parameter(p);
    return own === undefined ? this.names.of(p) : [own];
  }

  /** What is put here can be one of these. */
  canBe(place: ts.Node, values: Owner, node: ts.Node, exact = false): void {
    for (const to of values) this.link(this.names.of(place), "can-be", to, node, exact);
    const b = this.unnamed(place);
    const name = b && this.names.value(b);
    if (name !== undefined) this.out.whenMade(name, () => { for (const to of values) this.link([name], "can-be", to, node, exact); });
  }

  /** Types whose values went where nobody says what is asked for. */
  private readonly hidden = new Set<ts.Type>();

  /** A value of this type goes into an `any`, an `object`, or a library that takes what it gets. Who gets an object can call what is in it, by any name.
   * Only objects that are written in place are looked into: to ask for each member of each type takes more memory than a machine has. */
  hide(t: ts.Type, depth = 4): void {
    if (depth === 0 || this.hidden.has(t) || !(t.flags & (ts.TypeFlags.Object | ts.TypeFlags.UnionOrIntersection))) return;
    this.hidden.add(t);
    if (t.isUnionOrIntersection()) return t.types.forEach((x) => this.hide(x, depth));
    for (const x of this.typeArguments(t)) this.hide(x, depth - 1);
    // `Object.values(new Own())` has the functions that its fields hold, and none of its methods.
    if ((t.symbol?.flags ?? 0) & ts.SymbolFlags.Class) for (const c of t.symbol.declarations ?? []) if (ts.isClassLike(c) && this.names.isInside(c)) {
      for (const m of c.members) if (ts.isPropertyDeclaration(m) && holdsFunction(m.initializer) && this.names.hasOwn(m)) for (const n of this.names.of(m)) this.out.taken.add(n);
    }
    if (!((t.symbol?.flags ?? 0) & ts.SymbolFlags.ObjectLiteral) || !t.symbol.declarations?.some((d) => this.names.isInside(d))) return;
    for (const s of this.checker.getPropertiesOfType(t)) {
      this.hide(this.checker.getTypeOfSymbol(s), depth - 1);
      for (const d of this.code(s)) if (this.names.isInside(d) && this.names.hasOwn(d)) for (const n of this.names.of(d)) this.out.taken.add(n);
    }
  }

  /** Somebody has this module as a value, and can take each thing out of it that it exports, by any name. */
  leavesModule(module: ts.Symbol | undefined): void {
    if (!module?.declarations?.some((d) => ts.isSourceFile(d) && this.names.isInside(d))) return;
    for (const s of this.checker.getExportsOfModule(module)) for (const d of this.code(this.behind(s))) for (const n of this.names.of(d)) this.out.taken.add(n);
  }

  /** What the code does with a module that nobody can tell. It can only name members of it: `(await import(x)).get()`, `const { get } = require(x)`, and nothing
   * at all. Or it is a value that goes around, and what takes something out of that has a hole of its own. A library can run all that it gets. */
  unknownModule(from: Owner, value: ts.Node, why: string): void {
    const goes = this.moduleGoes(value);
    if (goes === "around") this.out.givesModules = true;
    this.unknown(from, { kind: goes === "nowhere" ? "module" : goes === "around" ? "keyed" : "anything" }, why);
  }

  /** Where a module goes as a value. */
  moduleGoes(value: ts.Node, depth = 4): "nowhere" | "around" | "to a library" {
    let e = whole(value);
    if (ts.isAwaitExpression(e.parent)) e = whole(e.parent);
    const p = e.parent;
    if (ts.isExpressionStatement(p)) return "nowhere";
    let given: ts.Node = e; // `run([x])` and `run({ x })` give `x` too
    while (ts.isArrayLiteralExpression(given.parent) || ts.isObjectLiteralElement(given.parent) || ts.isObjectLiteralExpression(given.parent) || ts.isConditionalExpression(given.parent)) given = whole(given.parent);
    const call = given.parent;
    if ((ts.isCallExpression(call) || ts.isNewExpression(call)) && call.expression !== given) {
      // What JavaScript itself gives back is a value like any other.
      const by = this.checker.getResolvedSignature(call)?.declaration;
      return !by || (!this.names.isInside(by) && this.names.module(by.getSourceFile()) !== "js") ? "to a library" : "around";
    }
    if (ts.isPropertyAccessExpression(p) && p.expression === e) return ts.isCallExpression(p.parent) && /^(then|catch|finally)$/.test(p.name.text) ? "around" : "nowhere";
    if (!ts.isVariableDeclaration(p) || p.initializer !== e || !(ts.getCombinedNodeFlags(p) & ts.NodeFlags.Const) || depth === 0) return "around";
    if (ts.isObjectBindingPattern(p.name)) return p.name.elements.every((x) => !x.dotDotDotToken && !(x.propertyName && ts.isComputedPropertyName(x.propertyName))) ? "nowhere" : "around";
    if (!ts.isIdentifier(p.name)) return "around";
    const { text } = p.name;
    const s = this.checker.getSymbolAtLocation(p.name);
    let all: "nowhere" | "around" | "to a library" = ts.getCombinedModifierFlags(p) & ts.ModifierFlags.Export ? "around" : "nowhere";
    const visit = (n: ts.Node): void => {
      if (ts.isIdentifier(n) && n.text === text && n !== p.name) {
        const own = ts.isShorthandPropertyAssignment(n.parent) ? this.checker.getShorthandAssignmentValueSymbol(n.parent) : ts.isExportSpecifier(n.parent) ? s : this.checker.getSymbolAtLocation(n);
        const goes = own === s ? this.moduleGoes(n, depth - 1) : "nowhere";
        if (goes !== "nowhere" && all !== "to a library") all = goes;
      }
      ts.forEachChild(n, visit);
    };
    visit(scopeOf(p));
    return all;
  }

  // ### Plain members and members of a library
  //
  // `x.size` runs nothing if `size` is a number, but a getter can stand there. And `list.push()` runs code of the library, unless a class of the
  // repository replaces `push`. Such a member is only printed if something of the repository stands there.

  /** The name of a member that has none in the reader's lists. */
  memberSlot(d: ts.Declaration): string {
    // Who asks for `get` means one of the repository.
    if (!this.names.isInside(d)) return `${this.names.one(d)}@library`;
    const word = memberName(ts.getNameOfDeclaration(d)) ?? "member";
    return this.names.hasOwn(d) ? this.names.one(d) : `${this.names.one(d)}.${word}@${this.names.place(d)}`;
  }

  /** Who reads, sets or calls such a member, with the first place. Most of them are never printed. */
  private readonly readers = new Map<string, Map<Owner, ts.Node>>();

  /** The code reads, sets or calls this member. */
  member(from: Owner, s: ts.Symbol | undefined, node: ts.Node): void {
    for (const d of s?.declarations ?? []) {
      if (!this.isSilent(d, s)) continue;
      const name = this.memberSlot(d);
      let all = this.readers.get(name);
      if (!all) {
        const mine = new Map<Owner, ts.Node>();
        this.readers.set(name, (all = mine));
        this.out.whenMade(name, () => { for (const [x, n] of mine) this.link(x, "uses", name, n); });
      }
      if (all.has(from)) continue;
      all.set(from, node);
      if (this.out.isMade(name)) this.link(from, "uses", name, node);
    }
  }

  private readonly words = new Map<ts.Type, Map<string, ts.Symbol | undefined>>();

  /** The member of a type by its word: `then`, or `@@iterator` for `[Symbol.iterator]`. */
  byWord(t: ts.Type, word: string): ts.Symbol | undefined {
    if (!word.startsWith("@@")) return this.checker.getPropertyOfType(t, word);
    let all = this.words.get(t);
    if (!all) {
      this.words.set(t, (all = new Map()));
      for (const s of this.checker.getPropertiesOfType(t)) if (s.name.startsWith("__@")) all.set("@@" + s.name.slice(3).replace(/@\d+$/, ""), s);
    }
    return all.get(word);
  }

  /** Whether nothing else says that this member is used. */
  isSilent(d: ts.Declaration, s: ts.Symbol | undefined): boolean {
    if (!(ts.isClassElement(d) || ts.isTypeElement(d) || ts.isObjectLiteralElement(d) || ts.isParameter(d))) return false;
    return this.names.isInside(d) ? s !== undefined && this.isAccessorName(s) && !this.isCode(d, s) : this.names.module(d.getSourceFile()) === "js";
  }

  /** `values` can stand for this member. */
  standsAt(d: ts.Declaration, values: Owner, node: ts.Node): void {
    const name = this.memberSlot(d);
    this.out.stand(name, this.names.inside(d.getSourceFile().fileName));
    // Who calls a method hands over its parameters itself.
    for (const to of values) { this.link([name], "can-be", to, node, true); if (!ts.isMethodDeclaration(node)) this.out.taken.add(to); }
  }

  /** `size`, or `@@unscopables` for `[Symbol.unscopables]`. */
  isAccessorName(s: ts.Symbol): boolean {
    return this.accessors.size > 0 && this.accessors.has(s.name.startsWith("__@") ? "@@" + s.name.slice(3).replace(/@\d+$/, "") : s.name);
  }

  /** The members of a value that are read all at once, as by `{ ...x }`. Only a getter, a setter or a proxy matters. */
  allMembers(from: Owner, t: ts.Type, node: ts.Node): void {
    if (!this.accessors.size || !this.hasAccessor(t)) return;
    for (const s of this.checker.getPropertiesOfType(this.checker.getNonNullableType(t))) {
      if (!this.isAccessorName(s)) continue;
      this.member(from, s, node);
      for (const d of s.declarations ?? []) if (ts.isAccessor(d) && this.names.isInside(d)) this.use(from, d, node);
    }
  }

  /** Whether a getter or the like can stand for a member of this type. */
  hasAccessor(t: ts.Type): boolean {
    if (!this.accessors.size) return false;
    let is = this.plain.get(t);
    if (is === undefined) this.plain.set(t, (is = this.checker.getPropertiesOfType(t).some((s) => this.isAccessorName(s) && s.declarations?.some((d) => this.names.isInside(d)))));
    return is;
  }

  // ### The type of a function
  //
  // `Map<string, () => void>` asks for a function in a place that has no name. So the type has one, for who calls what is there.

  /** The name of the places with this type. A type that is written for one named place is that place. */
  slot(d: ts.SignatureDeclaration): string {
    let up = d.parent;
    while (ts.isParenthesizedTypeNode(up) || ts.isUnionTypeNode(up)) up = up.parent; // `(() => void) | undefined`
    if (ts.isMethodSignature(d) && this.names.hasOwn(d)) return this.names.one(d);
    if (ts.isFunctionTypeNode(d) && (ts.isPropertySignature(up) || ts.isPropertyDeclaration(up) || ts.isVariableDeclaration(up)) && this.names.hasOwn(up) && this.names.of(up).length === 1) return this.names.one(up);
    const own = ts.isFunctionTypeNode(d) && ts.isParameter(up) ? this.parameter(up) : undefined;
    return own ?? `${this.names.one(d)}.type@${this.names.place(d)}`;
  }

  /** A function of type `value` goes where one of type `place` is asked for. */
  standsAs(place: ts.SignatureDeclaration, value: ts.SignatureDeclaration, node: ts.Node): void {
    const name = this.slot(place);
    this.parametersFrom(place, value, node);
    if (ts.isMethodSignature(place)) return; // the member leads on by itself
    const own = this.slot(value);
    const lead = (): void => {
      if (hasCode(value)) for (const to of this.declared(value)) { this.link([name], "can-be", to, node, true); this.out.taken.add(to); }
      if (this.isOwnSlot(own)) this.out.whenPut(own, () => this.link([name], "can-be", this.called(value), node, true));
      else this.link([name], "can-be", own, node, true);
    };
    // Only a place that somebody calls matters.
    if (this.isOwnSlot(name)) this.out.whenMade(name, lead);
    else lead();
  }

  /** Who calls the member of an interface gives its parameters, and the code that stands there gets them. */
  parametersFrom(place: ts.SignatureDeclaration, value: ts.SignatureDeclaration, node: ts.Node): void {
    const gets = this.parametersOf(value);
    for (const [i, p] of this.parametersOf(place).entries()) {
      const [from, to] = [this.parameterName(gets[i]), this.parameterName(p)];
      if (from !== undefined && to !== undefined && from !== to) this.out.whenMade(to, () => { this.parameter(gets[i]); this.link([from], "can-be", to, node, true); });
    }
  }

  private isOwnSlot(name: string): boolean { return name.includes(".type@"); }

  /** The code calls what is in a place with this type. */
  called(d: ts.SignatureDeclaration): string {
    const name = this.slot(d);
    const file = this.names.inside(d.getSourceFile().fileName);
    if (file !== undefined && this.isOwnSlot(name)) this.out.make(name, file);
    return name;
  }

  /** An `any` goes into these places, and a function can be called there. */
  vaguePlaces(places: readonly ts.Declaration[], node: ts.Node): void {
    for (const d of places) if (this.names.isInside(d)) this.unknown(this.names.of(d), { kind: "value" }, `${this.at(node)} puts a value whose type is any where a function is asked for`);
  }

  /** An `any` goes where this type is asked for. */
  vagueSlot(d: ts.SignatureDeclaration, why: string): void {
    const name = this.slot(d);
    const open = (): void => this.unknown([name], { kind: "value" }, why);
    if (this.isOwnSlot(name)) this.out.whenMade(name, open);
    else open();
  }

  /** The functions that an expression can be. If that is not plain, it is a value of its own. */
  functions(value: ts.Expression, depth = 8): Owner {
    const e = bare(value);
    // `f(...all)`: what comes in as the parameter `all` goes on to `f`.
    const list = ts.isSpreadElement(e) ? this.meaning(bare(e.expression)).symbol?.declarations?.find(ts.isParameter) : undefined;
    if (list && this.isNamedFunction(list.parent)) return [this.value(e), ...this.names.of(list)];
    if (isBody(e)) return this.names.isNamed(e) ? this.names.of(e) : [this.value(e)];
    if (depth > 0) {
      const parts = ts.isConditionalExpression(e) ? [e.whenTrue, e.whenFalse] : ts.isBinaryExpression(e) ? results(e) : [];
      const each = parts.filter((x) => this.isAny(this.checker.getTypeAtLocation(x)) || this.isCallable(x)).flatMap((x) => this.functions(x, depth - 1));
      if (each.length) return [...new Set(each)];
      const of = this.code(this.named(e));
      // A member of an object without a name can also be what somebody else put there.
      const more = of.some((d) => this.unnamed(d) && !ts.isFunctionDeclaration(d) && !ts.isClassLike(d)) ? [this.value(e)] : [];
      if (of.length) return [...new Set([...of.flatMap((d) => this.declared(d)), ...more])];
      // `useCallback(f, [])` gives back what it got, as far as anybody can see.
      const same = ts.isCallExpression(e) ? this.sameAs(e).flatMap((x) => this.functions(x, depth - 1)) : [];
      if (same.length) return [...new Set([this.value(e), ...same])];
      const local = ts.isIdentifier(e) ? this.meaning(e).symbol?.declarations?.map((d) => this.local(d, depth)) : undefined;
      if (local?.length && local.every((x) => x !== undefined) && (local.flat().length || depth < 8)) return [...new Set(local.flat())];
    }
    return [this.value(e)];
  }

  /** The arguments of a call of a library that have the type of its result. */
  private sameAs(call: ts.CallExpression): ts.Expression[] {
    const d = this.checker.getResolvedSignature(call)?.declaration;
    const f = bare(call.expression);
    if (!d || this.names.isInside(d) || (ts.isPropertyAccessExpression(f) && /^(bind|call|apply)$/.test(f.name.text))) return [];
    const t = this.checker.getTypeAtLocation(call);
    return call.arguments.filter((a) => {
      const own = this.checker.getTypeAtLocation(a);
      return !this.isAny(own) && this.callable(own) && this.checker.isTypeAssignableTo(own, t) && this.checker.isTypeAssignableTo(t, own);
    });
  }

  /** What is put into a variable of a function, if each place says it plainly. */
  stored(d: ts.VariableDeclaration): ts.Expression[] | undefined {
    if (!this.kept.has(d)) this.kept.set(d, this.findStored(d));
    return this.kept.get(d);
  }
  private readonly kept = new Map<ts.VariableDeclaration, ts.Expression[] | undefined>();

  private findStored(d: ts.VariableDeclaration): ts.Expression[] | undefined {
    if (!ts.isIdentifier(d.name) || ts.isForOfStatement(d.parent.parent) || ts.isForInStatement(d.parent.parent)) return undefined;
    const all = d.initializer ? [d.initializer] : [];
    if (ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) return all;
    const s = this.checker.getSymbolAtLocation(d.name);
    const { text } = d.name;
    let plain = true;
    const visit = (n: ts.Node): void => {
      // In `({ f } = x)` the checker gives the property, so the name has to do.
      if (ts.isShorthandPropertyAssignment(n) && n.name.text === text) plain = false;
      if (ts.isIdentifier(n) && n.text === text && n !== d.name && this.checker.getSymbolAtLocation(n) === s) {
        const p = whole(n).parent;
        if (isStore(p) && bare(p.left) === n) all.push(p.right);
        else if (ts.isArrayLiteralExpression(p) || ts.isPropertyAssignment(p) || ts.isSpreadElement(p) || ts.isForOfStatement(p) || ts.isForInStatement(p) || (ts.isBinaryExpression(p) && bare(p.left) === n)) plain = false;
      }
      ts.forEachChild(n, visit);
    };
    visit(scopeOf(d));
    return plain && all.length ? all : undefined;
  }

  /** The functions that a variable or a parameter without a name of its own can be, if its declaration says it. */
  private local(d: ts.Declaration, depth: number): Owner | undefined {
    if (ts.isParameter(d) && ts.isIdentifier(d.name)) {
      // Nobody follows what a function without a name gets.
      return this.isNamedFunction(d.parent) ? this.slotOf(d) : undefined;
    }
    if (ts.isVariableDeclaration(d)) {
      if (this.following.has(d)) return []; // `f = f ?? g`
      this.following.add(d);
      const all = this.stored(d)?.flatMap((x) => (this.isAny(this.checker.getTypeAtLocation(x)) || this.isCallable(x) ? this.functions(x, depth - 1) : []));
      this.following.delete(d);
      return all;
    }
    if (!ts.isBindingElement(d) || d.dotDotDotToken || !ts.isObjectBindingPattern(d.parent)) return undefined;
    // `{ onClose }` is that property, whatever it is taken from.
    const root = rootOf(d);
    if (ts.isVariableDeclaration(root) && !(ts.getCombinedNodeFlags(root) & ts.NodeFlags.Const)) return undefined;
    const name = memberName(d.propertyName ?? d.name);
    const s = name === undefined ? undefined : this.checker.getPropertyOfType(this.checker.getNonNullableType(this.checker.getTypeAtLocation(d.parent)), name);
    const at = this.code(s && this.behind(s)).flatMap((x) => this.declared(x));
    return at.length ? [...at, ...(d.initializer ? this.functions(d.initializer, depth - 1) : [])] : undefined;
  }

  /** The innermost function that has this declaration in it. */
  private around(d: ts.Node): Owner {
    for (let up = d.parent; !ts.isSourceFile(up); up = up.parent) {
      if (!isBody(up)) continue;
      return this.names.isNamed(up) ? this.names.of(up) : [this.value(up)];
    }
    return this.names.of(d);
  }

  /** The value that is read now takes a variable from the code around it. What that holds has to be found from here. Only a variable
   * that plainly holds a function leads to that function. In any other case the function around it can have the answer. */
  captured(id: ts.Identifier, symbol: ts.Symbol, from: Owner): void {
    const root = this.reading;
    if (!root) return;
    for (const d of symbol.declarations ?? []) {
      if (!(ts.isVariableDeclaration(d) || ts.isBindingElement(d) || ts.isParameter(d)) || within(d, root)) continue;
      const go = (to: Owner): void => { for (const x of to) this.link(from, "uses", x, id); };
      if (this.names.hasOwn(d)) {
        // The name leads to it. The code around the value can have put more into it.
        let scope = root;
        while (!ts.isSourceFile(scope) && this.names.of(scope.parent) === this.names.of(root)) scope = scope.parent;
        if (this.leaves(symbol, id.text, scope)) go(this.names.of(root));
        continue;
      }
      const t = this.checker.getTypeAtLocation(id);
      if (!this.holdsCode(t)) continue;
      const first = rootOf(d);
      const calls = !this.isAny(t) && this.callable(t);
      if (calls) {
        const made = ts.isVariableDeclaration(first) ? first.initializer : undefined;
        // `const [state, setState] = useState(0)`: a library made it, and got no code for it.
        const by = made && bare(made);
        if (d !== first && by && ts.isCallExpression(by) && this.isOfLibrary(t) && !by.arguments.some((a) => this.holdsCode(this.checker.getTypeAtLocation(a)))) continue;
        const to = this.local(d, 8);
        if (to) go(to);
        if (to && d !== first && made) go(this.functions(made));
        if (to) continue;
      } else if (this.isNamedAccess(id) && !this.leaves(symbol, id.text, scopeOf(d))) continue;
      // Who gives a parameter names what is in it, if that is no function. A member without a name of its own counts as the function.
      const { flags } = this.checker.getNonNullableType(t);
      const isRest = ts.isParameter(first) && first.dotDotDotToken !== undefined;
      if (ts.isParameter(first) && !calls && !isRest && flags & ts.TypeFlags.Object && !this.isAny(t) && !(t.flags & ts.TypeFlags.Unknown) && !this.hasUnnamed(t) && !this.leaves(symbol, id.text, scopeOf(d))) continue;
      go(this.around(d));
      if (ts.isParameter(first)) go(this.givenBy(first) ?? this.names.of(d));
    }
  }

  /** What gives a parameter to `[a, b].map((f) => …)`: all that is in the call of the library, and nothing else. */
  private givenBy(p: ts.ParameterDeclaration): Owner | undefined {
    const f = whole(p.parent);
    if (!isFunctionValue(p.parent) || this.names.isNamed(p.parent) || !ts.isCallExpression(f.parent) || f.parent.expression === f) return undefined;
    const d = this.checker.getResolvedSignature(f.parent)?.declaration;
    return d && !this.names.isInside(d) ? [this.value(f.parent)] : undefined;
  }

  /** `x.y.get()`, where something of the repository declares `get` or `y`, or where `x.y` is plain data. */
  private isNamedAccess(id: ts.Identifier): boolean {
    let e: ts.Node = whole(id);
    while (ts.isPropertyAccessExpression(e.parent) && e.parent.expression === e) {
      const s = this.checker.getSymbolAtLocation(e.parent.name);
      if (this.code(s).some((d) => this.names.isInside(d))) return true;
      e = whole(e.parent);
      if (!this.holdsCode(this.checker.getTypeAtLocation(e))) return true;
      if (s?.declarations?.some((d) => !this.names.isInside(d))) return false;
    }
    return false;
  }

  /** Whether this object goes somewhere under another type, as in `Object.assign(x, { get })` or `const y: Other = x`. What is put into it
   * there has the name of the other type. */
  private leaves(s: ts.Symbol, text: string, scope: ts.Node): boolean {
    let known = this.leaving.get(scope);
    if (!known) this.leaving.set(scope, (known = new Map()));
    let is = known.get(s);
    if (is === undefined) known.set(s, (is = this.leavesIn(s, text, scope)));
    return is;
  }

  private leavesIn(s: ts.Symbol, text: string, scope: ts.Node): boolean {
    const visit = (n: ts.Node): boolean =>
      (ts.isIdentifier(n) && n.text === text && !ts.isImportSpecifier(n.parent) && this.meaning(n).symbol === s && this.goesAs(n)) || (ts.forEachChild(n, visit) ?? false);
    return visit(scope);
  }

  /** Whether this object, or one inside of it, gets another type here. */
  private goesAs(id: ts.Identifier): boolean {
    let e: ts.Expression = id;
    while (ts.isPropertyAccessExpression(e.parent) && e.parent.expression === e) e = e.parent;
    if (ts.isElementAccessExpression(e.parent) && e.parent.expression === e) return isAssignment(whole(e.parent).parent) && (whole(e.parent).parent as ts.BinaryExpression).left === whole(e.parent);
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(e));
    if (!this.isAny(t) && (this.callable(t) || !this.holdsCode(t))) return false;
    const other = (x: ts.Type | undefined): boolean => x !== undefined && this.checker.getNonNullableType(x) !== t;
    if (whole(e) !== e && other(this.checker.getTypeAtLocation(whole(e)))) return true;
    const p = whole(e).parent;
    if ((ts.isCallExpression(p) || ts.isNewExpression(p)) && p.expression !== whole(e)) {
      const f = this.checker.getResolvedSignature(p)?.declaration;
      if (!f || ts.isJSDocSignature(f) || !this.names.isInside(f)) return true;
      const last = f.parameters.length - 1;
      const to = f.parameters[Math.min(p.arguments?.findIndex((x) => x === whole(e)) ?? last, last)];
      return to === undefined || other(this.checker.getTypeAtLocation(to));
    }
    return ts.isExpression(whole(e)) && other(this.checker.getContextualType(whole(e) as ts.Expression));
  }

  /** `() => this.go()` has the `this` of the function around it. If that is no method, who calls it says what `this` is. */
  capturedThis(node: ts.Node, from: Owner): void {
    let f: ts.Node = node;
    while (!ts.isSourceFile(f) && (!ts.isFunctionLike(f) || ts.isArrowFunction(f)) && !ts.isClassLike(f)) f = f.parent;
    if (this.reading && !within(f, this.reading) && thisOf(f)) this.fromAround(from, node);
  }

  /** Whether no function inside of the value that is read now has these `arguments`. */
  isAroundArrow(n: ts.Node): boolean {
    if (!this.reading) return false;
    for (let up = n; ; up = up.parent) {
      if (ts.isFunctionLike(up) && !ts.isArrowFunction(up)) return false;
      if (up === this.reading) return true;
      if (ts.isSourceFile(up)) return false;
    }
  }

  isUnknown(t: ts.Type): boolean { return this.isAny(t) || (t.flags & ts.TypeFlags.Unknown) !== 0; }

  /** The code around the value that is read now has this in hand, and nothing says what it is. */
  fromAround(from: Owner, node: ts.Node): void {
    if (this.reading) for (const to of this.names.of(this.reading)) this.link(from, "uses", to, node);
  }

  /** Whether all calls of this type run code of a library. */
  private isOfLibrary(t: ts.Type): boolean {
    const x = this.checker.getNonNullableType(t);
    const parts = x.isUnionOrIntersection() ? x.types : [x];
    return parts.every((p) => !isFunctionType(p) && [...p.getCallSignatures(), ...p.getConstructSignatures()].every(({ declaration: d }) => d !== undefined && !this.names.isInside(d)));
  }

  /** The member of a type that has the name of `s`, also if that is a symbol. */
  sameMember(t: ts.Type, s: ts.Symbol): ts.Symbol | undefined {
    return s.name.startsWith("__@") ? this.checker.getPropertiesOfType(t).find((x) => x.escapedName === s.escapedName) : this.checker.getPropertyOfType(t, s.name);
  }

  /** What a list, a `Set` or the like has in it. */
  elementOf(t: ts.Type): ts.Type | undefined {
    const x = this.checker.getNonNullableType(t);
    return this.checker.getIndexTypeOfType(x, ts.IndexKind.Number) ?? this.typeArguments(x)[0];
  }

  /** `Own` of `Promise<Own>`. Only such a type can be asked for them. */
  typeArguments(t: ts.Type): readonly ts.Type[] {
    return t.flags & ts.TypeFlags.Object && (t as ts.ObjectType).objectFlags & ts.ObjectFlags.Reference ? this.checker.getTypeArguments(t as ts.TypeReference) : [];
  }

  /** Whether a function without a name of its own is a member of this type. */
  private hasUnnamed(t: ts.Type): boolean {
    return this.checker.getPropertiesOfType(this.checker.getNonNullableType(t)).some((s) => s.declarations?.some((d) => this.names.isInside(d) && !this.names.hasOwn(d) && this.isCode(d, s)));
  }

  /** Whether something in this list can be a function, or have one. */
  canHoldCode(list: ts.Expression): boolean { return this.holdsCode(this.checker.getTypeAtLocation(list)); }

  /** Whether a value of this type can have code in it. Only plain data has none. */
  holdsCode(t: ts.Type): boolean {
    const known = this.holding.get(t);
    if (known !== undefined) return known;
    const seen = new Set<ts.Type>();
    const visit = (x: ts.Type): boolean => {
      if (seen.has(x)) return false;
      seen.add(x);
      if (seen.size > 200 || x.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.Instantiable | ts.TypeFlags.NonPrimitive)) return true;
      if (x.isUnionOrIntersection()) return x.types.some(visit);
      if (!(x.flags & ts.TypeFlags.Object)) return false;
      if (x.getCallSignatures().length + x.getConstructSignatures().length > 0 || isFunctionType(x)) return true;
      if (this.typeArguments(x).some(visit)) return true;
      if (x.symbol && x.symbol.flags & (ts.SymbolFlags.Class | ts.SymbolFlags.Interface) && x.symbol.declarations?.some((d) => !this.names.isInside(d))) return /^(IArguments|Object)$/.test(x.symbol.name);
      return this.checker.getIndexInfosOfType(x).some((i) => visit(i.type)) || this.checker.getPropertiesOfType(x).some((s) => visit(this.checker.getTypeOfSymbol(s)));
    };
    // Without null, `unknown` is an object that has nothing.
    const is = visit(t);
    this.holding.set(t, is);
    return is;
  }

  /** The function that a name stands for, and not one inside of it. */
  isNamedFunction(f: ts.Node): boolean {
    if (ts.isConstructorDeclaration(f)) return this.names.hasOwn(f.parent) || this.names.isHeld(f.parent);
    if (ts.isMethodDeclaration(f) || ts.isAccessor(f) || ts.isFunctionDeclaration(f)) return this.names.hasOwn(f);
    return isFunctionValue(f) && this.names.isHeld(f);
  }

  // ### Files

  /** A file of the repository that Git ignores was built. Its code is in another file, unless a generator made it. */
  noteBuilt(name: string, d: ts.Declaration, last: string): void {
    const sf = d.getSourceFile();
    const file = this.names.inside(sf.fileName);
    if (file === undefined || this.repository.files.has(file) || this.built.has(name) || /^\s*\/\/ @generated/.test(sf.text)) return;
    let dir = path.dirname(sf.fileName);
    while (dir.length > this.repository.root.length + 1 && !ts.sys.fileExists(dir + "/package.json")) dir = path.dirname(dir);
    this.built.set(name, { name, last, dir: this.names.inside(dir + "/") ?? "", at: this.at(d) });
  }
}

/** The variable or the parameter that a pattern such as `{ get }` takes a name from. */
function rootOf(d: ts.Node): ts.Node {
  while (ts.isBindingElement(d) || ts.isObjectBindingPattern(d) || ts.isArrayBindingPattern(d)) d = d.parent;
  return d;
}

/** The type `Function` says that it can be called, and not how. */
export const isFunctionType = (t: ts.Type): boolean =>
  t.symbol?.name === "Function" && (t.symbol.flags & ts.SymbolFlags.Interface) !== 0 && (t.symbol.declarations?.every((d) => /\/lib\.[\w.]*d\.ts$/.test(d.getSourceFile().fileName)) ?? false);

/** `super.get`, `new Own().get`, and `this.get` in a class: the value is known, or it is a class below this one. */
function isExact(name: ts.Node): boolean {
  let e: ts.Expression | undefined = ts.isPropertyAccessExpression(name.parent) && name.parent.name === name ? name.parent.expression : undefined;
  while (e && (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e))) e = e.expression; // a cast says something else
  if (e?.kind === ts.SyntaxKind.SuperKeyword || (e && ts.isNewExpression(e))) return true;
  if (e?.kind !== ts.SyntaxKind.ThisKeyword) return false;
  let up: ts.Node = e;
  while (!ts.isSourceFile(up) && (!ts.isFunctionLike(up) || ts.isArrowFunction(up)) && !ts.isPropertyDeclaration(up)) up = up.parent;
  return ts.isClassLike(up.parent) && !(ts.isFunctionLike(up) && up.parameters.some((p) => ts.isIdentifier(p.name) && p.name.text === "this"));
}

/** The parameter `this` of a function, which only says its type. */
export const thisOf = (f: ts.Node): ts.ParameterDeclaration | undefined =>
  (ts.isFunctionLike(f) ? f.parameters.find((p) => ts.isIdentifier(p.name) && p.name.text === "this") : undefined);

/** The function that a variable is in, or the file. */
function scopeOf(d: ts.Node): ts.Node {
  while (!ts.isSourceFile(d) && !ts.isFunctionLike(d)) d = d.parent;
  return d;
}

const within = (n: ts.Node, root: ts.Node): boolean => n.getSourceFile() === root.getSourceFile() && n.pos >= root.pos && n.end <= root.end;

/** What `a || b`, `a && b`, `a = b` or `a, b` gives. */
function results(e: ts.BinaryExpression): ts.Expression[] {
  switch (e.operatorToken.kind) {
    case ts.SyntaxKind.BarBarToken: case ts.SyntaxKind.QuestionQuestionToken: return [e.left, e.right];
    case ts.SyntaxKind.AmpersandAmpersandToken: case ts.SyntaxKind.EqualsToken: case ts.SyntaxKind.CommaToken: return [e.right];
    default: return [];
  }
}
