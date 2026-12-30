// Where a value lands: an argument, a variable, a field, a result. There the type of the value meets the type that is asked for, and what the one
// has can stand for what the other declares. The type checker compares the two member by member, and this does the same with its answers.
//
//     function g(x: { f(): void }) { x.f() }      g(new S())      // `f` of the type without a name can be `S.f`
//     const all = new Map<string, () => void>()   all.set("a", f) // what stands in `all` can be `f`
import ts from "typescript";
import { bare, isAssignment, isFunctionValue, memberName, whole } from "./names.js";
import type { Owner, Program } from "./program.js";

/** How far down two types are compared. What is deeper has a name by itself in most cases. */
const depthOfTypes = 6;

const isNothing = (t: ts.Type): boolean => (t.flags & (ts.TypeFlags.Never | ts.TypeFlags.Undefined | ts.TypeFlags.Null | ts.TypeFlags.Void)) !== 0;

/** The last function of a chain of casts: `x` of `x as unknown as Dog`. */
const isCast = (n: ts.Node): n is ts.AsExpression | ts.TypeAssertion | ts.SatisfiesExpression => ts.isAsExpression(n) || ts.isTypeAssertionExpression(n) || ts.isSatisfiesExpression(n);

export class Flow {
  private readonly seen = new Map<ts.Type, Set<ts.Type>>();
  private readonly vague = new Set<ts.Type>();
  private readonly checker: ts.TypeChecker;

  /** `isLibrary` says whether a value of type `any` is code of a package without types. */
  constructor(private readonly p: Program, private readonly isLibrary: (e: ts.Expression) => boolean) {
    this.checker = p.checker;
  }

  /** What this node puts somewhere. */
  read(n: ts.Node): void {
    if (ts.isCallExpression(n) || ts.isNewExpression(n)) return this.call(n);
    if (ts.isTaggedTemplateExpression(n)) return ts.isTemplateExpression(n.template) ? n.template.templateSpans.forEach((s) => this.put(s.expression)) : undefined;
    if (isCast(n)) return this.put(n.expression, this.checker.getTypeAtLocation(n));
    if (ts.isVariableDeclaration(n) || ts.isParameter(n) || ts.isPropertyDeclaration(n)) return n.initializer && this.put(n.initializer, this.checker.getTypeAtLocation(n.name));
    if (ts.isBindingElement(n)) return n.initializer && this.put(n.initializer, this.checker.getTypeAtLocation(n.name));
    if (ts.isPropertyAssignment(n)) return this.put(n.initializer);
    if (ts.isShorthandPropertyAssignment(n)) return this.shorthand(n);
    if (ts.isArrayLiteralExpression(n)) return this.list(n);
    if (ts.isConditionalExpression(n)) return this.join(n, [n.whenTrue, n.whenFalse]);
    if (ts.isBinaryExpression(n)) return this.binary(n);
    if (ts.isReturnStatement(n)) return n.expression && this.result(n.expression, n);
    if (ts.isArrowFunction(n)) { if (!ts.isBlock(n.body)) this.result(n.body, n.body); return; }
    if (ts.isYieldExpression(n)) return n.expression && this.put(n.expression);
    if (ts.isJsxExpression(n)) return n.expression && this.put(n.expression);
    if (ts.isJsxSpreadAttribute(n)) return this.put(n.expression, this.checker.getContextualType(n.parent));
    if (ts.isExportAssignment(n)) return this.put(n.expression);
    if (ts.isClassLike(n)) return this.heritage(n);
    if (ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)) return this.overloads(n);
    if (ts.isForOfStatement(n) && !ts.isVariableDeclarationList(n.initializer)) this.pattern(n.initializer, this.element(this.checker.getTypeAtLocation(n.expression)), n);
  }

  /** The value of an expression goes where `to` is asked for, or where the checker says what is. */
  private put(value: ts.Expression, to?: ts.Type): void {
    const e = bare(value);
    const want = to ?? this.checker.getContextualType(whole(value) as ts.Expression);
    if (!want) return;
    const t = this.checker.getTypeAtLocation(e);
    if (this.p.isUnknown(t) && this.saysNothing(e)) return;
    this.relate(t, want, value);
  }

  /** An `any` in which no function of the repository can be. */
  private saysNothing(e: ts.Expression): boolean {
    if (this.isLibrary(e) || e.kind === ts.SyntaxKind.NullKeyword) return true;
    const f = ts.isCallExpression(e) ? bare(e.expression) : undefined;
    return f !== undefined && ts.isPropertyAccessExpression(f) && f.name.text === "parse" && ts.isIdentifier(f.expression) && f.expression.text === "JSON" && (e as ts.CallExpression).arguments.length === 1;
  }

  private call(n: ts.CallExpression | ts.NewExpression): void {
    const all = n.arguments ?? [];
    if (!all.length) return;
    const d = this.checker.getResolvedSignature(n)?.declaration;
    const parameters = d && !ts.isJSDocSignature(d) && this.p.names.isInside(d) ? this.p.parametersOf(d) : [];
    const spread = all.findIndex(ts.isSpreadElement);
    for (const [i, a] of all.entries()) {
      if (ts.isSpreadElement(a)) {
        const s = this.checker.getTypeAtLocation(a.expression);
        for (const p of parameters.slice(i)) this.relate(this.element(s), p.dotDotDotToken ? this.element(this.checker.getTypeAtLocation(p)) : this.checker.getTypeAtLocation(p), a);
        continue;
      }
      this.put(a);
      // Inside of the function a type parameter says only what it has to be.
      const p = spread >= 0 && spread < i ? undefined : (parameters[i] ?? parameters.findLast((x) => x.dotDotDotToken !== undefined));
      if (!p) continue;
      const own = this.checker.getTypeAtLocation(p);
      const to = p.dotDotDotToken ? this.element(own) : own;
      if (to) this.put(a, to);
    }
  }

  private shorthand(n: ts.ShorthandPropertyAssignment): void {
    const s = this.checker.getShorthandAssignmentValueSymbol(n);
    const want = this.checker.getContextualType(n.name);
    if (s && want) this.relate(this.checker.getTypeOfSymbolAtLocation(s, n.name), want, n);
  }

  /** `[f, g]` has the type of `f` alone if `g` has the same one, so what is in the list can be each of them. */
  private list(n: ts.ArrayLiteralExpression): void {
    if (isAssignment(n.parent) && n.parent.left === n) return;
    // With a type from outside, each value meets that one, and nobody sees the type of the list itself.
    const own = this.checker.getContextualType(whole(n) as ts.Expression) ? undefined : this.element(this.checker.getTypeAtLocation(n));
    for (const e of n.elements) {
      if (ts.isSpreadElement(e)) { this.relate(this.element(this.checker.getTypeAtLocation(e.expression)), own ?? this.element(this.checker.getContextualType(whole(n) as ts.Expression)!), e); continue; }
      this.put(e);
      if (own) this.put(e, own);
    }
  }

  private join(n: ts.Expression, parts: readonly ts.Expression[]): void {
    const own = this.checker.getContextualType(whole(n) as ts.Expression) ? undefined : this.checker.getTypeAtLocation(n);
    for (const e of parts) this.put(e, own);
  }

  private binary(n: ts.BinaryExpression): void {
    switch (n.operatorToken.kind) {
      case ts.SyntaxKind.BarBarToken: case ts.SyntaxKind.QuestionQuestionToken: return this.join(n, [n.left, n.right]);
      case ts.SyntaxKind.EqualsToken: case ts.SyntaxKind.BarBarEqualsToken: case ts.SyntaxKind.QuestionQuestionEqualsToken: case ts.SyntaxKind.AmpersandAmpersandEqualsToken: {
        const left = bare(n.left);
        if (ts.isArrayLiteralExpression(left) || ts.isObjectLiteralExpression(left)) return this.pattern(left, this.checker.getTypeAtLocation(n.right), n);
        return this.put(n.right, this.checker.getTypeAtLocation(left));
      }
    }
  }

  /** `[a, { b: c.d }] = value` */
  private pattern(to: ts.Expression, t: ts.Type | undefined, node: ts.Node): void {
    const e = bare(to);
    if (!t) return;
    if (isAssignment(e)) {
      this.put(e.right, this.checker.getTypeAtLocation(e.left));
      return this.pattern(e.left, t, node);
    }
    if (ts.isArrayLiteralExpression(e)) {
      for (const x of e.elements) if (!ts.isOmittedExpression(x)) this.pattern(ts.isSpreadElement(x) ? x.expression : x, ts.isSpreadElement(x) ? t : this.element(t), node);
    } else if (ts.isObjectLiteralExpression(e)) {
      for (const m of e.properties) {
        const name = memberName(m.name);
        const s = name === undefined ? undefined : this.checker.getPropertyOfType(this.checker.getNonNullableType(t), name);
        if (!s) continue;
        const has = this.checker.getTypeOfSymbol(s);
        if (ts.isPropertyAssignment(m)) this.pattern(m.initializer, has, node);
        else if (ts.isShorthandPropertyAssignment(m)) {
          const v = this.checker.getShorthandAssignmentValueSymbol(m);
          if (v) this.relate(has, this.checker.getTypeOfSymbol(v), node);
        }
      }
    } else this.relate(t, this.checker.getTypeAtLocation(e), node);
  }

  private result(e: ts.Expression, at: ts.Node): void {
    this.put(e);
    let f = at.parent;
    while (!ts.isFunctionLike(f)) { if (ts.isSourceFile(f) || ts.isClassStaticBlockDeclaration(f)) return; f = f.parent; }
    // Without a type of its own, a function that gives `f` or `g` has the type of one of them.
    if (f.type) return;
    const s = this.checker.getSignatureFromDeclaration(f);
    if (!s) return;
    const gives = this.checker.getReturnTypeOfSignature(s);
    this.put(e, gives);
    for (const x of this.p.typeArguments(gives)) if (gives.symbol?.name === "Promise") this.put(e, x);
  }

  /** A class stands for what it implements, and for the class above it. */
  private heritage(n: ts.ClassLikeDeclaration): void {
    const own = this.checker.getTypeAtLocation(n);
    const made = n.name ? this.checker.getDeclaredTypeOfSymbol(this.checker.getSymbolAtLocation(n.name)!) : own.getConstructSignatures()[0]?.getReturnType();
    if (made) for (const c of n.heritageClauses ?? []) for (const t of c.types) if (c.token === ts.SyntaxKind.ImplementsKeyword) this.relate(made, this.checker.getTypeAtLocation(t), t);
  }

  /** A function that is declared more than once: who calls it sees one of its types, and the code has another one. */
  private overloads(n: ts.FunctionDeclaration | ts.MethodDeclaration): void {
    if (!n.body || !n.name) return;
    const others = this.checker.getSymbolAtLocation(n.name)?.declarations?.filter((d): d is typeof n => d !== n && d.kind === n.kind && !(d as typeof n).body) ?? [];
    const own = others.length ? this.checker.getSignatureFromDeclaration(n) : undefined;
    for (const d of others) {
      const s = this.checker.getSignatureFromDeclaration(d);
      if (own && s) this.signatures(own, s, d, depthOfTypes);
    }
  }

  // ### Two types

  /** What a list, a `Set` or the like has in it. */
  private element(t: ts.Type): ts.Type | undefined {
    const x = this.checker.getNonNullableType(t);
    return this.checker.getIndexTypeOfType(x, ts.IndexKind.Number) ?? this.p.typeArguments(x)[0];
  }

  /** A value of type `from` goes where `to` is asked for. */
  relate(from: ts.Type | undefined, to: ts.Type | undefined, node: ts.Node, depth = depthOfTypes): void {
    if (!from || !to || from === to || depth === 0 || isNothing(from) || isNothing(to)) return;
    let known = this.seen.get(from);
    if (!known) this.seen.set(from, (known = new Set()));
    if (known.has(to)) return;
    known.add(to);
    const t = this.checker.getNonNullableType(to);
    if (this.p.isUnknown(t) || !this.p.holdsCode(t)) return;
    const s = this.checker.getNonNullableType(from);
    if (this.p.isUnknown(s)) return this.anything(t, node, 3);
    if (!this.p.holdsCode(s)) return;
    if (s.isUnion()) {
      // A cast to one part of a union, or a check, takes that part.
      const fit = s.types.filter((x) => this.checker.isTypeAssignableTo(x, t));
      return (fit.length ? fit : s.types).forEach((x) => this.relate(x, t, node, depth));
    }
    if (t.isUnion()) {
      const fit = t.types.filter((x) => this.checker.isTypeAssignableTo(s, x));
      return (fit.length ? fit : t.types).forEach((x) => this.relate(s, x, node, depth));
    }
    const of = (x: ts.Type): ts.Type | undefined => (x.flags & ts.TypeFlags.Instantiable ? this.checker.getBaseConstraintOfType(x) : x);
    const a = of(s);
    const b = of(t);
    if (!a || !b) return;
    if (a !== s || b !== t) return this.relate(a, b, node, depth);
    this.objects(s, t, node, depth);
  }

  private objects(s: ts.Type, t: ts.Type, node: ts.Node, depth: number): void {
    const parts = this.p.typeArguments(s);
    const wants = this.p.typeArguments(t);
    const outside = (x: ts.Type): boolean => !x.isIntersection() && (x.symbol?.declarations?.every((d) => !this.p.names.isInside(d)) ?? false);
    if (parts.length && parts.length === wants.length && ((s as ts.TypeReference).target === (t as ts.TypeReference).target || (outside(s) && outside(t)))) {
      parts.forEach((x, i) => this.relate(x, wants[i], node, depth - 1));
      return;
    }
    // Two types of a library: only what the repository puts into them matters.
    if (outside(s) && outside(t) && !t.getCallSignatures().length) {
      const [x, y] = [this.element(s), this.element(t)];
      return this.relate(x, y, node, depth - 1);
    }
    for (const [kind, all] of [[ts.SignatureKind.Call, t.getCallSignatures()], [ts.SignatureKind.Construct, t.getConstructSignatures()]] as const) {
      for (const y of all) for (const x of this.checker.getSignaturesOfType(s, kind)) this.signatures(x, y, node, depth);
    }
    for (const want of this.checker.getPropertiesOfType(t)) {
      const has = this.checker.getPropertyOfType(s, want.name);
      if (has) this.member(has, want, node, depth);
    }
    for (const kind of [ts.IndexKind.String, ts.IndexKind.Number]) {
      const slot = this.checker.getIndexTypeOfType(t, kind);
      if (!slot || !this.p.holdsCode(slot)) continue;
      const own = this.checker.getIndexTypeOfType(s, kind);
      if (own) this.relate(own, slot, node, depth - 1);
      else if (!outside(s)) for (const m of this.checker.getPropertiesOfType(s)) this.relate(this.checker.getTypeOfSymbol(m), slot, node, depth - 1);
      else for (const x of parts) this.relate(x, slot, node, depth - 1);
    }
  }

  private member(has: ts.Symbol, want: ts.Symbol, node: ts.Node, depth: number): void {
    if (has === want) return;
    const { p } = this;
    const isOutside = (x: ts.Symbol): boolean => x.declarations?.every((d) => !p.names.isInside(d)) ?? false;
    if (isOutside(has) && isOutside(want)) return;
    const values = (has.declarations ?? []).filter((d) => p.names.isInside(d) && !want.declarations?.includes(d) && p.isCode(d, has));
    for (const d of want.declarations ?? []) {
      if (!values.length || !p.names.isInside(d) || !p.isCode(d, want)) continue;
      for (const v of values) {
        // The code of `Own.get` is not that of `Base.get`. Who calls `get` where an `Own` is asked for can run each of them.
        if (ts.isClassLike(d.parent) && hasOwnCode(d) && p.names.hasOwn(d) && p.names.hasOwn(v)) for (const a of p.names.of(d)) for (const b of p.names.of(v)) p.out.standsBeside(a, b);
        else this.stands(d, this.held(v), v);
      }
    }
    this.relate(this.checker.getTypeOfSymbol(has), this.checker.getTypeOfSymbol(want), node, depth - 1);
  }

  /** The code that a member has. */
  private held(d: ts.Declaration): Owner {
    return ts.isPropertyAssignment(d) ? this.p.functions(d.initializer) : ts.isShorthandPropertyAssignment(d) ? this.p.functions(d.name) : this.p.declared(d);
  }

  private stands(place: ts.Declaration, values: Owner, node: ts.Node): void {
    this.p.canBe(place, values, node, true);
    // Who calls a method of an interface gives its parameters there, and those are followed.
    if (!ts.isMethodDeclaration(node)) for (const v of values) this.p.out.taken.add(v);
  }

  /** A function goes where a function is asked for. What the one gives and gets, the other one gives and gets too. */
  private signatures(from: ts.Signature, to: ts.Signature, node: ts.Node, depth: number): void {
    const [s, t] = [from.declaration, to.declaration];
    if (s && t && s !== t && !ts.isJSDocSignature(s) && !ts.isJSDocSignature(t) && this.p.names.isInside(s) && this.p.names.isInside(t)) this.p.standsAs(t, s, node);
    if (from === to) return;
    this.relate(from.getReturnType(), to.getReturnType(), node, depth - 1);
    const gets = from.getParameters();
    for (const [i, x] of to.getParameters().entries()) {
      const y = gets[i];
      if (y) this.relate(this.checker.getTypeOfSymbol(x), this.checker.getTypeOfSymbol(y), node, depth - 1);
    }
  }

  /** An `any` goes where functions are asked for, and it can have each function with such a name. */
  private anything(t: ts.Type, node: ts.Node, depth: number): void {
    if (depth === 0 || this.vague.has(t) || this.p.isUnknown(t)) return;
    this.vague.add(t);
    if (t.isUnion()) return t.types.forEach((x) => this.anything(x, node, depth));
    const why = `${this.p.at(node)} puts a value whose type is any where`;
    for (const x of [...t.getCallSignatures(), ...t.getConstructSignatures()]) if (x.declaration && !ts.isJSDocSignature(x.declaration) && this.p.names.isInside(x.declaration)) this.p.vagueSlot(x.declaration, `${why} a function is asked for`);
    if (!(t.flags & (ts.TypeFlags.Object | ts.TypeFlags.Intersection))) return;
    for (const m of this.checker.getPropertiesOfType(t)) {
      for (const d of m.declarations ?? []) if (this.p.names.isInside(d) && this.p.isCode(d, m)) this.p.unknown(this.p.names.of(d), { kind: "named", words: [m.name], how: "runs" }, `${why} ${m.name} is asked for`);
      if (m.declarations?.some((d) => this.p.names.isInside(d))) this.anything(this.checker.getTypeOfSymbol(m), node, depth - 1);
    }
    for (const x of this.p.typeArguments(t)) this.anything(x, node, depth - 1);
  }
}

const hasOwnCode = (d: ts.Declaration): boolean => hasCode(d) || (ts.isPropertyDeclaration(d) && d.initializer !== undefined && isFunctionValue(bare(d.initializer)));

/** Whether this is a function with its code, and not only the type of one. */
export const hasCode = (d: ts.Node): boolean =>
  isFunctionValue(d) || ((ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d) || ts.isAccessor(d) || ts.isConstructorDeclaration(d)) && d.body !== undefined);
