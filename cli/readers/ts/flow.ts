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
  /** The pairs that were compared, each as one number, and how far down from there. There are many of them. */
  private readonly seen = new Map<number, number>();
  private readonly numbers = new Map<ts.Type, number>();
  private readonly vague = new Set<ts.Type>();
  /** Members that are open already. One place is enough as the reason. */
  private readonly open = new Set<ts.Symbol>();
  private readonly checker: ts.TypeChecker;

  /** `isLibrary` says whether a value of type `any` is code of a package without types. */
  constructor(private readonly p: Program, private readonly isLibrary: (e: ts.Expression) => boolean) {
    this.checker = p.checker;
  }

  /** What this node puts somewhere. */
  read(n: ts.Node, from: Owner): void {
    // `with (x)` can take each member of `x` without saying so.
    if (ts.isWithStatement(n)) return this.all(this.checker.getTypeAtLocation(n.expression), n.expression, from, 1);
    if (ts.isCallExpression(n) || ts.isNewExpression(n)) return this.call(n, from);
    if (ts.isTaggedTemplateExpression(n)) return ts.isTemplateExpression(n.template) ? n.template.templateSpans.forEach((s) => this.put(s.expression)) : undefined;
    if (isCast(n)) { this.claims(n); return this.put(n.expression, this.checker.getTypeAtLocation(n)); }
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
    if (ts.isForOfStatement(n) && !ts.isVariableDeclarationList(n.initializer)) this.pattern(n.initializer, this.p.elementOf(this.checker.getTypeAtLocation(n.expression)), n);
  }

  /** The value of an expression goes where `to` is asked for, or where the checker says what is. */
  private put(value: ts.Expression, to?: ts.Type): void {
    const e = bare(value);
    const want = to ?? this.checker.getContextualType(whole(value) as ts.Expression);
    if (!want) return;
    const t = this.checker.getTypeAtLocation(e);
    if (this.p.isUnknown(t) && this.saysNothing(e)) return;
    this.relate(t, want, value);
    this.generator(e, want);
  }

  /** `(globalThis as unknown as { h: H }).h` says that there is an `h`, and the type of the value has none. So nobody knows what is there. */
  private claims(n: ts.AsExpression | ts.TypeAssertion | ts.SatisfiesExpression): void {
    if (bare(n.expression) === n.expression) return;
    const has = this.checker.getNonNullableType(this.checker.getTypeAtLocation(bare(n.expression)));
    const says = this.checker.getTypeAtLocation(n);
    if (this.p.isUnknown(has) || !(has.flags & ts.TypeFlags.Object) || !(says.flags & ts.TypeFlags.Object)) return;
    for (const m of this.checker.getPropertiesOfType(says)) {
      if (m.flags & ts.SymbolFlags.Optional || !m.declarations?.some((d) => this.p.names.isInside(d)) || this.p.sameMember(has, m)) continue;
      this.anything(this.checker.getTypeOfSymbol(m), n, 3);
      this.unseen(m, n);
    }
  }

  /** `it = steps()` runs nothing of `function* steps() {}`. Who goes through `it` does. */
  private generator(e: ts.Expression, want: ts.Type): void {
    const d = ts.isCallExpression(e) ? this.checker.getResolvedSignature(e)?.declaration : undefined;
    if (!d || !(ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d) || ts.isFunctionExpression(d)) || !d.asteriskToken || !this.p.names.isInside(d)) return;
    const t = this.checker.getNonNullableType(want);
    for (const x of t.isUnion() ? t.types : [t]) {
      if (!(x.flags & ts.TypeFlags.Object)) continue;
      for (const s of this.checker.getPropertiesOfType(x)) {
        for (const m of s.declarations ?? []) if (/^(@@iterator|@@asyncIterator|next)$/.test(memberName(ts.getNameOfDeclaration(m)) ?? "") && this.p.isSilent(m, s)) this.p.standsAt(m, this.p.declared(d), d);
      }
    }
  }

  /** An `any` in which no function of the repository can be. */
  private saysNothing(e: ts.Expression, depth = 3): boolean {
    if (this.isLibrary(e) || e.kind === ts.SyntaxKind.NullKeyword) return true;
    const f = ts.isCallExpression(e) ? bare(e.expression) : undefined;
    if (ts.isCallExpression(e) && depth > 0) {
      // `const empty = () => Object.create(null)`
      const d = this.checker.getResolvedSignature(e)?.declaration;
      if (d && ts.isArrowFunction(d) && !ts.isBlock(d.body) && this.saysNothing(bare(d.body), depth - 1)) return true;
    }
    if (ts.isCallExpression(e) && f?.getText() === "Object.create" && e.arguments.length === 1 && e.arguments[0]?.kind === ts.SyntaxKind.NullKeyword) return true;
    return f !== undefined && ts.isPropertyAccessExpression(f) && f.name.text === "parse" && ts.isIdentifier(f.expression) && f.expression.text === "JSON" && (e as ts.CallExpression).arguments.length === 1;
  }

  private call(n: ts.CallExpression | ts.NewExpression, from: Owner): void {
    const all = n.arguments ?? [];
    const d = this.checker.getResolvedSignature(n)?.declaration;
    if (d && this.promises(d)) this.anything(this.checker.getTypeAtLocation(n), n, 3);
    const f = bare(n.expression);
    if (d && ts.isPropertyAccessExpression(f)) this.before(f.expression, d);
    if (!all.length) return;
    if (d && ts.isPropertyAccessExpression(f)) this.byName(f, all);
    const parameters = d && !ts.isJSDocSignature(d) && this.p.names.isInside(d) ? this.p.parametersOf(d) : [];
    const spread = all.findIndex(ts.isSpreadElement);
    if (d) this.checked(d, all);
    if (bare(n.expression).getText() === "Object.assign" && all[0]) for (const a of all.slice(1)) this.fills(all[0], a, n);
    if (bare(n.expression).getText() === "Object.setPrototypeOf" && all[0] && all[1]) this.put(all[1], this.checker.getTypeAtLocation(all[0]));
    if (!d || !this.p.names.isInside(d)) for (const a of all) {
      if (ts.isSpreadElement(a)) { const each = this.p.elementOf(this.checker.getTypeAtLocation(a.expression)); if (each) this.p.hide(each); continue; }
      this.intoLibrary(a, from);
      // Its type parameter is what the value is, so the library does not say where it puts it.
      const own = this.checker.getTypeAtLocation(bare(a));
      const want = this.checker.getContextualType(whole(a) as ts.Expression);
      if (!want || want === own || this.p.isUnknown(want) || ts.isObjectLiteralExpression(bare(a))) this.p.hide(own);
    }
    for (const [i, a] of all.entries()) {
      if (ts.isSpreadElement(a)) {
        const s = this.checker.getTypeAtLocation(a.expression);
        for (const p of parameters.slice(i)) this.relate(this.p.elementOf(s), p.dotDotDotToken ? this.p.elementOf(this.checker.getTypeAtLocation(p)) : this.checker.getTypeAtLocation(p), a);
        continue;
      }
      this.put(a);
      // Inside of the function a type parameter says only what it has to be.
      const p = spread >= 0 && spread < i ? undefined : (parameters[i] ?? parameters.findLast((x) => x.dotDotDotToken !== undefined));
      if (!p) continue;
      const own = this.checker.getTypeAtLocation(p);
      const to = p.dotDotDotToken ? this.p.elementOf(own) : own;
      if (to) this.put(a, to);
    }
  }

  /** `Object.assign(this, x)` and `(this as any)[key] = x`, where nobody knows what `x` is: it can be in each member. */
  private fills(to: ts.Expression, value: ts.Expression, node: ts.Node): void {
    const e = bare(value);
    // `this` is a type parameter to the checker.
    const t = this.checker.getApparentType(this.checker.getNonNullableType(this.checker.getTypeAtLocation(bare(to))));
    if (!this.p.isUnknown(t) && !ts.isSpreadElement(value) && this.p.isUnknown(this.checker.getTypeAtLocation(e)) && !this.saysNothing(e)) this.anything(t, node, 1);
  }

  private readonly promising = new Map<ts.Node, boolean>();

  /** `function as<T>(x: unknown): T { return x as T }` gives what the caller asks for, whatever `x` is. */
  private promises(d: ts.SignatureDeclaration | ts.JSDocSignature): boolean {
    if (ts.isJSDocSignature(d) || !d.typeParameters?.length || !hasCode(d) || !this.p.names.isInside(d)) return false;
    let is = this.promising.get(d);
    if (is !== undefined) return is;
    const isOwn = (t: ts.Type): boolean => (t.flags & ts.TypeFlags.TypeParameter) !== 0 || this.p.typeArguments(t).some(isOwn);
    const visit = (n: ts.Node): boolean => {
      const e = isCast(n) || ts.isReturnStatement(n) ? n.expression : ts.isArrowFunction(n) && !ts.isBlock(n.body) ? n.body : undefined;
      if (e) {
        const from = this.checker.getTypeAtLocation(bare(e));
        const to = isCast(n) ? this.checker.getTypeAtLocation(n) : this.checker.getContextualType(e);
        if (to && this.p.isUnknown(from) && isOwn(to) && !this.saysNothing(bare(e))) return true;
      }
      return ts.forEachChild(n, visit) ?? false;
    };
    this.promising.set(d, (is = visit(d)));
    return is;
  }

  /** What stands before the dot is `this`, and a function can say what it asks of that. */
  private before(value: ts.Expression, d: ts.SignatureDeclaration | ts.JSDocSignature): void {
    const own = ts.isJSDocSignature(d) || !this.p.names.isInside(d) ? undefined : thisOf(d);
    if (own?.type) this.put(value, this.checker.getTypeFromTypeNode(own.type));
  }

  /** `run.bind(x, y)`, `run.call(x, y)` and `run.apply(x, [y])` hand over parameters of `run`. */
  private byName(f: ts.PropertyAccessExpression, all: readonly ts.Expression[]): void {
    const name = f.name.text;
    if (name === "assign" && f.expression.getText() === "Object" && all[0]) {
      // `{ start() { this.f() } }` with the type `ThisType<X>`: its `this` is what it is put on.
      for (const a of all.slice(1)) {
        const t = this.checker.getTypeAtLocation(a);
        for (const x of t.isIntersection() ? t.types : [t]) if (x.symbol?.name === "ThisType") this.put(all[0], this.p.typeArguments(x)[0]);
      }
    }
    if (!/^(call|apply|bind)$/.test(name)) return;
    const d = this.checker.getTypeAtLocation(f.expression).getCallSignatures()[0]?.declaration;
    if (!d || ts.isJSDocSignature(d) || !this.p.names.isInside(d)) return;
    if (all[0] && !ts.isSpreadElement(all[0])) this.before(all[0], d);
    const gets = this.p.parametersOf(d);
    for (const [i, a] of all.slice(1).entries()) {
      if (ts.isSpreadElement(a)) return;
      if (name === "apply") for (const p of gets) this.relate(this.p.elementOf(this.checker.getTypeAtLocation(a)), this.checker.getTypeAtLocation(p), a);
      else if (gets[i] && !gets[i].dotDotDotToken) this.put(a, this.checker.getTypeAtLocation(gets[i]));
    }
  }

  /** `isPage(x)` with `x is Page`: from here on `x` is a `Page`, whatever it was. */
  private checked(d: ts.SignatureDeclaration | ts.JSDocSignature, given: readonly ts.Expression[]): void {
    const is = d.type;
    if (!is || !ts.isTypePredicateNode(is) || !is.type || !ts.isIdentifier(is.parameterName) || !this.p.names.isInside(d) || ts.isJSDocSignature(d)) return;
    const { text } = is.parameterName;
    const value = given[this.p.parametersOf(d).findIndex((p) => ts.isIdentifier(p.name) && p.name.text === text)];
    if (value && !ts.isSpreadElement(value)) this.put(value, this.checker.getTypeFromTypeNode(is.type));
  }

  /** A library runs those members of what it gets that its own types ask for. */
  private intoLibrary(a: ts.Expression, from: Owner): void {
    const e = bare(a);
    if (ts.isObjectLiteralExpression(e) || isFunctionValue(e)) return; // its code is that of the function around it
    const want = this.checker.getContextualType(whole(a) as ts.Expression);
    const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(e));
    if (!want || !(t.flags & (ts.TypeFlags.Object | ts.TypeFlags.Intersection))) return;
    // `new ReadableStream(source)`, where `source` has a type of the library itself: what stands there runs. `defineProperty` only puts it somewhere.
    if (!/PropertyDescriptor$/.test(t.symbol?.name ?? "") && t.symbol?.flags & ts.SymbolFlags.Interface && !t.symbol.declarations?.some((d) => this.p.names.isInside(d)) && !this.checker.isArrayLikeType(t)) {
      for (const m of this.checker.getPropertiesOfType(t)) this.p.member(from, m, a);
    }
    if (!(this.p.holdsCode(t) || this.p.hasAccessor(t))) return;
    const asked = this.checker.getNonNullableType(want);
    // A type parameter is what the value is, so the library knows no more than that.
    if (this.p.isUnknown(asked) || asked === t || this.checker.getIndexInfosOfType(asked).length) return this.all(t, a, from, 3);
    for (const x of asked.isUnion() ? asked.types : [asked]) {
      if (!(x.flags & (ts.TypeFlags.Object | ts.TypeFlags.Intersection)) || x === t) continue;
      for (const has of this.checker.getPropertiesOfType(t)) {
        if (!has.declarations?.some((d) => this.p.names.isInside(d))) continue;
        const s = this.p.sameMember(x, has);
        if (!s?.declarations?.some((d) => !this.p.names.isInside(d))) continue;
        for (const d of this.p.code(has)) this.p.use(from, d, a);
        this.p.member(from, has, a);
      }
    }
  }

  /** All code that an object has. */
  private all(t: ts.Type, node: ts.Node, from: Owner, depth: number): void {
    if (depth === 0 || !(t.flags & (ts.TypeFlags.Object | ts.TypeFlags.Intersection)) || !(this.p.holdsCode(t) || this.p.hasAccessor(t))) return;
    if (!(t.symbol?.flags & ts.SymbolFlags.ObjectLiteral)) return;
    for (const s of this.checker.getPropertiesOfType(t)) {
      for (const d of this.p.code(s)) if (this.p.names.isInside(d)) this.p.use(from, d, node);
      this.all(this.checker.getTypeOfSymbol(s), node, from, depth - 1);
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
    const own = this.checker.getContextualType(whole(n) as ts.Expression) ? undefined : this.p.elementOf(this.checker.getTypeAtLocation(n));
    for (const e of n.elements) {
      if (ts.isSpreadElement(e)) { this.relate(this.p.elementOf(this.checker.getTypeAtLocation(e.expression)), own ?? this.p.elementOf(this.checker.getContextualType(whole(n) as ts.Expression)!), e); continue; }
      this.put(e);
      if (own) this.put(e, own);
    }
  }

  /** `x.f = value`, where the value is an `any`. */
  private nobodyKnows(left: ts.Expression, value: ts.Expression | undefined, node: ts.Node): void {
    const s = this.p.named(bare(left));
    if (!s || !this.p.callable(this.checker.getTypeAtLocation(bare(left)))) return;
    if (value && (!this.p.isUnknown(this.checker.getTypeAtLocation(bare(value))) || this.saysNothing(bare(value)))) return;
    this.p.vaguePlaces(this.p.code(s), node);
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
        this.nobodyKnows(left, n.right, n);
        if (ts.isElementAccessExpression(left) && !ts.isStringLiteralLike(left.argumentExpression)) this.fills(left.expression, n.right, n);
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
      for (const x of e.elements) if (!ts.isOmittedExpression(x)) this.pattern(ts.isSpreadElement(x) ? x.expression : x, ts.isSpreadElement(x) ? t : this.p.elementOf(t), node);
    } else if (ts.isObjectLiteralExpression(e)) {
      for (const m of e.properties) {
        const name = memberName(m.name);
        const s = name === undefined ? undefined : this.checker.getPropertyOfType(this.checker.getNonNullableType(t), name);
        if (this.p.isUnknown(t)) {
          if (ts.isPropertyAssignment(m)) this.pattern(m.initializer, t, node);
          const v = ts.isShorthandPropertyAssignment(m) ? this.checker.getShorthandAssignmentValueSymbol(m) : undefined;
          if (v && this.p.callable(this.checker.getTypeOfSymbol(v))) this.p.vaguePlaces(this.p.code(v), node);
        }
        if (!s) continue;
        const has = this.checker.getTypeOfSymbol(s);
        if (ts.isPropertyAssignment(m)) this.pattern(m.initializer, has, node);
        else if (ts.isShorthandPropertyAssignment(m)) {
          const v = this.checker.getShorthandAssignmentValueSymbol(m);
          if (v) this.relate(has, this.checker.getTypeOfSymbol(v), node);
        }
      }
    } else {
      if (this.p.isUnknown(t)) this.nobodyKnows(e, undefined, node);
      this.relate(t, this.checker.getTypeAtLocation(e), node);
    }
  }

  private result(e: ts.Expression, at: ts.Node): void {
    let f = at.parent;
    while (!ts.isFunctionLike(f)) { if (ts.isSourceFile(f) || ts.isClassStaticBlockDeclaration(f)) return; f = f.parent; }
    if (ts.canHaveModifiers(f) && f.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) return this.awaited(e, f);
    this.put(e);
    // Without a type of its own, a function that gives `f` or `g` has the type of one of them.
    if (f.type) return;
    const s = this.checker.getSignatureFromDeclaration(f);
    if (!s) return;
    this.put(e, this.checker.getReturnTypeOfSignature(s));
  }

  /** An `async` function waits for what it returns, so not the promise itself goes to who calls it. */
  private awaited(e: ts.Expression, f: ts.SignatureDeclaration): void {
    const s = this.checker.getSignatureFromDeclaration(f);
    const gives = s && this.checker.getAwaitedType(this.checker.getReturnTypeOfSignature(s));
    const own = this.checker.getAwaitedType(this.checker.getTypeAtLocation(bare(e)));
    if (own && gives && !(this.p.isUnknown(own) && this.saysNothing(bare(e)))) this.relate(own, gives, e);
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
      // The type parameters of the two are not the same, so only the first level says something.
      if (own && s) this.signatures(own, s, d, 2);
    }
  }

  // ### Two types

  private number(t: ts.Type): number {
    let n = this.numbers.get(t);
    if (n === undefined) this.numbers.set(t, (n = this.numbers.size));
    return n;
  }

  /** A value of type `from` goes where `to` is asked for. */
  relate(from: ts.Type | undefined, to: ts.Type | undefined, node: ts.Node, depth = depthOfTypes): void {
    if (!from || !to || from === to || depth === 0 || isNothing(from) || isNothing(to)) return;
    const pair = this.number(from) * 2 ** 26 + this.number(to);
    // Far down in another pair only a part of it was looked at.
    if ((this.seen.get(pair) ?? 0) >= depth) return;
    this.seen.set(pair, depth);
    const t = this.checker.getNonNullableType(to);
    // A place that says nothing, such as an `any`, an `object` or a type parameter without a limit.
    if (this.p.isUnknown(t) || (t.flags & (ts.TypeFlags.NonPrimitive | ts.TypeFlags.TypeParameter)) !== 0 || isEmptyType(this.checker, t)) this.p.hide(from);
    if (this.p.isUnknown(t)) return;
    // An `unknown` without null is `{}`, which says that it has nothing.
    const s = this.p.isUnknown(from) ? from : this.checker.getNonNullableType(from);
    this.replaces(s, t);
    if (!this.p.holdsCode(t) && !this.p.hasAccessor(t)) return;
    if (this.p.isUnknown(s) || isAnyFunction(s)) return this.anything(t, node, 3);
    if (!this.p.holdsCode(s) && !this.p.hasAccessor(s)) {
      if (isTypeOnly(s) && t.flags & ts.TypeFlags.Object) for (const m of this.checker.getPropertiesOfType(t)) if (!this.checker.getPropertyOfType(s, m.name)) this.unseen(m, node);
      return;
    }
    if (s.isUnion()) {
      // A cast to one part of a union, or a check, takes that part.
      const fit = s.types.filter((x) => this.checker.isTypeAssignableTo(x, t));
      return (fit.length || depth < depthOfTypes ? fit : s.types).forEach((x) => this.relate(x, t, node, depth));
    }
    if (t.isUnion()) {
      const fit = t.types.filter((x) => this.checker.isTypeAssignableTo(s, x));
      return (fit.length || depth < depthOfTypes ? fit : t.types).forEach((x) => this.relate(s, x, node, depth));
    }
    const of = (x: ts.Type): ts.Type | undefined => (x.flags & ts.TypeFlags.Instantiable ? this.checker.getBaseConstraintOfType(x) : x);
    const a = of(s);
    const b = of(t);
    if (!a || !b) return;
    if (a !== s || b !== t) return this.relate(a, b, node, depth);
    this.objects(s, t, node, depth);
  }

  /** `class Own extends Map { get() {} }` where a `Map` is asked for: who calls `get` of the `Map` runs that of `Own`. */
  private replaces(s: ts.Type, t: ts.Type): void {
    if (!(s.flags & ts.TypeFlags.Object) || !(s.symbol?.flags & (ts.SymbolFlags.Class | ts.SymbolFlags.ObjectLiteral))) return;
    for (const x of t.isUnionOrIntersection() ? t.types : [t]) {
      if (!(x.flags & ts.TypeFlags.Object) || !x.symbol?.declarations?.some((d) => !this.p.names.isInside(d))) continue;
      for (const has of this.checker.getPropertiesOfType(s)) {
    const values = (has.declarations ?? []).filter((d) => this.p.names.isInside(d) && this.p.isCode(d, has));
        const want = values.length ? this.p.sameMember(x, has) : undefined;
        for (const d of want?.declarations ?? []) if (!this.p.names.isInside(d) && this.p.isSilent(d, want)) for (const v of values) this.p.standsAt(d, this.held(v), v);
      }
    }
  }

  private objects(s: ts.Type, t: ts.Type, node: ts.Node, depth: number): void {
    const parts = this.p.typeArguments(s);
    const wants = this.p.typeArguments(t);
    // `Record<string, F>` is written in the library, and what is in it is not.
    const outside = (x: ts.Type): boolean => !x.isIntersection() && !isMapped(x) && (x.symbol?.declarations?.every((d) => !this.p.names.isInside(d)) ?? false);
    if (parts.length && parts.length === wants.length && ((s as ts.TypeReference).target === (t as ts.TypeReference).target || (outside(s) && outside(t)))) {
      parts.forEach((x, i) => this.relate(x, wants[i], node, depth - 1));
      return;
    }
    // Two types of a library: only what the repository puts into them matters.
    if (outside(s) && outside(t) && !t.getCallSignatures().length) {
      const [x, y] = [this.p.elementOf(s), this.p.elementOf(t)];
      return this.relate(x, y, node, depth - 1);
    }
    for (const [kind, all] of [[ts.SignatureKind.Call, t.getCallSignatures()], [ts.SignatureKind.Construct, t.getConstructSignatures()]] as const) {
      for (const y of all) for (const x of this.checker.getSignaturesOfType(s, kind)) this.signatures(x, y, node, depth);
    }
    for (const want of this.checker.getPropertiesOfType(t)) {
      const has = this.p.sameMember(s, want);
      if (has) this.member(has, want, node, depth);
      else if (isTypeOnly(s)) this.unseen(want, node);
    }
    // `{ __proto__: x }`
    const above = s.symbol?.flags & ts.SymbolFlags.ObjectLiteral ? this.checker.getPropertyOfType(s, "__proto__") : undefined;
    if (above) this.relate(this.checker.getTypeOfSymbol(above), t, node, depth - 1);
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
    // One method under two types: on the last level that says nothing, and its type is not needed.
    if (depth <= 2 && isOneMethod(has, want)) return;
    const { p } = this;
    const isOutside = (x: ts.Symbol): boolean => x.declarations?.every((d) => !p.names.isInside(d)) ?? false;
    if (isOutside(has) && isOutside(want)) return;
    if (p.isAccessorName(want)) this.plain(has, want, node);
    const values = (has.declarations ?? []).filter((d) => p.names.isInside(d) && !want.declarations?.includes(d) && p.isCode(d, has));
    for (const d of want.declarations ?? []) {
      if (!values.length || !p.names.isInside(d) || !p.isCode(d, want)) continue;
      for (const v of values) {
        // The code of `Own.get` is not that of `Base.get`. Who calls `get` where an `Own` is asked for can run each of them.
        if (ts.isClassLike(d.parent) && hasOwnCode(d) && p.names.hasOwn(d) && p.names.hasOwn(v)) for (const a of p.names.of(d)) for (const b of p.names.of(v)) p.out.standsBeside(a, b);
        else this.stands(d, this.held(v), v);
      }
    }
    if (depth <= 1 && !want.declarations?.some((d) => p.names.isInside(d) && p.isCode(d, want))) return;
    if (this.p.isUnknown(this.checker.getTypeOfSymbol(has)) && !isLibraryValue(has, (e) => this.saysNothing(e))) this.p.vaguePlaces((want.declarations ?? []).filter((d) => p.isCode(d, want)), node);
    if (depth > 1) this.relate(this.checker.getTypeOfSymbol(has), this.checker.getTypeOfSymbol(want), node, depth - 1);
  }

  /** `f` may be missing where the value comes from, and its type there does not say whether it has one. */
  private unseen(want: ts.Symbol, node: ts.Node): void {
    if (this.open.has(want)) return;
    this.open.add(want);
    for (const d of want.declarations ?? []) if (this.p.names.isInside(d) && this.p.isCode(d, want)) this.p.unknown(this.p.names.of(d), { kind: "named", words: [wordOf(want)], how: "runs" }, `${this.p.at(node)} puts a value where ${wordOf(want)} can be, and its type does not say that it has one`);
  }

  /** A getter stands where a plain member is asked for, or one plain member stands for another one, and a getter can be behind that. */
  private plain(has: ts.Symbol, want: ts.Symbol, node: ts.Node): void {
    const { p } = this;
    for (const d of want.declarations ?? []) {
      if (!p.names.isInside(d) || !p.isSilent(d, want)) continue;
      for (const v of has.declarations ?? []) {
        if (v === d || !p.names.isInside(v)) continue;
        if (p.isCode(v, has)) p.standsAt(d, this.held(v), v);
        else if (p.isSilent(v, has)) { const own = p.memberSlot(v); p.out.whenMade(own, () => p.standsAt(d, [own], node)); }
      }
    }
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
    // Below the last level nothing is compared, and to ask for the types there takes most of the time.
    if (from === to || depth <= 1) return;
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
      for (const d of m.declarations ?? []) if (this.p.names.isInside(d) && this.p.isCode(d, m)) this.p.unknown(this.p.names.of(d), { kind: "named", words: [wordOf(m)], how: "runs" }, `${why} ${wordOf(m)} is asked for`);
      if (m.declarations?.some((d) => this.p.names.isInside(d))) this.anything(this.checker.getTypeOfSymbol(m), node, depth - 1);
    }
    for (const x of this.p.typeArguments(t)) this.anything(x, node, depth - 1);
    for (const i of this.checker.getIndexInfosOfType(t)) this.anything(i.type, node, depth - 1);
  }
}

/** A type that somebody wrote. A value of it can have more members than it says, and one that is written in place cannot. */
const isTypeOnly = (t: ts.Type): boolean => t.symbol !== undefined && (t.symbol.flags & (ts.SymbolFlags.Interface | ts.SymbolFlags.TypeLiteral)) !== 0;

/** What `typeof x === "function"` leaves of an `unknown`. It says as little. */
const isAnyFunction = (t: ts.Type): boolean => t.symbol?.name === "Function" && (t.symbol.flags & ts.SymbolFlags.Interface) !== 0;

const isMapped = (t: ts.Type): boolean => (t.flags & ts.TypeFlags.Object) !== 0 && ((t as ts.ObjectType).objectFlags & ts.ObjectFlags.Mapped) !== 0;

/** `{}`, which everything fits. */
const isEmptyType = (c: ts.TypeChecker, t: ts.Type): boolean =>
  (t.flags & ts.TypeFlags.Object) !== 0 && t.symbol !== undefined && (t.symbol.flags & ts.SymbolFlags.TypeLiteral) !== 0 && c.getPropertiesOfType(t).length === 0 && t.getCallSignatures().length === 0;

/** The very same method of a class or an interface, with other type arguments. */
const isOneMethod = (a: ts.Symbol, b: ts.Symbol): boolean => {
  const d = a.declarations?.length === 1 ? a.declarations[0] : undefined;
  return d !== undefined && b.declarations?.length === 1 && b.declarations[0] === d && (ts.isMethodDeclaration(d) || ts.isMethodSignature(d));
};

/** `{ f: value }`, where the value says itself that no function of the repository is in it. */
const isLibraryValue = (s: ts.Symbol, saysNothing: (e: ts.Expression) => boolean): boolean =>
  s.declarations?.every((d) => ts.isPropertyAssignment(d) && saysNothing(bare(d.initializer))) ?? false;

const hasOwnCode = (d: ts.Declaration): boolean => hasCode(d) || (ts.isPropertyDeclaration(d) && d.initializer !== undefined && isFunctionValue(bare(d.initializer)));

/** Whether this is a function with its code, and not only the type of one. */
export const hasCode = (d: ts.Node): boolean =>
  isFunctionValue(d) || ((ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d) || ts.isAccessor(d) || ts.isConstructorDeclaration(d)) && d.body !== undefined);

const thisOf = (d: ts.SignatureDeclaration): ts.ParameterDeclaration | undefined => d.parameters.find((p) => ts.isIdentifier(p.name) && p.name.text === "this");

/** The word of a member as the code has it. The checker calls `[Symbol.dispose]` something with a number, which is another one in each run. */
function wordOf(s: ts.Symbol): string {
  for (const d of s.declarations ?? []) {
    const word = memberName(ts.getNameOfDeclaration(d));
    if (word !== undefined) return word;
  }
  return s.name;
}
