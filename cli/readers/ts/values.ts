// A function that is a value. It is followed to where it is called by the place that it is put in: a field, a property of a
// type, or a parameter. Such a place has the name of the thing that it is in, and leads to each function that is put there.
// A call of a value that is not followed is a hole.
import ts from "typescript";
import { bare, isAssignment, isFunctionValue, memberName, type FunctionValue } from "./names.js";
import { isFunctionType, type Owner, type Program } from "./program.js";
import { operationsOf } from "./rpc.js";

const hasBody = (d: ts.Node): boolean =>
  (isFunctionValue(d) || ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d) || ts.isAccessor(d) || ts.isConstructorDeclaration(d)) && d.body !== undefined;

export class Values {
  /** `isLibrary` says whether a value of type `any` is code of a package without types. */
  constructor(private readonly p: Program, private readonly isLibrary: (e: ts.Expression) => boolean) {}

  /** A function without a name can be called wherever values are. One that goes right into a library stays there. */
  literal(f: FunctionValue, from: Owner): void {
    if (this.p.isNamedFunction(f)) return;
    const call = f.parent;
    if (ts.isCallExpression(call) && call.expression !== f) {
      const d = this.p.checker.getResolvedSignature(call)?.declaration;
      if (d && !this.p.names.isInside(d)) return;
    }
    for (const x of from) this.p.out.loose.add(x);
    const own = this.p.names.value(f);
    this.p.out.whenMade(own, () => this.p.out.loose.add(own));
  }

  private put(place: ts.Node, value: ts.Expression): void {
    if (this.p.names.isInside(place)) this.p.canBe(place, this.p.functions(value), value);
  }

  /** `f(g)`: what `f` does with its parameter, it can do with `g`. */
  passed(node: ts.CallExpression | ts.NewExpression | ts.TaggedTemplateExpression): void {
    const d = this.p.checker.getResolvedSignature(node)?.declaration;
    if (!d || ts.isJSDocSignature(d)) return;
    const given = !ts.isTaggedTemplateExpression(node) ? node.arguments ?? [] : ts.isTemplateExpression(node.template) ? node.template.templateSpans.map((x) => x.expression) : [];
    // The first parameter of a template gets its text.
    const parameters = this.p.parametersOf(d).slice(ts.isTaggedTemplateExpression(node) ? 1 : 0);
    const spread = given.findIndex(ts.isSpreadElement);
    for (const [i, a] of given.entries()) {
      const known = spread < 0 || i < spread;
      // After a spread argument nobody knows which parameter gets what.
      const own = (known ? parameters.slice(i, i + 1) : parameters.slice(spread)).flatMap((p) => this.p.parameter(p) ?? []);
      if (ts.isSpreadElement(a) ? this.p.canHoldCode(a.expression) : this.p.isCallable(a)) {
        if (own.length) this.p.link(own, "can-be", this.p.functions(a), a);
        if (!known || !own.length) this.put(d, a);
      }
      else if (this.p.isAny(this.p.checker.getTypeAtLocation(a)) && this.p.names.isInside(d)) for (const n of this.p.names.of(d)) this.p.out.vague.add(n);
    }
  }

  /** `x.f = g` */
  assigned(node: ts.BinaryExpression): void {
    // `({ f: x.f } = y)` and `[x.f] = y`
    if (ts.isObjectLiteralExpression(node.left) || ts.isArrayLiteralExpression(node.left)) {
      for (const e of targets(node.left)) for (const d of this.p.code(this.p.named(e))) this.put(d, node);
      return;
    }
    const place = this.p.named(bare(node.left));
    if (place && this.p.isCallable(node.right)) for (const d of this.p.code(place)) this.put(d, node.right);
  }

  /** `<View onClose={g} />` */
  attribute(node: ts.JsxAttribute): void {
    const value = node.initializer && ts.isJsxExpression(node.initializer) ? node.initializer.expression : undefined;
    if (!value || !this.p.isCallable(value)) return;
    const { checker } = this.p;
    const want = checker.getContextualType(node.parent);
    const s = want && checker.getPropertyOfType(checker.getNonNullableType(want), node.name.getText());
    for (const d of s?.declarations ?? []) this.put(d, value);
  }

  /** A function that is taken and not called here. Somebody else gives it its parameters. */
  taken(s: ts.Symbol, node: ts.Node): void {
    if (ts.isJsxClosingElement(node.parent) || ts.isExportAssignment(node.parent)) return;
    for (const op of operationsOf(this.p, s)) this.p.out.taken.add(op);
    for (const d of this.p.code(s)) {
      for (const n of this.p.names.of(d)) this.p.out.taken.add(n);
      const b = this.p.unnamed(d);
      const own = b && this.p.names.value(b);
      if (own !== undefined) this.p.out.whenMade(own, () => this.p.out.taken.add(own));
    }
  }

  /** A call of a value. It is followed, or it is a hole. */
  called(value: ts.Expression, from: Owner): void {
    for (const name of this.takenFrom(value)) this.p.unknown(from, { kind: "named", words: [name], how: "runs" }, `${this.p.at(value)} calls ${name} of a value whose type is any`);
    const why = this.unfollowed(value, from, 8);
    if (why === undefined) return;
    const text = bare(value).getText().replace(/\s+/g, " ").slice(0, 40);
    this.p.unknown(from, { kind: "value" }, `${this.p.at(value)} calls ${text}, ${why}`);
  }

  /** The members of an `any` that a variable holds: `f()` after `const f = client.get` or `const { get: f } = client`. */
  private takenFrom(value: ts.Expression, depth = 8): string[] {
    const e = bare(value);
    const { checker } = this.p;
    if (depth === 0 || !this.p.isAny(checker.getTypeAtLocation(e)) || this.isLibrary(e)) return [];
    if (depth < 8 && ts.isPropertyAccessExpression(e)) return checker.getSymbolAtLocation(e.name)?.declarations?.length ? [] : [e.name.text];
    if (ts.isConditionalExpression(e)) return [...this.takenFrom(e.whenTrue, depth - 1), ...this.takenFrom(e.whenFalse, depth - 1)];
    if (ts.isBinaryExpression(e)) return [...this.takenFrom(e.left, depth - 1), ...this.takenFrom(e.right, depth - 1)];
    if (!ts.isIdentifier(e)) return [];
    return (this.p.meaning(e).symbol?.declarations ?? []).flatMap((d) => {
      if (ts.isBindingElement(d)) return ts.isObjectBindingPattern(d.parent) && !d.dotDotDotToken ? (memberName(d.propertyName ?? d.name) ?? []) : [];
      return ts.isVariableDeclaration(d) && d.initializer ? this.takenFrom(d.initializer, depth - 1) : [];
    });
  }

  /** Why nothing says which function this is, or nothing if it is followed. */
  private unfollowed(value: ts.Expression, from: Owner, depth: number): string | undefined {
    const e = bare(value);
    if (depth === 0) return "and it is not followed so far";
    if (isFunctionValue(e) || ts.isClassExpression(e)) return undefined;
    if (e.kind === ts.SyntaxKind.SuperKeyword || e.kind === ts.SyntaxKind.ImportKeyword || e.kind === ts.SyntaxKind.ThisKeyword) return undefined;
    const { checker } = this.p;
    const t = checker.getTypeAtLocation(e);
    const any = this.p.isAny(t);
    if (any ? this.isLibrary(e) : !this.p.callable(t)) return undefined;
    const next = (x: ts.Expression): string | undefined => this.unfollowed(x, from, depth - 1);
    const unless = (why: string): string | undefined => (this.typeTells(t, from) ? undefined : why);
    const declared = (n: ts.Node): boolean => (checker.getSymbolAtLocation(n)?.declarations?.length ?? 0) > 0;

    if (ts.isConditionalExpression(e)) return next(e.whenTrue) ?? next(e.whenFalse);
    if (ts.isBinaryExpression(e)) return next(e.left) ?? next(e.right);
    if (ts.isAwaitExpression(e)) return next(e.expression);
    if (ts.isCallExpression(e)) {
      // A function of the repository names what it returns.
      const d = checker.getResolvedSignature(e)?.declaration;
      return d && this.p.names.isInside(d) ? next(e.expression) : unless("which a library returned");
    }
    if (ts.isPropertyAccessExpression(e)) {
      if (any) return declared(e.name) ? "whose type is any" : undefined; // the hole for a member of an `any` says it
      return declared(e.name) ? undefined : unless("and nothing declares it");
    }
    if (any && !ts.isIdentifier(e)) return undefined; // so does the one for a call of an `any`
    if (ts.isElementAccessExpression(e)) return declared(e.argumentExpression) ? undefined : unless("which was stored under a key");
    if (!ts.isIdentifier(e)) return unless("whose value is not followed");
    const s = this.p.meaning(e).symbol;
    for (const d of s?.declarations ?? []) {
      const why = this.fromDeclaration(d, unless, next);
      if (why !== undefined) return why;
    }
    return undefined;
  }

  private fromDeclaration(d: ts.Declaration, unless: (why: string) => string | undefined, next: (e: ts.Expression) => string | undefined): string | undefined {
    if (ts.isParameter(d)) {
      // Each call of a named function gives its parameters, if nobody else can call it.
      const f = d.parent;
      if (!this.p.isNamedFunction(f) || !this.p.names.isInside(f)) return unless("a parameter of a function without a name");
      const why = `${this.p.at(d)} has the parameter ${d.name.getText()}, and nobody knows all that its function gets`;
      this.p.out.parameters.push({ unit: this.p.out.unit, names: [...this.p.names.of(f)], own: this.p.parameter(d), why });
      return undefined;
    }
    if (ts.isBindingElement(d)) {
      // `{ get }` names a property, and that is followed by itself.
      return ts.isObjectBindingPattern(d.parent) && !d.dotDotDotToken ? undefined : unless("which was taken out of a list");
    }
    if (!ts.isVariableDeclaration(d)) return undefined;
    if (d.initializer) return next(d.initializer);
    if (this.p.isAny(this.p.checker.getTypeAtLocation(d)) && !d.getSourceFile().isDeclarationFile) return "whose type is any";
    // What is put into a variable of a function is named in that function, unless a loop gives it.
    const around = d.parent.parent;
    return ts.isForOfStatement(around) || ts.isForInStatement(around) ? unless("which was taken out of a list") : undefined;
  }

  /** The type itself says what is called: a function that a library made, or the very function of which this is the type. */
  private typeTells(type: ts.Type, from: Owner): boolean {
    if (this.p.isAny(type)) return false;
    const t = this.p.checker.getNonNullableType(type);
    const parts = t.isUnionOrIntersection() ? t.types : [t];
    return parts.every((x) => !isFunctionType(x) && [...x.getCallSignatures(), ...x.getConstructSignatures()].every(({ declaration: d }) => {
      if (!d) return false;
      if (!this.p.names.isInside(d)) return true;
      if (!hasBody(d)) return false;
      this.p.use(from, d, d);
      return true;
    }));
  }
}

/** What a pattern on the left of `=` puts something into. */
function targets(e: ts.Expression): ts.Expression[] {
  const x = bare(e);
  if (ts.isArrayLiteralExpression(x)) return x.elements.flatMap(targets);
  if (ts.isObjectLiteralExpression(x)) return x.properties.flatMap((m) => (ts.isPropertyAssignment(m) ? targets(m.initializer) : ts.isShorthandPropertyAssignment(m) ? [m.name] : ts.isSpreadAssignment(m) ? targets(m.expression) : []));
  if (ts.isSpreadElement(x)) return targets(x.expression);
  return isAssignment(x) ? targets(x.left) : [x];
}
