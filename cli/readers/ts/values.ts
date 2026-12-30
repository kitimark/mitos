// A function that is a value. It is followed to where it is called by the place that it is put in: a field, a property of a
// type, or a parameter. Such a place has the name of the thing that it is in, and leads to each function that is put there.
// A call of a value that is not followed is a hole.
import ts from "typescript";
import { bare, isAssignment, isFunctionValue, memberName, type FunctionValue } from "./names.js";
import { isFunctionType, thisOf, type Owner, type Program } from "./program.js";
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
      const by = bare(call.expression);
      // What listens to an event is called by who raises it.
      const listens = ts.isPropertyAccessExpression(by) && /^(on|once|addListener|prependListener|addEventListener)$/.test(by.name.text);
      if (d && !this.p.names.isInside(d) && !listens) return;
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
    const left = bare(node.left);
    if (ts.isElementAccessExpression(left)) {
      if (this.p.isCallable(node.right)) for (const d of this.slots(left.expression, left.argumentExpression)) this.put(d, node.right);
      return;
    }
    const place = this.p.named(left);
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

  /** `<View>{f}</View>` gives `f` as `children`. */
  children(node: ts.JsxElement): void {
    const { checker } = this.p;
    const want = checker.getContextualType(node.openingElement.attributes);
    const s = want && checker.getPropertyOfType(checker.getNonNullableType(want), "children");
    for (const c of node.children) {
      if (ts.isJsxExpression(c) && c.expression && this.p.isCallable(c.expression)) for (const d of s?.declarations ?? []) this.put(d, c.expression);
    }
  }

  /** What a library puts somewhere for the code: `Object.defineProperty(x, "f", { value: g })`, `Object.assign(x, { f: g })`,
   * `new Proxy(x, { get })`, and `f.call(x, g)`. */
  defined(node: ts.CallExpression | ts.NewExpression | ts.TaggedTemplateExpression): void {
    if (ts.isTaggedTemplateExpression(node)) return;
    const f = bare(node.expression);
    const [first, second, third] = node.arguments ?? [];
    if (ts.isNewExpression(node)) {
      if (ts.isIdentifier(f) && f.text === "Proxy" && first && second) this.proxy(first, second);
      return;
    }
    if (!ts.isPropertyAccessExpression(f)) return;
    const of = ts.isIdentifier(f.expression) ? f.expression.text : "";
    const name = f.name.text;
    if ((of === "Object" || of === "Reflect") && name === "defineProperty" && first && second && third) {
      this.descriptor(this.slots(first, second), this.plainSlots(first, second), third);
    } else if (of === "Object" && name === "defineProperties" && first && second) {
      const { checker } = this.p;
      const t = checker.getNonNullableType(checker.getTypeAtLocation(first));
      for (const s of checker.getPropertiesOfType(checker.getTypeAtLocation(second))) {
        const own = checker.getPropertyOfType(t, s.name);
        this.descriptor(this.p.code(own), (own?.declarations ?? []).filter((d) => this.p.names.isInside(d) && this.p.isSilent(d, own)), second, checker.getTypeOfSymbol(s));
      }
    } else if (of === "Reflect" && name === "set" && first && second && third) {
      if (this.p.isCallable(third)) for (const d of this.slots(first, second)) this.put(d, third);
    } else if (of === "Object" && name === "assign" && first) {
      const t = this.p.checker.getTypeAtLocation(first);
      for (const a of node.arguments.slice(1)) {
        for (const s of this.p.checker.getPropertiesOfType(this.p.checker.getTypeAtLocation(a))) {
          const to = this.p.checker.getPropertyOfType(t, s.name);
          for (const m of s.declarations ?? []) for (const d of this.p.code(to)) this.fill(d, m, s);
        }
      }
    } else if (/^(call|apply|bind)$/.test(name)) {
      this.byName(node, f, name);
    }
  }

  /** `run.call(x, g)`: `x` is `this` in `run`, and `g` its first parameter. */
  private byName(node: ts.CallExpression, f: ts.PropertyAccessExpression, name: string): void {
    const [first, ...rest] = node.arguments;
    for (const d of this.p.code(this.p.named(bare(f.expression)))) {
      if (!ts.isFunctionLike(d) || !this.p.names.isInside(d)) continue;
      const own = thisOf(d);
      if (first && own) {
        if (this.p.isCallable(first)) this.put(d, first);
        const e = bare(first);
        // A member of a type without a name counts as the function.
        for (const s of this.p.checker.getPropertiesOfType(this.p.checker.getTypeAtLocation(own))) {
          const has = this.p.checker.getPropertyOfType(this.p.checker.getTypeAtLocation(e), s.name);
          for (const m of has?.declarations ?? []) for (const to of this.p.code(s)) this.fill(to, m, has!);
        }
      }
      const slots = this.p.parametersOf(d).map((p) => this.p.parameter(p));
      const spread = rest.findIndex(ts.isSpreadElement);
      for (const [i, a] of rest.entries()) {
        if (!(name !== "apply" ? this.p.isCallable(a) : this.p.canHoldCode(a))) continue;
        this.put(d, a);
        // `apply` gives a list, and after a spread argument nobody knows which parameter gets what.
        const own = (name === "apply" || (spread >= 0 && i >= spread) ? slots : slots.slice(i, i + 1)).flatMap((x) => x ?? []);
        this.p.link(own, "can-be", this.p.functions(a), a);
      }
    }
  }

  /** The members that `x` and a key name. */
  private slots(x: ts.Expression, key: ts.Expression): ts.Declaration[] {
    const { checker } = this.p;
    const k = checker.getTypeAtLocation(key);
    const t = checker.getNonNullableType(checker.getTypeAtLocation(bare(x)));
    const keys = k.isUnion() ? k.types : [k];
    if (keys.every((y) => y.isStringLiteral())) return keys.flatMap((y) => this.p.code(checker.getPropertyOfType(t, y.value)));
    // Any of them.
    return keys.some((y) => y.flags & (ts.TypeFlags.StringLike | ts.TypeFlags.Index | ts.TypeFlags.TypeParameter)) && !this.p.isUnknown(t) ? checker.getPropertiesOfType(t).flatMap((s) => this.p.code(s)) : [];
  }

  private plainSlots(x: ts.Expression, key: ts.Expression): ts.Declaration[] {
    const { checker } = this.p;
    const k = checker.getTypeAtLocation(key);
    const s = k.isStringLiteral() ? checker.getPropertyOfType(checker.getNonNullableType(checker.getTypeAtLocation(x)), k.value) : undefined;
    return (s?.declarations ?? []).filter((d) => this.p.names.isInside(d) && this.p.isSilent(d, s));
  }

  /** `{ value: f }` puts `f` there, and with `{ get: f }` who reads the member runs `f`. */
  private descriptor(code: readonly ts.Declaration[], plain: readonly ts.Declaration[], node: ts.Expression, type = this.p.checker.getTypeAtLocation(node)): void {
    for (const word of ["value", "get", "set"]) {
      const s = this.p.checker.getPropertyOfType(type, word);
      for (const m of s?.declarations ?? []) {
        if (!s || !this.p.names.isInside(m)) continue;
        if (word === "value") for (const d of code) this.fill(d, m, s);
        else for (const d of plain) this.p.standsAt(d, ts.isPropertyAssignment(m) ? this.p.functions(m.initializer) : this.p.declared(m), m);
      }
    }
  }

  /** What the member `m` holds is put into `place`. */
  private fill(place: ts.Declaration, m: ts.Declaration, s: ts.Symbol): void {
    if (place === m || !this.p.names.isInside(place) || !this.p.callable(this.p.checker.getTypeOfSymbol(s))) return;
    const values = ts.isPropertyAssignment(m) ? this.p.functions(m.initializer) : ts.isShorthandPropertyAssignment(m) ? this.p.functions(m.name) : this.p.code(s).includes(m) ? this.p.declared(m) : [];
    if (values.length) this.p.canBe(place, values, m);
  }

  /** Each member of a proxy can be what its handler gives. */
  private proxy(x: ts.Expression, handler: ts.Expression): void {
    const { checker } = this.p;
    for (const s of checker.getPropertiesOfType(checker.getTypeAtLocation(x))) {
      for (const d of this.p.code(s)) if (this.p.names.isInside(d)) this.p.canBe(d, [this.p.value(handler)], handler);
      for (const d of s.declarations ?? []) if (this.p.isSilent(d, s) && this.p.names.isInside(d)) this.p.standsAt(d, [this.p.value(handler)], handler);
    }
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
    // `(x as () => void)()`, where nobody knows what `x` is.
    if (this.p.isCalled(value) && depth === 8 && !any && !this.p.callable(t)) return "whose type says nothing";
    if (any ? this.isLibrary(e) : !this.p.callable(t)) return undefined;
    const next = (x: ts.Expression): string | undefined => this.unfollowed(x, from, depth - 1);
    const unless = (why: string): string | undefined => (this.typeTells(t, from) ? undefined : why);
    const declared = (n: ts.Node): boolean => isDeclared(checker.getSymbolAtLocation(n));

    if (ts.isConditionalExpression(e)) return next(e.whenTrue) ?? next(e.whenFalse);
    if (ts.isBinaryExpression(e)) return next(e.left) ?? next(e.right);
    if (ts.isAwaitExpression(e)) return next(e.expression) ?? unless("which was waited for");
    if (ts.isCallExpression(e)) {
      // A function of the repository names what it returns.
      const d = checker.getResolvedSignature(e)?.declaration;
      return (d && this.p.names.isInside(d) ? next(e.expression) : undefined) ?? unless("which a library returned");
    }
    if (ts.isPropertyAccessExpression(e)) {
      if (any) return declared(e.name) ? "whose type is any" : undefined; // the hole for a member of an `any` says it
      if (!declared(e.name)) return unless("and nothing declares it");
      // What a getter gives is no function of its own.
      return checker.getSymbolAtLocation(e.name)?.declarations?.some(ts.isAccessor) ? unless("which a getter gave back") : undefined;
    }
    if (any && !ts.isIdentifier(e)) return undefined; // so does the one for a call of an `any`
    if (ts.isElementAccessExpression(e)) return ts.isStringLiteralLike(e.argumentExpression) && declared(e.argumentExpression) ? undefined : unless("which was stored under a key");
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
      const why = d.initializer && next(d.initializer);
      return why ?? (ts.isObjectBindingPattern(d.parent) && !d.dotDotDotToken ? undefined : unless("which was taken out of a list"));
    }
    if (!ts.isVariableDeclaration(d)) return undefined;
    if (!(ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) && !this.p.names.hasOwn(d) && !d.getSourceFile().isDeclarationFile) {
      // `let f = a; f = b`: each of them, and what a loop or a pattern puts there has the type of the variable.
      const all = this.p.stored(d);
      if (!all) return (d.initializer && next(d.initializer)) ?? (this.p.isAny(this.p.checker.getTypeAtLocation(d)) ? "whose type is any" : unless("which is set in a loop or a pattern"));
      for (const e of all) { const why = next(e); if (why !== undefined) return why; }
      return undefined;
    }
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
      if (ts.isJSDocSignature(d)) return false;
      // A function without a name is that function, and not all of the code around it.
      if (isFunctionValue(d) && !this.p.names.isNamed(d)) this.p.link(from, "uses", this.p.value(d), d);
      else if (hasBody(d)) this.p.use(from, d, d);
      this.p.link(from, "uses", this.p.called(d), d);
      return true;
    }));
  }
}

/** Whether something declares this very member. `x.a` can also be there because `[key: string]` allows each name, and that says nothing of `a`. */
export const isDeclared = (s: ts.Symbol | undefined): s is ts.Symbol => s !== undefined && s.name !== "__index" && (s.declarations?.length ?? 0) > 0;

/** What a pattern on the left of `=` puts something into. */
function targets(e: ts.Expression): ts.Expression[] {
  const x = bare(e);
  if (ts.isArrayLiteralExpression(x)) return x.elements.flatMap(targets);
  if (ts.isObjectLiteralExpression(x)) return x.properties.flatMap((m) => (ts.isPropertyAssignment(m) ? targets(m.initializer) : ts.isShorthandPropertyAssignment(m) ? [m.name] : ts.isSpreadAssignment(m) ? targets(m.expression) : []));
  if (ts.isSpreadElement(x)) return targets(x.expression);
  return isAssignment(x) ? targets(x.left) : [x];
}
