// What a library runs by itself, and no code of the repository names.
//
//     class S extends Readable { _read() {} }     x.resume()              // a method of the library runs what a class put in place of its own
//     signal.addEventListener("abort", f)         controller.abort()      // the library kept `f` until now
//     class S { [inspect.custom]() {} }           console.log(new S())    // the library asks for a member by its own symbol
import ts from "typescript";
import { bare, memberName } from "./names.js";
import { isRequire, type Owner, type Program } from "./program.js";

/** Methods of the language that run another one of the same object, by the class that has them. No declaration says it. In a package nobody knows, so there each
 * method can run each other one. */
const runsOwn: Readonly<Record<string, readonly string[]>> = { RegExp: ["exec"], Iterator: ["next", "return"], IteratorObject: ["next", "return"] };
/** The same for `new Map(entries)`. */
const fillsWith: Readonly<Record<string, readonly string[]>> = { Map: ["set"], WeakMap: ["set"], Set: ["add"], WeakSet: ["add"] };
/** Methods that make another list or promise with the class of the one that they are called on. */
const makesSame = /^(concat|filter|flat|flatMap|map|slice|splice|then|catch|finally)$/;
const ofPattern = /^(match|matchAll|replace|replaceAll|search|split)$/;
const listens = /^(addEventListener|on|once|addListener|prependListener|prependOnceListener)$/;
/** The events that a method raises. An empty list means that the first argument says it. */
const raises: Readonly<Record<string, readonly string[]>> = {
  dispatchEvent: [], emit: [], abort: ["abort"], push: ["data", "readable", "end"], read: ["data", "end"], resume: ["data", "end", "close"], write: ["drain", "finish", "error"],
  end: ["finish", "close"], destroy: ["close", "error"], kill: ["exit", "close"],
};
const prints = /^(log|info|warn|error|debug|dir|trace|table)$/;

/** A class of the repository below one of a library. `replaces` has the members that the library declares too. */
interface Below { type: ts.Type; made: ts.ClassLikeDeclaration; bases: ReadonlySet<string>; replaces: ReadonlyMap<string, readonly ts.Declaration[]>; ofPackage: boolean }
interface Kept { by: ts.Type; key: string | undefined; value: ts.Expression }
/** A member under a symbol of the library `of`. */
interface Asked { member: ts.Declaration; holder: ts.Type; of: string; name: string }

export class Library {
  private readonly below: Below[] = [];
  private readonly kept: Kept[] = [];
  private readonly asked: Asked[] = [];
  private readonly fitting = new Map<ts.Type, readonly Below[]>();
  private readonly listening = new Map<ts.Type, readonly Kept[]>();

  constructor(private readonly p: Program) {
    const visit = (n: ts.Node): void => {
      if (ts.isClassLike(n)) this.addClass(n);
      if (ts.isCallExpression(n)) this.addListener(n);
      if ((ts.isClassElement(n) || ts.isObjectLiteralElement(n)) && n.name && ts.isComputedPropertyName(n.name)) this.addSymbol(n, n.name.expression);
      ts.forEachChild(n, visit);
    };
    for (const sf of p.program.getSourceFiles()) if (p.names.isInside(sf)) visit(sf);
  }

  // ### What the repository has

  private instance(c: ts.ClassLikeDeclaration): ts.Type | undefined {
    const { checker } = this.p;
    const s = c.name && checker.getSymbolAtLocation(c.name);
    return s ? checker.getDeclaredTypeOfSymbol(s) : checker.getTypeAtLocation(c).getConstructSignatures()[0]?.getReturnType();
  }

  private addClass(c: ts.ClassLikeDeclaration): void {
    if (!c.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword)) return;
    const { checker, names } = this.p;
    const type = this.instance(c);
    if (!type) return;
    const outside: ts.Type[] = [];
    const seen = new Set<ts.Type>();
    const up = (t: ts.Type): void => {
      const own = (t as ts.TypeReference).target ?? t;
      if (seen.has(own)) return;
      seen.add(own);
      if (own.symbol?.declarations?.some((d) => !names.isInside(d))) outside.push(own);
      if (own.isIntersection()) own.types.forEach(up);
      else if (own.isClassOrInterface()) checker.getBaseTypes(own).forEach(up);
    };
    up(type);
    if (!outside.length) return;
    const replaces = new Map<string, readonly ts.Declaration[]>();
    for (const s of checker.getPropertiesOfType(type)) {
      const own = this.p.code(s).filter((d) => names.isInside(d));
      if (own.length && outside.some((b) => this.p.sameMember(b, s))) replaces.set(s.name, own);
    }
    const bases = new Set(outside.map((b) => b.symbol.name));
    this.below.push({ type, made: c, bases, replaces, ofPackage: outside.some((b) => b.symbol.declarations!.every((d) => names.module(d.getSourceFile()) !== "js")) });
  }

  private addListener(n: ts.CallExpression): void {
    const f = bare(n.expression);
    const [first, second] = n.arguments;
    if (!ts.isPropertyAccessExpression(f) || !listens.test(f.name.text) || !first || !second || !this.isOfLibrary(n)) return;
    this.kept.push({ by: this.p.checker.getTypeAtLocation(f.expression), key: this.key(first), value: second });
  }

  /** `[inspect.custom]`, and `[k]` after `const k = Symbol.for("nodejs.util.inspect.custom")`, which is the same one. */
  private addSymbol(m: ts.ClassElement | ts.ObjectLiteralElement, key: ts.Expression): void {
    const { checker, names } = this.p;
    const t = checker.getTypeAtLocation(key);
    if (!(t.flags & ts.TypeFlags.UniqueESSymbol)) return;
    const d = t.symbol?.declarations?.[0];
    if (!d) return;
    const shared = ts.isVariableDeclaration(d) && /^Symbol\.for\(["']nodejs\.util\.inspect\.custom["']\)$/.test(d.initializer?.getText() ?? "");
    if (!shared && (names.isInside(d) || names.module(d.getSourceFile()) === "js")) return;
    const holder = ts.isClassLike(m.parent) ? this.instance(m.parent) : checker.getTypeAtLocation(m.parent);
    if (holder) this.asked.push({ member: m, holder, of: shared ? "" : names.module(d.getSourceFile()), name: memberName(m.name) ?? key.getText() });
  }

  // ### What the code calls

  private isOfLibrary(n: ts.CallExpression | ts.NewExpression): boolean {
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    return d !== undefined && !this.p.names.isInside(d);
  }

  read(n: ts.Node, from: Owner): void {
    if (!(ts.isCallExpression(n) || ts.isNewExpression(n)) || isRequire(n as ts.Node)) return;
    if (!this.below.length && !this.kept.length && !this.asked.length) return;
    if (ts.isNewExpression(n) || n.expression.kind === ts.SyntaxKind.SuperKeyword) this.made(n, from);
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    if (!d || this.p.names.isInside(d)) return;
    const f = bare(n.expression);
    const of = this.p.names.module(d.getSourceFile());
    const method = ts.isPropertyAccessExpression(f) ? f : undefined;
    if (method) this.method(n, method, of, from);
    if (of !== "js") for (const a of n.arguments ?? []) for (const c of this.fits(a)) if (c.ofPackage) this.run(c, undefined, a, from);
    if (this.asked.length) this.bySymbol(n, method, of, from);
  }

  /** The constructor of the library runs methods of the new object. */
  private made(n: ts.CallExpression | ts.NewExpression, from: Owner): void {
    const t = this.p.checker.getTypeAtLocation(ts.isNewExpression(n) ? n : n.expression);
    const own = ts.isNewExpression(n) ? t : (t.getConstructSignatures()[0]?.getReturnType() ?? t);
    for (const c of this.below) {
      // `new C()` is a `C`, and what `super()` makes can be each class below.
      if (ts.isNewExpression(n) ? c.type.symbol !== own.symbol : !around(n, c.made)) continue;
      if (c.ofPackage) this.run(c, undefined, n, from);
      else if (n.arguments?.length) for (const b of c.bases) if (Object.hasOwn(fillsWith, b)) this.run(c, fillsWith[b], n, from);
    }
  }

  private method(n: ts.CallExpression | ts.NewExpression, f: ts.PropertyAccessExpression, of: string, from: Owner): void {
    const name = f.name.text;
    if (Object.hasOwn(raises, name)) this.raised(n, f, raises[name]!, from);
    if (!this.below.length) return;
    for (const c of this.fits(f.expression)) {
      if (of !== "js") { if (c.ofPackage) this.run(c, undefined, f, from); continue; }
      if (!/^to(Locale)?String$/.test(name)) for (const b of c.bases) if (Object.hasOwn(runsOwn, b)) this.run(c, runsOwn[b], f, from);
      if (makesSame.test(name) && (c.bases.has("Array") || c.bases.has("Promise")) && !c.made.members.some((m) => memberName(m.name) === "@@species")) {
        for (const m of c.made.members) if (ts.isConstructorDeclaration(m) && m.body) this.p.link(from, "uses", this.p.declared(m), f);
      }
    }
    // `"a".replace(x, "b")`
    const [pattern] = n.arguments ?? [];
    if (of === "js" && pattern && ofPattern.test(name)) for (const c of this.fits(pattern)) if (c.bases.has("RegExp")) this.run(c, runsOwn["RegExp"], f, from);
  }

  private run(c: Below, only: readonly string[] | undefined, node: ts.Node, from: Owner): void {
    for (const [name, all] of c.replaces) if (!only || only.includes(name)) for (const d of all) this.p.link(from, "uses", this.p.declared(d), node);
  }

  /** The classes that a value can have. */
  private fits(e: ts.Expression): readonly Below[] {
    const { checker } = this.p;
    const t = checker.getNonNullableType(checker.getTypeAtLocation(e));
    if (!this.below.length || !(t.flags & (ts.TypeFlags.Object | ts.TypeFlags.UnionOrIntersection | ts.TypeFlags.TypeParameter)) || isFunction(t)) return [];
    let all = this.fitting.get(t);
    if (!all) {
      // `class P<T> extends Promise<T>` is no `Promise<number>` before `T` is known.
      const isBase = (c: Below, x: ts.Type): boolean => c.made.typeParameters !== undefined && x.symbol !== undefined && (c.bases.has(x.symbol.name) || c.type.symbol === x.symbol);
      const parts = (t.isUnion() ? t.types : [t]).map((x) => checker.getApparentType(x)).filter((x) => checker.getPropertiesOfType(x).length > 0);
      this.fitting.set(t, (all = this.below.filter((c) => parts.some((x) => x === c.type || isBase(c, x) || checker.isTypeAssignableTo(c.type, x)))));
    }
    return all;
  }

  // ### Events

  private raised(n: ts.CallExpression | ts.NewExpression, f: ts.PropertyAccessExpression, events: readonly string[], from: Owner): void {
    if (!this.kept.length) return;
    const { checker } = this.p;
    let by = checker.getTypeAtLocation(f.expression);
    const signal = f.name.text === "abort" ? checker.getPropertyOfType(by, "signal") : undefined;
    if (signal) by = checker.getTypeOfSymbol(signal);
    let all = this.listening.get(by);
    if (!all) this.listening.set(by, (all = this.kept.filter((k) => checker.isTypeAssignableTo(k.by, by) || checker.isTypeAssignableTo(by, k.by))));
    const key = events.length ? undefined : this.key(n.arguments?.[0]);
    for (const k of all) if (k.key === undefined || (events.length ? events.includes(k.key) : key === undefined || key === k.key)) this.p.link(from, "uses", this.p.functions(k.value), f);
  }

  /** The name of an event: `"a"` or `new Event("a")`. */
  private key(e: ts.Expression | undefined): string | undefined {
    const x = e && bare(e);
    const text = x && ts.isNewExpression(x) ? x.arguments?.[0] : x;
    const t = text && this.p.checker.getTypeAtLocation(text);
    return t?.isStringLiteral() ? t.value : undefined;
  }

  // ### Symbols of a library

  private bySymbol(n: ts.CallExpression | ts.NewExpression, method: ts.PropertyAccessExpression | undefined, of: string, from: Owner): void {
    const { checker } = this.p;
    const shows = method !== undefined && prints.test(method.name.text) && ts.isIdentifier(method.expression) && method.expression.text === "console";
    const inspects = shows || /^(inspect|format)$/.test(method?.name.text ?? bare(n.expression).getText());
    for (const s of this.asked) {
      if (s.of === "" || shows ? !inspects : s.of !== of) continue;
      for (const a of n.arguments ?? []) {
        const t = checker.getNonNullableType(checker.getTypeAtLocation(bare(a)));
        if (this.p.isUnknown(t)) this.p.unknown(from, { kind: "code named", words: [s.name] }, `${this.p.at(a)} gives ${a.getText().replace(/\s+/g, " ").slice(0, 40)} to a library, and nobody knows what that is`, "itself");
        else if (t.flags & (ts.TypeFlags.Object | ts.TypeFlags.UnionOrIntersection) && (t.isUnion() ? t.types : [t]).some((x) => x.flags & ts.TypeFlags.Object && checker.isTypeAssignableTo(s.holder, x))) this.p.link(from, "uses", this.p.declared(s.member), a);
      }
    }
  }
}

const isFunction = (t: ts.Type): boolean => t.getCallSignatures().length > 0;

function around(n: ts.Node, c: ts.Node): boolean {
  for (let up = n.parent; !ts.isSourceFile(up); up = up.parent) if (ts.isClassLike(up)) return up === c;
  return false;
}
