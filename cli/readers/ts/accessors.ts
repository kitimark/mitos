// Getters and setters behind a member that says nothing of them. `Object.defineProperty(o, key, { get })` can fill it under a key that only the
// callers name, and a descriptor can be copied from another object.
import ts from "typescript";
import { bare, memberName, whole } from "./names.js";
import { setOf } from "./out.js";
import type { Owner, Program } from "./program.js";

/** `words` of the members that get the functions, and the types of the objects that have them. Without types nobody says which objects. */
interface Installed { words: Set<string>; on: ts.Type[] | undefined; values: () => Owner; node: ts.Node; plain: boolean; dynamic: boolean }

const library = (e: ts.Expression): string => (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression) ? `${e.expression.text}.${e.name.text}` : "");

export class Accessors {
  private readonly calls = new Map<string, (ts.CallExpression | ts.NewExpression)[]>();
  private readonly own = new Map<string, ts.AccessorDeclaration[]>();
  private readonly all: Installed[] = [];

  /** The names are known before the code is read, because only then somebody says who reads such a member. */
  constructor(private readonly p: Program) {
    const makes: ts.CallExpression[] = [];
    const visit = (n: ts.Node): void => {
      if (ts.isCallExpression(n) || ts.isNewExpression(n)) {
        const f = bare(n.expression);
        const name = ts.isIdentifier(f) ? f.text : ts.isPropertyAccessExpression(f) ? f.name.text : undefined;
        if (name !== undefined && n.arguments?.length) push(this.calls, name, n);
        if (ts.isCallExpression(n) && name !== undefined && /^(defineProperty|defineProperties|create|getOwnPropertyDescriptors?|__define[GS]etter__)$/.test(name)) makes.push(n);
      }
      if (ts.isAccessor(n)) { const name = memberName(n.name); if (name !== undefined) push(this.own, name, n); }
      ts.forEachChild(n, visit);
    };
    for (const sf of p.program.getSourceFiles()) if (p.names.isInside(sf)) visit(sf);
    for (const n of makes) this.made(n);
    for (const x of this.all) for (const w of x.words) p.accessors.add(w);
  }

  private made(n: ts.CallExpression): void {
    const f = bare(n.expression);
    const [first, second, third] = n.arguments;
    if (!first) return;
    if (/\.getOwnPropertyDescriptors?$/.test(library(f))) return this.copied(n, first);
    if (/^(Object|Reflect)\.defineProperty$/.test(library(f))) {
      if (!second || !third) return;
      const on = this.types(first);
      const words = this.words(second) ?? (on && new Set(on.flatMap((t) => this.p.checker.getPropertiesOfType(t).map((s) => s.name))));
      if (!words) return;
      for (const word of ["get", "set", "value"]) this.install(words, on, this.held(third), word, n, !ts.isStringLiteralLike(bare(second)));
    } else if (/^Object\.(defineProperties|create)$/.test(library(f)) && second) {
      const all = this.held(second);
      const on = library(f) === "Object.create" ? undefined : this.types(first);
      if (ts.isObjectLiteralExpression(all)) for (const m of all.properties) {
        if (!ts.isPropertyAssignment(m)) continue;
        const name = memberName(m.name);
        const words = ts.isComputedPropertyName(m.name) ? this.words(m.name.expression) : name !== undefined ? new Set([name]) : undefined;
        if (words) for (const word of ["get", "set", "value"]) this.install(words, on, this.held(m.initializer), word, n, ts.isComputedPropertyName(m.name));
      }
    } else if (ts.isPropertyAccessExpression(f) && f.name.text.startsWith("__define") && second) {
      const words = this.words(first);
      if (words) this.all.push({ words, on: this.types(f.expression), values: () => this.p.functions(second), node: n, plain: true, dynamic: true });
    }
  }

  private install(words: Set<string>, on: ts.Type[] | undefined, e: ts.Expression, word: string, node: ts.Node, dynamic: boolean): void {
    const { p } = this;
    const s = p.checker.getPropertyOfType(p.checker.getTypeAtLocation(e), word);
    const inside = s?.declarations?.filter((m) => p.names.isInside(m)) ?? [];
    if (!s || !inside.length || (word === "value" && !p.callable(p.checker.getTypeOfSymbol(s)))) return;
    const values = (): Owner => inside.flatMap((m) => (ts.isPropertyAssignment(m) ? p.functions(m.initializer) : ts.isShorthandPropertyAssignment(m) ? p.functions(m.name) : p.declared(m)));
    this.all.push({ words, on, values, node, plain: word !== "value", dynamic });
  }

  /** `Object.getOwnPropertyDescriptors(b)`: each getter of `b` can go to another object, and nobody says to which. */
  private copied(n: ts.CallExpression, from: ts.Expression): void {
    const on = this.types(from);
    const own = on?.flatMap((t) => this.p.checker.getPropertiesOfType(t).flatMap((s) => s.declarations?.filter(ts.isAccessor) ?? []));
    for (const d of own ?? [...this.own.values()].flat()) {
      const name = memberName(d.name);
      if (name !== undefined && this.p.names.isInside(d)) this.all.push({ words: new Set([name]), on: undefined, values: () => this.p.declared(d), node: n, plain: true, dynamic: true });
    }
  }

  /** The object that is written for a constant. */
  private held(e: ts.Expression): ts.Expression {
    const b = bare(e);
    const d = ts.isIdentifier(b) ? this.p.meaning(b).symbol?.valueDeclaration : undefined;
    return d && ts.isVariableDeclaration(d) && d.initializer ? bare(d.initializer) : b;
  }

  /** What the callers give for a parameter, or for `key` of a parameter `{ key }`, or nothing if this is none or nobody calls it by its name. */
  private given(e: ts.Expression): ts.Expression[] | undefined {
    const at = ts.isPropertyAccessExpression(e) ? bare(e.expression) : e;
    const own = ts.isIdentifier(at) ? this.p.meaning(at).symbol?.valueDeclaration : undefined;
    const isPart = own !== undefined && ts.isBindingElement(own) && ts.isObjectBindingPattern(own.parent) && ts.isParameter(own.parent.parent);
    const part = isPart ? memberName((own as ts.BindingElement).propertyName ?? ((own as ts.BindingElement).name as ts.Identifier)) : ts.isPropertyAccessExpression(e) ? e.name.text : undefined;
    const all = this.arguments(isPart ? (own as ts.BindingElement).parent.parent as ts.ParameterDeclaration : own);
    if (part === undefined || !all) return all;
    const parts = all.map((a) => {
      const o = this.held(a);
      const m = ts.isObjectLiteralExpression(o) ? o.properties.find((x) => memberName(x.name) === part) : undefined;
      return m && ts.isPropertyAssignment(m) ? m.initializer : m && ts.isShorthandPropertyAssignment(m) ? m.name : undefined;
    });
    return parts.every((x) => x !== undefined) ? parts : undefined;
  }

  private arguments(d: ts.Declaration | undefined): ts.Expression[] | undefined {
    if (!d || !ts.isParameter(d) || d.dotDotDotToken) return undefined;
    const f = d.parent;
    const at = this.p.parametersOf(f).indexOf(d);
    const named = (ts.isConstructorDeclaration(f) ? f.parent.name : f.name) ?? (ts.isVariableDeclaration(whole(f as unknown as ts.Expression).parent) ? (whole(f as unknown as ts.Expression).parent as ts.VariableDeclaration).name : undefined);
    const name = named && memberName(named as ts.PropertyName);
    if (at < 0 || name === undefined) return undefined;
    const all = (this.calls.get(name) ?? []).filter((c) => {
      const to = this.p.checker.getResolvedSignature(c)?.declaration;
      return to === f || (to !== undefined && to.parent === f.parent && ts.isFunctionLike(to) && to.name?.getText() === name);
    });
    const values = all.flatMap((c) => c.arguments?.[at] ?? (d.initializer ? [d.initializer] : []));
    return values.length ? values : undefined;
  }

  /** The types of the values that can be here, or nothing if one of them is not said. */
  private types(x: ts.Expression, seen = new Set<ts.Node>()): ts.Type[] | undefined {
    const e = bare(x);
    const { checker } = this.p;
    const t = checker.getNonNullableType(checker.getTypeAtLocation(e));
    const given = (t.flags & ts.TypeFlags.TypeParameter || !checker.getPropertiesOfType(t).length) && !seen.has(e) ? this.given(e) : undefined;
    seen.add(e);
    if (given) {
      const all = given.map((a) => this.types(a, seen));
      return all.every((a) => a !== undefined) ? all.flat() : undefined;
    }
    const real = t.flags & ts.TypeFlags.Instantiable ? checker.getBaseConstraintOfType(t) : t;
    return real && checker.getPropertiesOfType(real).length ? [real] : undefined;
  }

  /** The texts that a key can be, or nothing if nobody says them. */
  private words(x: ts.Expression, seen = new Set<ts.Node>()): Set<string> | undefined {
    const e = bare(x);
    if (seen.has(e)) return new Set();
    seen.add(e);
    const { checker } = this.p;
    const join = (all: readonly ts.Expression[]): Set<string> | undefined => {
      const each = all.map((a) => this.words(a, seen));
      return each.every((s) => s !== undefined) ? new Set(each.flatMap((s) => [...s])) : undefined;
    };
    const t = checker.getTypeAtLocation(e);
    const parts = t.isUnion() ? t.types : [t];
    if (parts.every((y) => y.isStringLiteral())) return new Set(parts.map((y) => y.value));
    if (parts.every((y) => y.flags & ts.TypeFlags.UniqueESSymbol)) return new Set(parts.map((y) => "@@" + y.symbol.name));
    const given = this.given(e);
    if (given) return join(given);
    const d = ts.isIdentifier(e) ? this.p.meaning(e).symbol?.valueDeclaration : undefined;
    if (d && ts.isVariableDeclaration(d)) {
      const loop = d.parent.parent;
      if (ts.isForInStatement(loop)) return this.members(loop.expression);
      if (ts.isForOfStatement(loop)) {
        const list = this.held(loop.expression);
        if (ts.isArrayLiteralExpression(list)) return join(list.elements);
        return ts.isCallExpression(list) && list.arguments[0] && /^(Object\.(keys|getOwnPropertyNames)|Reflect\.ownKeys)$/.test(library(bare(list.expression))) ? this.members(list.arguments[0]) : undefined;
      }
      if (ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const && d.initializer) return this.words(d.initializer, seen);
    }
    // `K extends "a" | "b"`
    const limit = t.flags & ts.TypeFlags.Instantiable ? checker.getBaseConstraintOfType(t) : undefined;
    const limits = limit?.isUnion() ? limit.types : limit ? [limit] : [];
    return limits.length && limits.every((y) => y.isStringLiteral()) ? new Set(limits.map((y) => y.value)) : undefined;
  }

  private members(e: ts.Expression): Set<string> | undefined {
    const on = this.types(e);
    return on && new Set(on.flatMap((t) => this.p.checker.getPropertiesOfType(t).map((s) => s.name)));
  }

  /** Who reads a member that can get such a function runs it. */
  link(): void {
    if (!this.all.length) return;
    const { p } = this;
    const words = new Set(this.all.flatMap((x) => [...x.words]));
    const places = new Map<string, ts.Declaration[]>();
    const visit = (n: ts.Node): void => {
      if (ts.isTypeElement(n) || ts.isPropertyDeclaration(n) || ts.isMethodDeclaration(n) || ts.isPropertyAssignment(n) || ts.isShorthandPropertyAssignment(n) || (ts.isParameter(n) && ts.isParameterPropertyDeclaration(n, n.parent))) {
        const name = memberName(n.name as ts.PropertyName | undefined)?.replace(/^\[(.*)\]$/, "@@$1");
        if (name !== undefined && words.has(name)) push(places, name, n);
      }
      ts.forEachChild(n, visit);
    };
    for (const sf of p.program.getSourceFiles()) if (p.names.isInside(sf)) visit(sf);
    for (const x of this.all) {
      const values = x.values();
      if (!values.length) continue;
      // `x.size` of an `any` can mean it too.
      if (x.dynamic) for (const word of x.words) for (const v of values) setOf(p.out.exportedAs, word).add(v);
      for (const word of x.words) {
        const said = x.on?.map((t) => p.byWord(t, word)?.declarations ?? []);
        for (const d of said?.every((ds) => ds.length) ? said.flat() : (places.get(word) ?? [])) {
          if (!p.names.isInside(d)) continue;
          const s = p.checker.getSymbolAtLocation(ts.getNameOfDeclaration(d) ?? d);
          if (p.isSilent(d, s)) { if (x.plain) p.standsAt(d, values, x.node); }
          else if (p.isCode(d, s)) { p.canBe(d, values, x.node); for (const v of values) p.out.taken.add(v); }
        }
      }
    }
  }
}

function push<V>(map: Map<string, V[]>, key: string, value: V): void {
  const list = map.get(key);
  if (list) list.push(value);
  else map.set(key, [value]);
}
