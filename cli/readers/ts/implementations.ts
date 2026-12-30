// From each member that a caller sees to the members of classes and objects that can stand behind it.
import ts from "typescript";
import { bare, isAssignment, memberName, whole } from "./names.js";
import { setOf } from "./out.js";
import type { Owner, Program } from "./program.js";
import { operationsOf } from "./rpc.js";

/** An interface, a class or a type with members. */
interface Shape {
  node: ts.Node;
  type: ts.Type;
  generic: boolean;
  /** What `new` gives, if this is the class itself with its static members. */
  made?: ts.Type;
}
interface Seen { member: ts.Declaration; shape: Shape }
/** `to` is the code that the member holds. A function without a name gets one only if it is asked for. A literal has no declared type, and its type is only asked for if a name fits. */
interface Held { member: ts.Declaration; to: () => Owner; in: { node: ts.ClassLikeDeclaration; shape: Shape } | { node: ts.ObjectLiteralExpression } }

function push<V>(map: Map<string, V[]>, key: string, value: V): void {
  const list = map.get(key);
  if (list) list.push(value);
  else map.set(key, [value]);
}

export function implementations(p: Program): void {
  const { checker } = p;
  const seen = new Map<string, Seen[]>();
  const held = new Map<string, Held[]>();
  const holds = (m: ts.ClassElement | ts.TypeElement | ts.ObjectLiteralElementLike): boolean => {
    if (ts.isMethodDeclaration(m) || ts.isMethodSignature(m) || ts.isAccessor(m)) return true;
    const s = m.name && checker.getSymbolAtLocation(m.name);
    return s !== undefined && p.callable(checker.getTypeOfSymbol(s));
  };
  const shapeOf = (n: ts.InterfaceDeclaration | ts.TypeAliasDeclaration | ts.ClassLikeDeclaration): Shape | undefined => {
    const s = n.name && checker.getSymbolAtLocation(n.name);
    // `module.exports = class { … }` has no name. What `new` gives is its type.
    const type = s ? checker.getDeclaredTypeOfSymbol(s) : checker.getTypeAtLocation(n).getConstructSignatures()[0]?.getReturnType();
    return type && { node: n, type, generic: (n.typeParameters?.length ?? 0) > 0 };
  };
  const members = (n: ts.Node, shape: Shape, list: readonly (ts.ClassElement | ts.TypeElement)[]): void => {
    for (const m of list) {
      const name = memberName(m.name);
      if (name === undefined || ((ts.getCombinedModifierFlags(m) & ts.ModifierFlags.Static) !== 0) !== (shape.made !== undefined) || !holds(m)) continue;
      push(seen, name, { member: m, shape });
      if (ts.isClassLike(n)) push(held, name, { member: m, to: () => p.declared(m), in: { node: n, shape } });
    }
  };
  const visit = (n: ts.Node): void => {
    if (ts.isInterfaceDeclaration(n) || ts.isClassLike(n)) {
      const shape = shapeOf(n);
      if (shape) members(n, shape, n.members);
      if (shape && ts.isClassLike(n)) {
        // `use(k: typeof K)` can get another class with the same static members.
        const s = n.name && checker.getSymbolAtLocation(n.name);
        members(n, { node: n, type: s ? checker.getTypeOfSymbol(s) : checker.getTypeAtLocation(n), generic: shape.generic, made: shape.type }, n.members);
        for (const c of n.members.filter(ts.isConstructorDeclaration)) {
          for (const m of c.parameters) {
            if (ts.isParameterPropertyDeclaration(m, c) && ts.isIdentifier(m.name) && p.isCode(m, checker.getSymbolAtLocation(m.name))) push(held, m.name.text, { member: m, to: () => p.names.of(m), in: { node: n, shape } });
          }
        }
      }
    } else if (ts.isTypeAliasDeclaration(n) && ts.isTypeLiteralNode(n.type)) {
      const shape = shapeOf(n);
      if (shape) members(n, shape, n.type.members);
    } else if (ts.isTypeLiteralNode(n) && (ts.isAsExpression(n.parent) || ts.isTypeAssertionExpression(n.parent))) {
      // `(x as { get(): void }).get()`: only the type says what `x` can be.
      members(n, { node: n, type: checker.getTypeFromTypeNode(n), generic: false }, n.members);
    } else if (ts.isObjectLiteralExpression(n)) {
      for (const m of n.properties) {
        const name = memberName(m.name);
        if (name === undefined || !holds(m)) continue;
        const to = (): Owner => (ts.isPropertyAssignment(m) ? p.functions(m.initializer) : ts.isShorthandPropertyAssignment(m) ? p.functions(m.name) : p.declared(m));
        push(held, name, { member: m, to, in: { node: n } });
      }
    }
    ts.forEachChild(n, visit);
  };
  for (const sf of p.program.getSourceFiles()) if (p.names.isInside(sf)) visit(sf);
  for (const m of p.dynamic) {
    if (!ts.isClassElement(m) && !ts.isTypeElement(m)) continue;
    const n = ts.isTypeLiteralNode(m.parent) ? m.parent.parent : m.parent;
    const shape = ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n) || ts.isClassLike(n) ? shapeOf(n) : undefined;
    const name = memberName(m.name);
    if (shape && name !== undefined) push(seen, name, { member: m, shape });
  }

  // `view({ on: f })` with `view(p: { on(): void })`: the member has no name of its own, so nobody looks for what fits it.
  for (const [name, all] of held) {
    for (const h of all) {
      if ("shape" in h.in) continue;
      for (const [d, s] of wants(p, h.in.node).flatMap((t) => { const s = checker.getPropertyOfType(t, name); return s?.declarations?.map((d) => [d, s] as const) ?? []; })) {
        if (d === h.member || !p.names.isInside(d) || p.names.hasOwn(d) || !ts.isTypeElement(d) || !p.isCode(d, s)) continue;
        const to = h.to();
        p.canBe(d, to, h.member);
        for (const b of to) p.out.taken.add(b);
      }
    }
  }
  const lines = new Map<ts.Type, Set<ts.Symbol>>();
  const above = (t: ts.Type): Set<ts.Symbol> => {
    let l = lines.get(t);
    if (!l) lines.set(t, (l = lineage(p, t)));
    return l;
  };
  /** Whether both come from one class, and `other` does not extend `own`. */
  const isBeside = (other: ts.Type, own: ts.Type): boolean => !above(other).has(own.symbol) && [...above(own)].some((c) => above(other).has(c));
  /** Two classes that have nothing to do with each other but the names of their members. A value of the one that lands where the other is
   * asked for is found there, by `flow.ts`. */
  const isApart = (h: Held, s: Seen): boolean => {
    if (!("shape" in h.in) || !ts.isClassLike(s.shape.node)) return false;
    // A value of it went where no type follows it, so it can be anywhere that it fits.
    const { type } = h.in.shape;
    if (type.symbol && p.isHidden(type.symbol, type)) return false;
    const own = above(s.shape.made ?? s.shape.type);
    const all = [h.in.shape.made ?? h.in.shape.type, ...(h.in.node.heritageClauses ?? []).flatMap((c) => (c.token === ts.SyntaxKind.ImplementsKeyword ? c.types.map((t) => checker.getTypeAtLocation(t)) : []))];
    return !all.some((t) => [...above(t)].some((c) => own.has(c)));
  };
  for (const [name, all] of held) {
    for (const s of seen.get(name) ?? []) {
      for (const h of all) {
        if (h.in.node === s.shape.node || isApart(h, s) || !fits(checker, h, s, name)) continue;
        // The code of `Own.get` is not that of `Base.get`, which it replaces, and not that of another class below `Base`. But to the type
        // checker a `Base` can stand where an `Own` is asked for, so who calls `get` of an `Own` can run each of them. A field with
        // `declare` replaces nothing.
        if ("shape" in h.in && !(ts.getCombinedModifierFlags(s.member) & ts.ModifierFlags.Ambient) && p.names.hasOwn(s.member) && p.names.hasOwn(h.member) && isBeside(h.in.shape.made ?? h.in.shape.type, s.shape.made ?? s.shape.type)) {
          for (const a of p.names.of(s.member)) for (const b of p.names.of(h.member)) setOf(p.out.beside, a).add(b);
          for (const b of p.names.of(h.member)) p.out.taken.add(b);
          continue;
        }
        const to = h.to();
        p.canBe(s.member, to, h.member, true);
        // Who calls the member hands over its parameters there, and these lead on.
        if (ts.isMethodSignature(s.member) && ts.isMethodDeclaration(h.member)) p.parametersFrom(s.member, h.member, h.member);
        else for (const b of to) if (p.names.of(s.member).some((a) => a !== b)) p.out.taken.add(b);
      }
    }
  }
  // A client of Connect can stand behind an interface too, and it has no code of its own.
  for (const client of p.clients) {
    for (const m of checker.getPropertiesOfType(client)) {
      for (const s of seen.get(m.name) ?? []) {
        if (s.shape.generic || !checker.isTypeAssignableTo(client, s.shape.type)) continue;
        for (const op of operationsOf(p, m)) p.link(p.names.of(s.member), "sends", op, s.member);
      }
    }
  }
}

/** The classes that a class extends, and itself. */
function lineage(p: Program, t: ts.Type, all = new Set<ts.Symbol>()): Set<ts.Symbol> {
  if (t.isIntersection()) {
    for (const x of t.types) lineage(p, x, all);
    return all;
  }
  const c = (t as ts.TypeReference).target ?? t;
  if (!c.isClassOrInterface() || all.has(c.symbol)) return all;
  if (c.symbol.flags & ts.SymbolFlags.Class) all.add(c.symbol);
  for (const b of p.checker.getBaseTypes(c)) lineage(p, b, all);
  return all;
}

/** The types that are asked for where an object stands. For a type parameter, `T extends { on(): void }`, this is what it has to be. */
function wants(p: Program, e: ts.ObjectLiteralExpression): ts.Type[] {
  const { checker } = p;
  const want = checker.getContextualType(e);
  const all = want ? [want] : [];
  const n = whole(e);
  const call = n.parent;
  if (ts.isCallExpression(call) || ts.isNewExpression(call)) {
    const d = checker.getResolvedSignature(call)?.declaration;
    const to = d && !ts.isJSDocSignature(d) ? p.parametersOf(d)[call.arguments?.findIndex((a) => a === n) ?? -1] : undefined;
    const t = to && checker.getTypeAtLocation(to);
    if (t && t.flags & ts.TypeFlags.TypeParameter) all.push(t);
  }
  return all.map((t) => checker.getApparentType(checker.getNonNullableType(t)));
}

/** Before there were classes, `inherits(Dog, Animal)` or `Dog.prototype = Object.create(Animal.prototype)` said this. */
export function inheritance(p: Program, sf: ts.SourceFile): void {
  const isPrototype = (e: ts.Expression | undefined): ts.Expression | undefined => {
    const b = e && bare(e);
    return b && ts.isPropertyAccessExpression(b) && b.name.text === "prototype" ? b.expression : undefined;
  };
  const pair = (sub: ts.Expression | undefined, base: ts.Expression | undefined): void => {
    if (!sub || !base) return;
    for (const a of p.code(p.named(bare(base)))) for (const b of p.code(p.named(bare(sub)))) for (const x of p.names.of(a)) for (const y of p.names.of(b)) setOf(p.out.subclasses, x).add(y);
  };
  const visit = (n: ts.Node): void => {
    if (ts.isCallExpression(n)) {
      const f = bare(n.expression);
      const name = ts.isIdentifier(f) ? f.text : ts.isPropertyAccessExpression(f) ? f.name.text : "";
      const [a, b] = n.arguments;
      if (/^_?inherits?(Loose)?$/i.test(name)) pair(a, b);
      if (name === "setPrototypeOf") pair(isPrototype(a), isPrototype(b));
    } else if (isAssignment(n)) {
      const left = bare(n.left);
      const right = bare(n.right);
      if (ts.isPropertyAccessExpression(left) && left.name.text === "__proto__") pair(isPrototype(left.expression), isPrototype(right));
      const sub = isPrototype(left);
      if (sub && ts.isNewExpression(right)) pair(sub, right.expression);
      if (sub && ts.isCallExpression(right)) pair(sub, isPrototype(right.arguments[0]));
    }
    ts.forEachChild(n, visit);
  };
  visit(sf);
}

/** Whether the class or the object can be where the type is asked for. */
function fits(checker: ts.TypeChecker, h: Held, s: Seen, name: string): boolean {
  const literal = "shape" in h.in ? undefined : h.in.node;
  if (literal && ts.isObjectLiteralExpression(literal)) {
    const want = checker.getContextualType(literal);
    if (want && checker.getPropertyOfType(checker.getNonNullableType(want), name)?.declarations?.includes(s.member)) return true;
  }
  // A class can implement a type that is made from the interface, such as `Partial<Api>`.
  if ("shape" in h.in && h.in.node.heritageClauses?.some((c) => c.token === ts.SyntaxKind.ImplementsKeyword && c.types.some((t) =>
    checker.getPropertyOfType(checker.getTypeAtLocation(t), name)?.declarations?.includes(s.member)))) return true;
  const type = "shape" in h.in ? h.in.shape.type : checker.getTypeAtLocation(h.in.node);
  const generic = s.shape.generic || ("shape" in h.in && h.in.shape.generic);
  if (!generic) {
    if (checker.isTypeAssignableTo(type, s.shape.type)) return true;
    if (!literal) return false;
  }
  // Before it is known what the parameters are, the names of the members have to do. A literal is also asked member by member,
  // because it can have more of them than the interface.
  return checker.getPropertiesOfType(s.shape.type).every((want) => {
    if (want.flags & ts.SymbolFlags.Optional) return true;
    const has = checker.getPropertyOfType(type, want.name);
    return has !== undefined && (generic || checker.isTypeAssignableTo(checker.getTypeOfSymbol(has), checker.getTypeOfSymbol(want)));
  });
}
