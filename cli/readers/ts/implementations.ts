// From each member that a caller sees to the members of classes and objects that can stand behind it.
import ts from "typescript";
import { memberName } from "./names.js";
import type { Owner, Program } from "./program.js";
import { operationsOf } from "./rpc.js";

/** An interface, a class or a type with members. */
interface Shape { node: ts.Node; type: ts.Type; generic: boolean }
interface Seen { member: ts.Declaration; shape: Shape }
/** `to` is the code that the member holds. A literal has no declared type, and its type is only asked for if a name fits. */
interface Held { member: ts.Declaration; to: Owner; in: { node: ts.ClassDeclaration; shape: Shape } | { node: ts.ObjectLiteralExpression } }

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
    return s && { node: n, type: checker.getDeclaredTypeOfSymbol(s), generic: (n.typeParameters?.length ?? 0) > 0 };
  };
  const members = (n: ts.Node, shape: Shape, list: readonly (ts.ClassElement | ts.TypeElement)[]): void => {
    for (const m of list) {
      const name = memberName(m.name);
      if (name === undefined || ts.getCombinedModifierFlags(m) & ts.ModifierFlags.Static || !holds(m)) continue;
      push(seen, name, { member: m, shape });
      if (ts.isClassDeclaration(n)) push(held, name, { member: m, to: p.names.of(m), in: { node: n, shape } });
    }
  };
  const visit = (n: ts.Node): void => {
    if (ts.isInterfaceDeclaration(n) || ts.isClassDeclaration(n)) {
      const shape = shapeOf(n);
      if (shape) members(n, shape, n.members);
      if (shape && ts.isClassDeclaration(n)) {
        for (const c of n.members.filter(ts.isConstructorDeclaration)) {
          for (const m of c.parameters) {
            if (ts.isParameterPropertyDeclaration(m, c) && ts.isIdentifier(m.name) && p.isCode(m, checker.getSymbolAtLocation(m.name))) push(held, m.name.text, { member: m, to: p.names.of(m), in: { node: n, shape } });
          }
        }
      }
    } else if (ts.isTypeAliasDeclaration(n) && ts.isTypeLiteralNode(n.type)) {
      const shape = shapeOf(n);
      if (shape) members(n, shape, n.type.members);
    } else if (ts.isObjectLiteralExpression(n)) {
      for (const m of n.properties) {
        const name = memberName(m.name);
        if (name === undefined || !holds(m)) continue;
        const own = p.names.of(m);
        const to = ts.isPropertyAssignment(m) ? p.functions(m.initializer, own) : ts.isShorthandPropertyAssignment(m) ? p.functions(m.name, own) : own;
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

  for (const [name, all] of held) {
    for (const s of seen.get(name) ?? []) {
      for (const h of all) {
        if (h.in.node === s.shape.node || !fits(checker, h, s, name)) continue;
        for (const a of p.names.of(s.member)) {
          for (const b of h.to) {
            if (a === b) continue;
            p.out.link("can-be", a, b, p.at(h.member));
            p.out.taken.add(b);
          }
        }
      }
    }
  }
  // A client of Connect can stand behind an interface too, and it has no code of its own.
  for (const client of p.clients) {
    for (const m of checker.getPropertiesOfType(client)) {
      for (const s of seen.get(m.name) ?? []) {
        if (s.shape.generic || !checker.isTypeAssignableTo(client, s.shape.type)) continue;
        for (const op of operationsOf(m)) p.link(p.names.of(s.member), "sends", op, s.member);
      }
    }
  }
}

/** Whether the class or the object can be where the type is asked for. */
function fits(checker: ts.TypeChecker, h: Held, s: Seen, name: string): boolean {
  const literal = "shape" in h.in ? undefined : h.in.node;
  if (literal && ts.isObjectLiteralExpression(literal)) {
    const want = checker.getContextualType(literal);
    if (want && checker.getPropertyOfType(checker.getNonNullableType(want), name)?.declarations?.includes(s.member)) return true;
  }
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
