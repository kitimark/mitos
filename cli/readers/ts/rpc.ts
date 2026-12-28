// The operations of Connect, by what `protoc-gen-es` v2 writes above each method of a service.
import ts from "typescript";
import { bare, holdsFunction, isFunctionValue } from "./names.js";
import type { Program } from "./program.js";

/** `shop.Orders/Get`, if this declares a member of a service. */
export function operationAt(d: ts.Node): string | undefined {
  if (!ts.isPropertySignature(d)) return undefined;
  const tag = ts.getJSDocTags(d).find((t) => t.tagName.text === "generated");
  const m = /^from rpc ([\w.]+)\.(\w+)$/.exec((ts.getTextOfJSDocComment(tag?.comment) ?? "").trim());
  return m ? `${m[1]}/${m[2]}` : undefined;
}

/** The operations that this member of a client or of a service stands for. It is one, unless the type is a union. */
export const operationsOf = (s: ts.Symbol): string[] => (s.declarations ?? []).flatMap((d) => operationAt(d) ?? []);

/** The operations of a service, by the name that the client gives each. */
function membersOf(checker: ts.TypeChecker, service: ts.Type): Map<string, string> {
  const methods = service.getProperty("method");
  const all = new Map<string, string>();
  if (methods) for (const p of checker.getPropertiesOfType(checker.getTypeOfSymbol(methods))) for (const op of operationsOf(p)) all.set(p.name, op);
  return all;
}

/** The object or the class that a value was made from, through constants. */
function origin(p: Program, value: ts.Expression, depth = 5): ts.Expression {
  const e = bare(value);
  const d = ts.isIdentifier(e) && depth > 0 ? p.meaning(e).symbol?.declarations?.[0] : undefined;
  return d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const ? origin(p, d.initializer, depth - 1) : e;
}

/** What `router.service(Orders, orders)` and `router.rpc(Orders.method.get, get)` register. */
export function register(p: Program, node: ts.CallExpression): void {
  const f = bare(node.expression);
  if (!ts.isPropertyAccessExpression(f) || (f.name.text !== "service" && f.name.text !== "rpc")) return;
  const hole = (why: string, op?: string): void => p.out.hole("serves", undefined, why, op === undefined ? {} : { to: op });
  if (p.isAny(p.checker.getTypeAtLocation(f))) hole(`${p.at(node)} calls ${f.name.text} of a value whose type is any, and that can register a service`);
  const d = p.checker.getSymbolAtLocation(f.name)?.declarations?.[0];
  if (!d || p.names.module(d.getSourceFile()) !== "@connectrpc/connect") return;
  const [what, value] = node.arguments;
  if (!what || !value) return hole(`${p.at(node)} registers a service in a way that is not read`);
  const serve = (op: string, functions: readonly ts.Node[]): void => {
    if (!functions.length) hole(`${p.at(value)} registers a value that does not show what serves ${op}`, op);
    for (const g of functions) p.link(p.names.of(g), "serves", op, g);
  };
  const e = origin(p, value);
  if (f.name.text === "rpc") {
    const described = p.named(bare(what));
    const operations = described ? operationsOf(described) : [];
    if (!operations.length) hole(`${p.at(node)} registers an operation whose name is computed`);
    for (const op of operations) serve(op, isFunctionValue(e) ? [e] : p.code(p.named(e)));
    return;
  }
  const operations = membersOf(p.checker, p.checker.getTypeAtLocation(what));
  if (!operations.size) return hole(`${p.at(node)} registers a service that is not read`);
  const t = p.checker.getTypeAtLocation(e);
  for (const [name, op] of operations) {
    const member = p.isAny(t) ? undefined : p.checker.getPropertyOfType(t, name);
    // An object without this member does not serve it. A type that only says what fits does not tell.
    if (!member && (ts.isObjectLiteralExpression(e) || ts.isNewExpression(e)) && !p.isAny(t)) continue;
    serve(op, (member?.declarations ?? []).flatMap((m) => implementation(p, m)));
  }
}

/** The function in a member of an object. `{ get: orders.get }` names it. */
function implementation(p: Program, m: ts.Declaration): ts.Node[] {
  if (ts.isShorthandPropertyAssignment(m)) return p.code(p.named(m.name));
  if (ts.isPropertyAssignment(m)) return holdsFunction(m.initializer) ? [m] : p.code(p.named(bare(m.initializer)));
  const holds = ts.isMethodDeclaration(m) || ts.isAccessor(m) ? m.body : ts.isPropertyDeclaration(m) ? m.initializer : undefined;
  return holds ? [m] : [];
}
