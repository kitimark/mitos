// The operations of Connect, by what `protoc-gen-es` v2 writes above each method of a service.
import ts from "typescript";
import { bare, isFunction } from "./names.mjs";

/** `shop.Orders/Get`, if this member of a client or of a service stands for an operation. */
export function operationOf(symbol) {
  return (symbol.declarations ?? []).flatMap((d) => {
    if (!ts.isPropertySignature(d)) return [];
    const tag = ts.getJSDocTags(d).find((t) => t.tagName.text === "generated");
    const m = /^from rpc ([\w.]+)\.(\w+)$/.exec((ts.getTextOfJSDocComment(tag?.comment) ?? "").trim());
    return m ? [m[1] + "/" + m[2]] : [];
  });
}

/** The operations of a service, by the name that the client gives each. */
export function operationsOf(checker, type) {
  const methods = type.getProperty("method");
  const all = new Map();
  for (const p of methods ? checker.getPropertiesOfType(checker.getTypeOfSymbol(methods)) : []) for (const op of operationOf(p)) all.set(p.name, op);
  return all;
}

/** The object or the class that a value was made from, through constants. */
function made(p, e, depth = 5) {
  e = bare(e);
  if (e && ts.isIdentifier(e) && depth) {
    const d = p.symbol(e).symbol?.declarations?.[0];
    if (d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) return made(p, d.initializer, depth - 1);
  }
  return e;
}

/** Where the function is declared that an expression names. */
function functions(p, e) {
  e = bare(e);
  if (!ts.isIdentifier(e) && !ts.isPropertyAccessExpression(e)) return [];
  const { symbol } = p.symbol(ts.isIdentifier(e) ? e : e.name);
  return (symbol?.declarations ?? []).filter((d) => p.isCode(d, symbol));
}

/** What `router.service(Orders, orders)` and `router.rpc(Orders.method.get, get)` register. */
export function servedBy(p, node, f, from) {
  if (!ts.isPropertyAccessExpression(f) || (f.name.text !== "service" && f.name.text !== "rpc")) return;
  const d = p.checker.getSymbolAtLocation(f.name)?.declarations?.[0];
  if (!d || p.names.module(d.getSourceFile()) !== "@connectrpc/connect") return;
  const [what, value] = node.arguments;
  if (!what || !value) return p.hole(from, "serves", `${p.at(node)} registers a service in a way that is not read`, { any: true });
  const not = (op) => p.hole(from, "serves", `${p.at(value)} registers a value that does not show what serves ${op}`, { any: true, to: op });
  if (f.name.text === "rpc") {
    const m = bare(what);
    const s = ts.isPropertyAccessExpression(m) ? p.checker.getSymbolAtLocation(m.name) : undefined;
    const ops = s ? operationOf(s) : [];
    if (!ops.length) p.hole(from, "serves", `${p.at(node)} registers an operation whose name is computed`, { any: true });
    const e = made(p, value);
    const at = isFunction(e) ? [e] : functions(p, e);
    for (const op of ops) {
      if (!at.length) not(op);
      for (const d of at) p.link(p.names.of(d), "serves", op, d);
    }
    return;
  }
  const ops = operationsOf(p.checker, p.checker.getTypeAtLocation(what));
  if (!ops.size) return p.hole(from, "serves", `${p.at(node)} registers a service that is not read`, { any: true });
  const e = made(p, value);
  const t = p.checker.getTypeAtLocation(e);
  for (const [name, op] of ops) {
    const s = p.isAny(t) ? undefined : p.checker.getPropertyOfType(t, name);
    const code = (s?.declarations ?? []).filter((d) => !operationOf(s).length && (d.body || d.initializer || ts.isShorthandPropertyAssignment(d)));
    // An object without this member does not serve it. A type that only says what fits does not tell.
    if (!s && (ts.isObjectLiteralExpression(e) || ts.isNewExpression(e)) && !p.isAny(t)) continue;
    if (!code.length) { not(op); continue; }
    for (const d of code) {
      // `{ get: orders.get }` names the function that serves.
      const other = ts.isShorthandPropertyAssignment(d) ? d.name : ts.isPropertyAssignment(d) && !isFunction(d.initializer) ? d.initializer : undefined;
      const at = other ? functions(p, other) : [d];
      if (!at.length) not(op);
      for (const x of at) p.link(p.names.of(x), "serves", op, x);
    }
  }
}
