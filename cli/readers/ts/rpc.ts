// The operations of Connect, by what `protoc-gen-es` v2 writes above each method of a service, and those of the clients that
// protobuf-ts generates.
import ts from "typescript";
import { bare, holdsFunction, isFunctionValue, textsIn, memberName } from "./names.js";
import type { Program } from "./program.js";

/** `shop.Orders/Get`, if this declares a member of a service. */
export function operationAt(d: ts.Node): string | undefined {
  if (!ts.isPropertySignature(d)) return undefined;
  const tag = ts.getJSDocTags(d).find((t) => t.tagName.text === "generated");
  const m = /^from rpc ([\w.]+)\.(\w+)$/.exec((ts.getTextOfJSDocComment(tag?.comment) ?? "").trim());
  return m ? `${m[1]}/${m[2]}` : undefined;
}

/** The operations that this member of a client or of a service stands for. It is one, unless the type is a union. */
export const operationsOf = (p: Program, s: ts.Symbol): string[] => (s.declarations ?? []).flatMap((d) => operationAt(d) ?? sentBy(p, d) ?? []);

// ### protobuf-ts
//
//     export interface IOrdersClient { get(input: Id, options?: RpcOptions): UnaryCall<Id, Order> }
//     export class OrdersClient implements IOrdersClient, ServiceInfo {
//       methods = Orders.methods;
//       get(input, options) { const method = this.methods[0]; … return stackIntercept("unary", this._transport, method, …) }
//     }
//     export const Orders = new ServiceType("shop.Orders", [{ name: "Get", … }]);
//
// The names come from the list of the service. Where it is not at hand, as in a `.d.ts`, they come from the comments of the generator.

const generated = (d: ts.Node, what: RegExp): string | undefined => {
  for (const t of ts.getJSDocTags(d)) {
    const m = t.tagName.text === "generated" ? what.exec((ts.getTextOfJSDocComment(t.comment) ?? "").trim()) : undefined;
    if (m?.[1] !== undefined) return m[1];
  }
  return undefined;
};

/** What a method of a generated client returns. A generated server has the same comments, and returns something else. */
const isCallType = (t: ts.TypeNode | undefined): boolean =>
  t !== undefined && ts.isTypeReferenceNode(t) && /^(Unary|ServerStreaming|ClientStreaming|DuplexStreaming)Call$/.test(ts.isIdentifier(t.typeName) ? t.typeName.text : t.typeName.right.text);

const isIntercept = (name: string): boolean => /^stack\w*Intercept/.test(name);

const has = (n: ts.Node, is: (x: ts.Node) => boolean): boolean => is(n) || (ts.forEachChild(n, (c) => has(c, is)) ?? false);

const sent = new WeakMap<ts.Node, string | false>();

/** The operation that this method of a generated client sends. */
export function sentBy(p: Program, d: ts.Node): string | undefined {
  if (!ts.isMethodSignature(d) && !ts.isMethodDeclaration(d)) return undefined;
  let op = sent.get(d);
  if (op === undefined) sent.set(d, (op = findSent(p, d) ?? false));
  return op === false ? undefined : op;
}

function findSent(p: Program, d: ts.MethodSignature | ts.MethodDeclaration): string | undefined {
  const c = d.parent;
  const name = memberName(d.name);
  if (name === undefined || !(ts.isInterfaceDeclaration(c) || ts.isClassLike(c))) return undefined;
  const body = ts.isMethodDeclaration(d) ? d.body : undefined;
  if (body ? !has(body, (n) => ts.isIdentifier(n) && isIntercept(n.text)) : !isCallType(d.type)) return undefined;
  const known = clients(c).flatMap((x) => described(p, x)?.get(name) ?? [])[0];
  if (known !== undefined) return known;
  const service = generated(c, /^from protobuf service ([\w.]+)$/);
  const rpc = generated(d, /^from protobuf rpc: (\w+)(?:\(|$)/);
  return service !== undefined && rpc !== undefined ? `${service}/${rpc}` : undefined;
}

/** The classes that have the list of the service: this one, or those next to an interface that are made for it. */
function clients(c: ts.InterfaceDeclaration | ts.ClassLikeDeclaration): ts.ClassLikeDeclaration[] {
  if (ts.isClassLike(c)) return [c];
  return c.getSourceFile().statements.filter(ts.isClassDeclaration).filter((x) =>
    x.heritageClauses?.some((h) => h.types.some((t) => ts.isIdentifier(t.expression) && t.expression.text === c.name.text)));
}

const field = (c: ts.ClassLikeDeclaration, name: string): ts.Expression | undefined => {
  const m = c.members.find((x) => ts.isPropertyDeclaration(x) && memberName(x.name) === name);
  return m && ts.isPropertyDeclaration(m) && m.initializer ? bare(m.initializer) : undefined;
};

/** The operations of a generated class, by the names of its methods. Version 1 has the list in the class itself. */
function described(p: Program, c: ts.ClassLikeDeclaration): Map<string, string> | undefined {
  const methods = field(c, "methods");
  const name = field(c, "typeName");
  if (methods && name && ts.isStringLiteralLike(name)) return listed(name, methods);
  if (!methods || !ts.isPropertyAccessExpression(methods) || methods.name.text !== "methods") return undefined;
  const d = p.named(bare(methods.expression))?.declarations?.find(ts.isVariableDeclaration);
  return d && serviceType(d);
}

/** `new ServiceType("shop.Orders", [{ name: "Get" }])` */
function serviceType(d: ts.VariableDeclaration): Map<string, string> | undefined {
  const e = d.initializer && bare(d.initializer);
  if (!e || !ts.isNewExpression(e) || !ts.isIdentifier(e.expression) || e.expression.text !== "ServiceType") return undefined;
  const [name, methods] = e.arguments ?? [];
  return name && methods ? listed(name, methods) : undefined;
}

function listed(service: ts.Expression, methods: ts.Expression): Map<string, string> | undefined {
  const s = bare(service);
  const list = bare(methods);
  if (!ts.isStringLiteralLike(s) || !ts.isArrayLiteralExpression(list)) return undefined;
  const all = new Map<string, string>();
  for (const e of list.elements) {
    const m = textsIn(e, ["name", "localName"]);
    const name = m?.["name"];
    if (name === undefined) return undefined;
    all.set(m?.["localName"] ?? lowerCamelCase(name), `${s.text}/${name}`);
  }
  return all;
}

/** As protobuf-ts does it: `get_v2key` is `getV2Key`. */
const lowerCamelCase = (name: string): string => name.replace(/([_\d]+)([^_\d]?)/g, (_, gap: string, next: string) => gap.replace(/_/g, "") + next.toUpperCase()).replace(/^./, (x) => (name.startsWith("_") ? x : x.toLowerCase()));

/** Who has the description of a service in hand can send each operation of it, and register who serves it. */
export function handsOn(p: Program, d: ts.Declaration): { service: string; operations: string[] } | undefined {
  if (ts.isVariableDeclaration(d) && ts.isIdentifier(d.name)) {
    const list = serviceType(d);
    const says = generated(d.parent.parent, /^ServiceType for protobuf service ([\w.]+)$/);
    if (!list && says === undefined && !(d.initializer && ts.isNewExpression(d.initializer) && d.initializer.expression.getText() === "ServiceType")) return undefined;
    return { service: says ?? d.name.text, operations: [...(list?.values() ?? [])] };
  }
  if (!ts.isPropertyDeclaration(d) || memberName(d.name) !== "methods" || !isClient(d.parent)) return undefined;
  const list = described(p, d.parent);
  return { service: d.parent.name?.text ?? "a client", operations: [...(list?.values() ?? d.parent.members.flatMap((m) => sentBy(p, m) ?? []))] };
}

const clientClasses = new WeakMap<ts.Node, boolean>();

function isClient(c: ts.ClassLikeDeclaration): boolean {
  let is = clientClasses.get(c);
  if (is === undefined) {
    is = c.members.some((m) => ts.isMethodDeclaration(m) && (m.body ? has(m.body, (n) => ts.isIdentifier(n) && isIntercept(n.text)) : isCallType(m.type)));
    clientClasses.set(c, is);
  }
  return is;
}

/** Whether this is code of a generated client. It has its list of methods in hand, and each method takes its own out of it. */
export function inClient(n: ts.Node): boolean {
  while (!ts.isSourceFile(n) && !ts.isClassLike(n)) n = n.parent;
  return ts.isClassLike(n) && isClient(n);
}

/** What protobuf-ts sends with: `stackIntercept` and the methods of a transport. They get the operation as a value. */
export function sendsAny(p: Program, d: ts.Declaration): boolean {
  if (!p.names.module(d.getSourceFile()).startsWith("@protobuf-ts/")) return false;
  if (ts.isFunctionDeclaration(d)) return isIntercept(d.name?.text ?? "");
  return (ts.isMethodSignature(d) || ts.isMethodDeclaration(d)) && /^(unary|serverStreaming|clientStreaming|duplex)$/.test(memberName(d.name) ?? "") &&
    (ts.isInterfaceDeclaration(d.parent) || ts.isClassLike(d.parent)) && /Transport$/.test(d.parent.name?.text ?? "");
}

/** What a file can import from protobuf-ts without being able to send an operation that nobody shows. An interceptor can: it may
 * go on with another operation than it got. */
export function isReadImport(s: ts.ImportDeclaration | ts.ExportDeclaration): boolean {
  const named = ts.isImportDeclaration(s) ? (s.importClause?.name ? undefined : s.importClause?.namedBindings) : s.exportClause;
  if (!named || !(ts.isNamedImports(named) || ts.isNamedExports(named))) return false;
  return named.elements.every((e) => !/^(RpcInterceptor|Next\w*Fn)$/.test((e.propertyName ?? e.name).text));
}

/** The operations of a service, by the name that the client gives each. */
function membersOf(p: Program, service: ts.Type): Map<string, string> {
  const { checker } = p;
  const methods = service.getProperty("method");
  const all = new Map<string, string>();
  if (methods) for (const m of checker.getPropertiesOfType(checker.getTypeOfSymbol(methods))) for (const op of operationsOf(p, m)) all.set(m.name, op);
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
    const method = p.named(bare(what));
    const operations = method ? operationsOf(p, method) : [];
    if (!operations.length) hole(`${p.at(node)} registers an operation whose name is computed`);
    for (const op of operations) serve(op, isFunctionValue(e) ? [e] : p.code(p.named(e)));
    return;
  }
  const operations = membersOf(p, p.checker.getTypeAtLocation(what));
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
