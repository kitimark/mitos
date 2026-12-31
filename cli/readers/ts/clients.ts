// The clients that send an HTTP request, one row for each. A client is known by what declares it: a function of the repository with the name `fetch` is none.
import ts from "typescript";
import { bare, memberName } from "./names.js";
import { isRequire, type Program } from "./program.js";
import { isSlot, pairs, type Option, type Texts, type Value } from "./texts.js";

interface Row {
  /** The packages that declare it. `js` is what each program has. */
  from: readonly string[];
  /** The function or the class. */
  name?: string;
  /** Or an object with a method for each kind of request. Of the types of the package only such an object has the member `has`. */
  has?: string;
  /** The method for each member, and which argument has the options. */
  verbs?: Readonly<Record<string, readonly [string, number?]>>;
  /** Which argument has the options, with the member `method`. */
  options?: number;
  /** How the object itself is called: with the address or the options, or with the address or the method and the address. */
  call?: "options" | "method first";
  /** The function that makes another such object, with a base address in its options, and where the base address is. */
  base?: { by: string; at: string };
}

const verbs = (options: number | undefined, ...names: string[]): [string, readonly [string, number?]][] =>
  names.map((n) => [n, [n === "del" ? "DELETE" : n.replace("Form", "").toUpperCase(), ...(options === undefined ? [] as const : [options] as const)] as const]);

const runtime = ["js", "node", "undici-types", "undici"];
const clients: readonly Row[] = [
  { from: runtime, name: "fetch", options: 1 },
  { from: runtime, name: "Request", options: 1 },
  { from: [...runtime, "eventsource"], name: "EventSource" },
  { from: ["@microsoft/fetch-event-source"], name: "fetchEventSource", options: 1 },
  { from: ["superagent"], has: "del", verbs: Object.fromEntries(verbs(undefined, "get", "head", "options", "post", "put", "patch", "delete", "del")), call: "method first" },
  { from: ["axios"], has: "getUri", verbs: Object.fromEntries([...verbs(1, "get", "delete", "head", "options"), ...verbs(2, "post", "put", "patch", "postForm", "putForm", "patchForm")]),
    call: "options", base: { by: "create", at: "baseURL" } },
];

/** Clients that are known and not read. A call of one sends an operation that nobody shows. */
const others: readonly { from: readonly string[]; names?: RegExp }[] = [
  { from: runtime, names: /^(WebSocket|sendBeacon)$|^XMLHttpRequest\.open$/ },
  { from: ["node", "http", "https", "node:http", "node:https"], names: /^https?\.(request|get)$/ },
  { from: ["undici"], names: /^(request|stream|pipeline|connect)$/ },
  { from: ["ky", "got", "node-fetch", "cross-fetch", "isomorphic-fetch", "ofetch", "openapi-fetch", "wretch", "needle", "request", "phin", "bent", "jquery"] },
];

/** What a text has that can send an HTTP request, where nobody reads the code. `Cli/Reader.lean` asks the same if this reader does not run. */
export const web = /\bfetch\b|\bfetchEventSource\b|\bEventSource\b|XMLHttpRequest|WebSocket|sendBeacon|new Request\b|superagent|axios|["'](ky|got|undici|node-fetch|cross-fetch|isomorphic-fetch|ofetch|openapi-fetch|wretch|needle|request|phin|bent)["']|["'](node:)?https?["']|(\$|jQuery)\.(ajax|get|post|getJSON)\b/;

/** A member that no code has: the base address of a client. */
export const baseOf = "#base";

/** The method, the address and the base address of a request. */
export type Request = readonly [method: Value, url: Value, base: Value];
export const nothing: Value = {};
const said = (t: string): Option[] => [{ all: [{ bits: [t] }], when: new Map() }];
const none: Option[] = [{ all: [nothing], when: new Map() }];

/** The name of what is declared here: `fetch` for a function or a member, `Request` for what `new Request()` calls. */
function nameOf(d: ts.Node): string | undefined {
  let n: ts.Node | undefined = d;
  while (n && (ts.isConstructorDeclaration(n) || ts.isConstructSignatureDeclaration(n) || ts.isCallSignatureDeclaration(n) || ts.isTypeLiteralNode(n) || ts.isFunctionTypeNode(n))) n = n.parent;
  return n && "name" in n ? memberName(n.name as ts.Node) : undefined;
}

export class Clients {
  private readonly bases = new Map<string, ts.Expression[]>();

  constructor(private readonly p: Program) {}

  /** Whether this declaration stands for something that the runtime brings: one of a library, or `declare class EventSource` in a file. */
  private rowOf(d: ts.Node): Row | undefined {
    const name = nameOf(d);
    if (name === undefined) return undefined;
    if (this.p.names.isInside(d)) {
      let n = d;
      while (!ts.isSourceFile(n) && !ts.isStatement(n) && !ts.isModuleBlock(n)) n = n.parent;
      const isAmbient = ts.isStatement(n) && (ts.isSourceFile(n.parent) || ts.isModuleBlock(n.parent)) && (n.getSourceFile().isDeclarationFile || (ts.canHaveModifiers(n) && ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)));
      return isAmbient ? clients.find((r) => r.name === name && r.from.includes("js")) : undefined;
    }
    const module = this.p.names.module(d.getSourceFile());
    return clients.find((r) => r.name === name && r.from.includes(module));
  }

  /** The package that a value without a type was imported from. */
  private packageOf(value: ts.Expression, depth = 6): { package: string; name: string | undefined } | undefined {
    const e = bare(value);
    if (depth === 0) return undefined;
    if (isRequire(e) && ts.isStringLiteralLike(e.arguments[0]!)) return { package: e.arguments[0].text, name: undefined };
    if (ts.isPropertyAccessExpression(e) && e.name.text === "default") return this.packageOf(e.expression, depth - 1);
    if (ts.isCallExpression(e)) {
      const f = bare(e.expression);
      return ts.isPropertyAccessExpression(f) && clients.some((r) => r.has && /^(create|agent)$/.test(f.name.text)) ? this.packageOf(f.expression, depth - 1) : undefined;
    }
    const { local } = ts.isIdentifier(e) ? this.p.meaning(e) : { local: undefined };
    if (local && ts.isVariableDeclaration(local) && local.initializer && ts.getCombinedNodeFlags(local) & ts.NodeFlags.Const) return this.packageOf(local.initializer, depth - 1);
    let up: ts.Node | undefined = local;
    while (up && !ts.isImportDeclaration(up) && !ts.isSourceFile(up)) up = up.parent;
    if (!local || !up || !ts.isImportDeclaration(up) || !ts.isStringLiteral(up.moduleSpecifier)) return undefined;
    const name = ts.isImportSpecifier(local) ? (local.propertyName ?? local.name).text : undefined;
    return { package: up.moduleSpecifier.text, name: name === "default" ? undefined : name };
  }

  /** The client that this expression is, without a member. */
  private objectOf(e: ts.Expression, d: ts.Node | undefined): Row | undefined {
    const t = this.p.checker.getTypeAtLocation(e);
    if (this.p.isAny(t)) {
      const by = this.packageOf(e);
      return by && by.name === undefined ? clients.find((r) => r.has && r.from.includes(by.package)) : undefined;
    }
    const module = d && !this.p.names.isInside(d) ? this.p.names.module(d.getSourceFile()) : undefined;
    return module === undefined ? undefined : clients.find((r) => r.has && r.from.includes(module) && this.p.checker.getPropertyOfType(t, r.has));
  }

  /** What this call sends, or nothing if it calls no client. */
  read(n: ts.CallExpression | ts.NewExpression, texts: Texts): Option[] | undefined {
    const f = bare(n.expression);
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    const args = n.arguments ?? [];
    const [first, second] = args;
    const spreads = args.some(ts.isSpreadElement);
    let row = d && this.rowOf(d);
    if (!row && ts.isIdentifier(f) && !this.p.meaning(f).symbol) {
      const by = this.packageOf(f);
      row = clients.find((r) => r.name === (by?.name ?? f.text) && r.from.includes(by?.package ?? "js"));
    }
    const make = (method: Option[], url: Option[], base = none): Option[] => pairs(pairs(method, url, (x, y) => [...x, ...y]), base, (x, y) => [...x, ...y]);
    const at = (i: number, path: readonly string[] = []): Option[] => {
      const a = args[i];
      return spreads ? [{ all: [{ bits: [{ unknown: "any" }] }], when: new Map() }] : a ? texts.of(a, path) : none;
    };
    // Without one it is `GET`, for each of them.
    const methodIn = (i: number | undefined): Option[] => (i === undefined ? none : at(i, ["method"]));
    if (row) {
      // `fetch(request)` sends what was made elsewhere.
      if (first && row.name !== "EventSource" && this.p.checker.getNonNullableType(this.p.checker.getTypeAtLocation(first)).symbol?.name === "Request") return undefined;
      return make(methodIn(row.options), at(0));
    }
    const verb = ts.isPropertyAccessExpression(f) ? this.objectOf(f.expression, d) : undefined;
    if (verb && ts.isPropertyAccessExpression(f)) {
      const name = f.name.text;
      const v = verb.verbs && Object.hasOwn(verb.verbs, name) ? verb.verbs[name] : undefined;
      if (v) return make(said(v[0]), at(0), this.base(verb, f.expression, v[1] === undefined ? none : at(v[1], [verb.base?.at ?? ""]), texts));
      if (name === "request" && verb.call === "options") return make(methodIn(0), at(0, ["url"]), this.base(verb, f.expression, at(0, [verb.base?.at ?? ""]), texts));
      return undefined;
    }
    const direct = ts.isCallExpression(n) ? this.objectOf(f, d) : undefined;
    if (!direct || !first) return undefined;
    const isText = (this.p.checker.getTypeAtLocation(first).flags & ts.TypeFlags.StringLike) !== 0;
    if (direct.call === "method first") return second && !this.p.isCallable(second) ? make(at(0), at(1)) : make(none, at(0));
    const options = isText ? 1 : 0;
    return make(methodIn(options), isText ? at(0) : at(0, ["url"]), this.base(direct, f, at(options, [direct.base?.at ?? ""]), texts));
  }

  /** The name of a client that is known and not read, if this calls one. */
  unread(n: ts.CallExpression | ts.NewExpression): string | undefined {
    const f = bare(n.expression);
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    // `axios[method](url)`
    if (ts.isElementAccessExpression(f)) return this.objectOf(f.expression, d) && "a method whose name is computed";
    const isAny = this.p.isAny(this.p.checker.getTypeAtLocation(f));
    if (d && this.p.names.isInside(d) && !isAny) return undefined;
    const first = isAny ? this.importOf(f) : undefined;
    const module = first?.package ?? (d && this.p.names.module(d.getSourceFile()));
    if (module === undefined) return undefined;
    const [own, member] = [(d && nameOf(d)) ?? first?.name ?? "", ts.isPropertyAccessExpression(f) ? f.name.text : ""];
    let up: ts.Node | undefined = d?.parent;
    while (up && !ts.isModuleDeclaration(up) && !ts.isInterfaceDeclaration(up) && !ts.isClassLike(up)) up = up.parent;
    const around = up?.name && (ts.isStringLiteral(up.name) || ts.isIdentifier(up.name)) ? up.name.text : module;
    const names = [own, `${around}.${own}`, `${around}.${member}`].map((x) => x.replace(/^node:/, ""));
    const by = others.find((o) => o.from.includes(module) && (!o.names || o.names.test(names[0]!) || o.names.test(names[1]!) || o.names.test(names[2]!)));
    if (!by) return undefined;
    // `$(".x")` and `got.extend({})` send nothing.
    // `$(".x").get(0)` neither.
    if (module === "jquery" && !(/^(ajax|get|post|getJSON|getScript)$/.test(member) && around !== "JQuery" && ts.isPropertyAccessExpression(f) && !ts.isCallExpression(bare(f.expression)))) return undefined;
    if (/^(extend|create|stop)$/.test(member)) return undefined;
    return by.names ? names.find((x) => by.names!.test(x)) : module;
  }

  private importOf(e: ts.Expression): { package: string; name: string | undefined } | undefined {
    const f = bare(e);
    return this.packageOf(f) ?? (ts.isPropertyAccessExpression(f) ? this.packageOf(f.expression) : undefined);
  }

  /** The base address that the call has in its options, or else the one of the client. */
  private base(row: Row, client: ts.Expression, own: Option[], texts: Texts): Option[] {
    if (!row.base) return none;
    // Who hands over the client is not asked, since the address is known without that.
    const made = own.some((o) => !o.all[0]!.bits || isSlot(o.all[0]!.bits[0] ?? "")) ? texts.settle(texts.of(client, [baseOf])) : none;
    const { at } = row.base;
    let puts = this.bases.get(at);
    if (!puts) this.bases.set(at, (puts = texts.findNames(at).flatMap((n) => (ts.isPropertyAccessExpression(n.parent) && ts.isBinaryExpression(n.parent.parent) && n.parent.parent.left === n.parent ? [n.parent.parent.right] : []))));
    const later = puts.flatMap((e) => texts.settle(texts.of(e)));
    const instead = later.length ? [...later, ...made.filter((m) => m.all[0]!.bits)] : made;
    return own.flatMap((o) => {
      const v = o.all[0]!;
      const next = (): Option[] => pairs([o], instead, (_, y) => y);
      return !v.bits ? next() : isSlot(v.bits[0] ?? "") ? texts.orElse(v, false, [o], next()) : [o];
    });
  }

  /** The base address of a client that this expression makes. `Texts` asks for it. */
  readonly special = (e: ts.Expression, path: readonly string[], texts: Texts): Option[] | undefined => {
    if (path.length !== 1 || path[0] !== baseOf) return undefined;
    if (ts.isCallExpression(e)) {
      const f = bare(e.expression);
      const row = ts.isPropertyAccessExpression(f) ? this.objectOf(f.expression, this.p.checker.getResolvedSignature(e)?.declaration) : undefined;
      if (!row?.base || !ts.isPropertyAccessExpression(f) || f.name.text !== row.base.by) return undefined;
      return e.arguments[0] ? texts.of(e.arguments[0], [row.base.at]) : none;
    }
    if (!ts.isIdentifier(e)) return undefined;
    const d = this.p.meaning(e).symbol?.valueDeclaration;
    return d ? (this.p.names.isInside(d) ? undefined : none) : this.packageOf(e) ? none : undefined;
  };

  /** Whether the word alone allows it. */
  mayBeFunction(id: ts.Identifier): boolean {
    return id.text === "fetch" || (ts.isPropertyAccessExpression(id.parent) && id.parent.name === id && clients.some((r) => r.verbs && Object.hasOwn(r.verbs, id.text)));
  }

  /** Whether this name stands for a function that sends, such as `fetch` and `axios.get`. */
  isFunction(id: ts.Identifier): boolean {
    if (id.text !== "fetch" && ts.isPropertyAccessExpression(id.parent)) return this.objectOf(id.parent.expression, this.p.checker.getTypeAtLocation(id.parent).getCallSignatures()[0]?.declaration) !== undefined;
    const { symbol, known } = this.p.meaning(id);
    if (!symbol) return !known && id.text === "fetch";
    return (symbol.declarations ?? []).some((d) => this.rowOf(d) !== undefined);
  }

  /** The words of which a file needs one before it can send something. */
  static readonly words = new RegExp(`\\b(${["fetch", "fetchEventSource", "Request", "EventSource", "superagent", "axios", "WebSocket", "sendBeacon", "XMLHttpRequest", "https?", ...others.at(-1)!.from].join("|")})\\b`);
}
