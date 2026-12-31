// The clients that send an HTTP request, one row for each. A client is known by what declares it: a function of the repository with the name `fetch` is none.
import ts from "typescript";
import { bare, memberName, whole } from "./names.js";
import { isRequire, type Program } from "./program.js";
import { missing, pairs, soleSlot, type Mention, type Option, type Texts, type Value } from "./texts.js";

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
  { from: [...runtime, "eventsource"], name: "EventSource" },
  { from: ["@microsoft/fetch-event-source"], name: "fetchEventSource", options: 1 },
  { from: ["superagent"], has: "del", verbs: Object.fromEntries(verbs(undefined, "get", "head", "options", "post", "put", "patch", "delete", "del")), call: "method first" },
  { from: ["axios"], has: "getUri", verbs: Object.fromEntries([...verbs(1, "get", "delete", "head", "options"), ...verbs(2, "post", "put", "patch", "postForm", "putForm", "patchForm")]),
    call: "options", base: { by: "create", at: "baseURL" } },
];

/** Libraries that call a function with what they get as its key: `useSWR("/users", get)` calls `get("/users")`, and nothing if the key is empty. */
const keyed: readonly { from: readonly string[]; key: number; by: number }[] = [{ from: ["swr", "swr/immutable"], key: 0, by: 1 }];

/** Clients that are known and not read. A call of one sends an operation that nobody shows. */
const others: readonly { from: readonly string[]; names?: RegExp }[] = [
  { from: runtime, names: /^(WebSocket|sendBeacon)$|^XMLHttpRequest\.open$/ },
  { from: ["node", "http", "https", "node:http", "node:https"], names: /^https?\.(request|get)$/ },
  { from: ["undici"], names: /^(request|stream|pipeline|connect)$/ },
  { from: ["ky", "got", "node-fetch", "cross-fetch", "isomorphic-fetch", "ofetch", "openapi-fetch", "wretch", "needle", "request", "phin", "bent", "jquery", "tus-js-client"] },
];

/** Packages of a server. Nobody reads its routes, so each file that has one is a hole. `next` has a server in the files that `isRouteFile` names. */
const servers = /^(express|fastify|koa|koa-router|@koa\/router|hono(\/.*)?|@hono\/.*|@?hapi(\/hapi)?|restify|polka|h3|itty-router|elysia|@nestjs\/(common|core)|@trpc\/server(\/.*)?)$/;
/** The same in a text that nobody reads. */
export const serving = /["'](express|fastify|koa|koa-router|@koa\/router|hono(\/[^"']*)?|@hono\/[^"']*|@?hapi(\/hapi)?|restify|polka|h3|itty-router|elysia|@nestjs\/(common|core)|@trpc\/server(\/[^"']*)?)["']|\bcreate(Secure)?Server\b/;
const isRouteFile = (file: string): boolean => /(^|\/)(app\/(.*\/)?route|pages\/api\/.*)\.[cm]?[jt]sx?$/.test(file);

/** Why this file can serve HTTP operations, or nothing. */
export function serves(sf: ts.SourceFile, file: string, hasNext: boolean): { at: ts.Node; what: string } | undefined {
  if (hasNext && isRouteFile(file)) return { at: sf, what: "a route of next" };
  let found: { at: ts.Node; what: string } | undefined;
  const visit = (n: ts.Node): void => {
    const from = ts.isImportDeclaration(n) && !n.importClause?.isTypeOnly && ts.isStringLiteral(n.moduleSpecifier) ? n.moduleSpecifier.text : isRequire(n) && ts.isStringLiteralLike(n.arguments[0]!) ? n.arguments[0].text :
      ts.isCallExpression(n) && n.expression.kind === ts.SyntaxKind.ImportKeyword && n.arguments[0] && ts.isStringLiteralLike(n.arguments[0]) ? n.arguments[0].text : undefined;
    if (from !== undefined && (servers.test(from) || (/^(node:)?(http|https|http2)$/.test(from) && /\bcreate(Secure)?Server\b/.test(sf.text)))) found ??= { at: n, what: from };
    if (!found) ts.forEachChild(n, visit);
  };
  visit(sf);
  return found;
}

/** What a text has that can send an HTTP request, where nobody reads the code. `Cli/Reader.lean` asks the same if this reader does not run. */
export const web = /\bfetch\b|\bfetchEventSource\b|\bEventSource\b|XMLHttpRequest|WebSocket|sendBeacon|new Request\b|superagent|axios|["'](ky|got|undici|node-fetch|cross-fetch|isomorphic-fetch|ofetch|openapi-fetch|wretch|needle|request|phin|bent|tus-js-client)["']|["'](node:)?https?2?["']|(\$|jQuery)\.(ajax|get|post|getJSON)\b/;

/** Members that no code has: the base address and the method that `axios.create` gave a client, and the address and the method of what `fetch` gets, a text or a `Request`. */
const baseOf = "#base", verbOf = "#verb", urlOf = "#url", methodOf = "#method";

/** The method, the address and the base address of a request. */
export type Request = readonly [method: Value, url: Value, base: Value];
const said = (t: string): Option[] => [{ all: [{ bits: [t] }], when: new Map() }];
const none: Option[] = [{ all: [missing], when: new Map() }];
const lost: Option[] = [{ all: [{ bits: [{ unknown: "any" }] }], when: new Map() }];
const request = (method: Option[], url: Option[], base = none): Option[] => pairs(pairs(method, url, (x, y) => [...x, ...y]), base, (x, y) => [...x, ...y]);

/** Files that put something in the place of a client for a test. */
const isTest = (n: ts.Node): boolean => /(^|[/.])(tests?|specs?|__tests__|__mocks__|mocks?|[\w.-]*setup[\w-]*|jest|vitest|e2e|cypress)[/.]/i.test(n.getSourceFile().fileName);

/** The name of what is declared here: `fetch` for a function or a member, `EventSource` for what `new EventSource()` calls. */
function nameOf(d: ts.Node): string | undefined {
  let n: ts.Node | undefined = d;
  while (n && (ts.isConstructorDeclaration(n) || ts.isConstructSignatureDeclaration(n) || ts.isCallSignatureDeclaration(n) || ts.isTypeLiteralNode(n) || ts.isFunctionTypeNode(n))) n = n.parent;
  return n && "name" in n ? memberName(n.name as ts.Node) : undefined;
}

export class Clients {
  constructor(private readonly p: Program) {}

  // ### Which client

  /** The row of a function of the runtime or of a package: one of a library, or `declare class EventSource` in a file. */
  private rowOf(d: ts.Node | undefined): Row | undefined {
    const name = d && nameOf(d);
    if (!d || name === undefined) return undefined;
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
      return ts.isPropertyAccessExpression(f) && /^(create|agent)$/.test(f.name.text) ? this.packageOf(f.expression, depth - 1) : undefined;
    }
    const { local } = ts.isIdentifier(e) ? this.p.meaning(e) : { local: undefined };
    if (local && ts.isVariableDeclaration(local) && local.initializer && ts.getCombinedNodeFlags(local) & ts.NodeFlags.Const) return this.packageOf(local.initializer, depth - 1);
    let up: ts.Node | undefined = local;
    while (up && !ts.isImportDeclaration(up) && !ts.isSourceFile(up)) up = up.parent;
    if (!local || !up || !ts.isImportDeclaration(up) || !ts.isStringLiteral(up.moduleSpecifier)) return undefined;
    const name = ts.isImportSpecifier(local) ? (local.propertyName ?? local.name).text : undefined;
    return { package: up.moduleSpecifier.text, name: name === "default" ? undefined : name };
  }

  /** The client that this expression is, such as `axios` or what `axios.create()` made. */
  private objectOf(e: ts.Expression): Row | undefined {
    const t = this.p.checker.getTypeAtLocation(e);
    if (this.p.isAny(t)) {
      const by = this.packageOf(e);
      return by && by.name === undefined ? clients.find((r) => r.has && r.from.includes(by.package)) : undefined;
    }
    return clients.find((r) => {
      const s = r.has === undefined ? undefined : this.p.checker.getPropertyOfType(this.p.checker.getNonNullableType(t), r.has);
      const d = s && (s.declarations?.[0] ?? this.p.checker.getTypeOfSymbol(s).getCallSignatures()[0]?.declaration);
      return s !== undefined && d !== undefined && r.from.includes(this.p.names.module(d.getSourceFile()));
    });
  }

  /** `axios.get`, also under another name: `const { get } = axios` or `const get = axios.get`. */
  private memberOf(value: ts.Expression, depth = 4): { row: Row; object: ts.Expression | undefined; name: string } | undefined {
    const e = bare(value);
    if (ts.isPropertyAccessExpression(e) || (ts.isElementAccessExpression(e) && ts.isStringLiteralLike(e.argumentExpression))) {
      const row = this.objectOf(e.expression);
      return row && { row, object: e.expression, name: ts.isPropertyAccessExpression(e) ? e.name.text : (e.argumentExpression as ts.StringLiteralLike).text };
    }
    const d = ts.isIdentifier(e) && depth > 0 ? this.p.meaning(e).symbol?.valueDeclaration : undefined;
    if (d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) return this.memberOf(d.initializer, depth - 1);
    if (!d || !ts.isBindingElement(d) || !ts.isObjectBindingPattern(d.parent)) return undefined;
    const of = d.parent.parent;
    const name = memberName(d.propertyName ?? d.name);
    const isConst = ts.isVariableDeclaration(of) && !!of.initializer && (ts.getCombinedNodeFlags(of) & ts.NodeFlags.Const) !== 0;
    const row = isConst ? this.objectOf(of.initializer!) : undefined;
    return row && isConst && name !== undefined ? { row, object: of.initializer, name } : undefined;
  }

  /** What a call of a declared client that is not understood can be: any request. The signature still says that it is one. */
  private isMember(d: ts.Node | undefined): Row | undefined {
    if (!d || this.p.names.isInside(d)) return undefined;
    const module = this.p.names.module(d.getSourceFile());
    const row = clients.find((r) => r.has && r.from.includes(module));
    if (!row) return undefined;
    let up: ts.Node = d;
    while (!ts.isSourceFile(up) && !ts.isInterfaceDeclaration(up) && !ts.isClassLike(up) && !ts.isTypeAliasDeclaration(up)) up = up.parent;
    const holder = ts.isSourceFile(up) ? undefined : up.name?.text;
    const name = nameOf(d);
    return /^(Axios|AxiosInstance|AxiosStatic|HttpMethod|SuperAgent\w*|RequestMethods)$/.test(holder ?? "") && (name === undefined || name === holder || name === "request" || Object.hasOwn(row.verbs ?? {}, name)) ? row : undefined;
  }

  /** Whether a call only sends what it gets, and changes none of it. */
  readonly isSender = (n: ts.CallExpression | ts.NewExpression): boolean => {
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    return this.rowOf(d) !== undefined || this.isMember(d) !== undefined || (d !== undefined && !this.p.names.isInside(d) && /^(Request|create)$/.test(nameOf(d) ?? "") && /^(js|axios|node|undici-types)$/.test(this.p.names.module(d.getSourceFile())));
  };

  // ### What it sends

  /** What this call sends, why that is not known, or nothing if it calls no client. */
  read(n: ts.CallExpression | ts.NewExpression, texts: Texts): Option[] | string | undefined {
    const f = bare(n.expression);
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    const args = n.arguments ?? [];
    const at = (i: number, path: readonly string[] = []): Option[] => (args.slice(0, i + 1).some(ts.isSpreadElement) ? lost : args[i] ? texts.of(args[i], path) : none);
    if (ts.isPropertyAccessExpression(f) && /^(call|apply|bind)$/.test(f.name.text) && this.isFunction(f.expression)) return `${f.getText().slice(0, 40)} runs it in another way than a call`;
    let row = this.rowOf(d);
    if (!row && ts.isIdentifier(f) && !this.p.meaning(f).symbol) {
      const by = this.packageOf(f);
      row = clients.find((r) => r.name === (by?.name ?? f.text) && r.from.includes(by?.package ?? "js"));
    }
    if (row) {
      const changed = this.changedAt(row.name!, texts);
      if (changed !== undefined) return changed;
      if (row.options === undefined) return request(none, at(0));
      return request(this.first(at(row.options, ["method"]), at(0, [methodOf]), texts), at(0, [urlOf]));
    }
    const m = this.memberOf(f);
    const row2 = m?.row ?? (ts.isCallExpression(n) ? this.objectOf(f) : undefined);
    if (!row2) return this.isMember(d) ? `${f.getText().slice(0, 40)} is a client that is not followed` : undefined;
    const isUsed = this.isChanged(row2, texts);
    const verb = m && row2.verbs && Object.hasOwn(row2.verbs, m.name) ? row2.verbs[m.name] : undefined;
    const isRequest = m?.name === "request" && row2.call === "options";
    if (m && !verb && !isRequest) return undefined;
    if (isUsed !== undefined) return isUsed;
    const client = m ? m.object : f;
    if (verb) return request(said(verb[0]), at(0), this.base(row2, client, verb[1] === undefined ? none : at(verb[1], [row2.base?.at ?? ""]), texts));
    const [first, second] = args;
    if (!first || args.some(ts.isSpreadElement)) return request(lost, lost);
    if (row2.call === "method first" && !m) return second && !this.p.isCallable(second) ? request(at(0), at(1)) : request(none, at(0));
    const isText = (this.p.checker.getTypeAtLocation(first).flags & ts.TypeFlags.StringLike) !== 0;
    const options = isText && !isRequest ? 1 : 0;
    const method = this.first(at(options, ["method"]), client ? texts.settle(texts.of(client, [verbOf])) : lost, texts);
    return request(method, isText && !isRequest ? at(0) : at(0, ["url"]), this.base(row2, client, at(options, [row2.base?.at ?? ""]), texts));
  }

  /** The first, or the second where the first is `undefined`. */
  private first(a: readonly Option[], b: readonly Option[], texts: Texts): Option[] {
    return a.flatMap((o) => {
      const v = o.all[0]!;
      const next = (): Option[] => pairs([o], b, (_, y) => y);
      return v.nil ? next() : soleSlot(v) && !b.every((x) => x.all[0]!.nil) ? texts.orElse(v, "undefined", [o], next()) : [o];
    });
  }

  /** The base address that the call has in its options, or else the one of the client. Who hands over the client is not asked, since the rest is known without that. */
  private base(row: Row, client: ts.Expression | undefined, own: Option[], texts: Texts): Option[] {
    if (!row.base) return none;
    return this.first(own, client && !this.hasOtherBase ? texts.settle(texts.of(client, [baseOf])) : lost, texts);
  }

  /** `texts.ts` asks this before it looks at an expression itself. */
  readonly special = (e: ts.Expression, path: readonly string[], texts: Texts): Option[] | undefined => {
    const [name] = path;
    if (path.length !== 1 || !name?.startsWith("#")) return undefined;
    if (name === urlOf || name === methodOf) {
      const t = this.p.checker.getNonNullableType(this.p.checker.getTypeAtLocation(e));
      const isAddress = (x: ts.Type): boolean => (x.flags & ts.TypeFlags.StringLike) !== 0 || (x.symbol?.name === "URL" && !!x.symbol.declarations?.every((d) => !this.p.names.isInside(d)));
      if ((t.isUnion() ? t.types : [t]).every(isAddress)) return name === urlOf ? texts.of(e) : none;
      if (!ts.isNewExpression(e) || !texts.isGlobal(e.expression, "Request")) return undefined;
      const [a, b] = e.arguments ?? [];
      if (!a || e.arguments?.some(ts.isSpreadElement)) return lost;
      return name === urlOf ? texts.of(a, [urlOf]) : this.first(b ? texts.of(b, ["method"]) : none, texts.of(a, [methodOf]), texts);
    }
    if (ts.isCallExpression(e)) {
      const m = this.memberOf(e.expression);
      if (!m?.row.base || m.name !== m.row.base.by) return undefined;
      return e.arguments.some(ts.isSpreadElement) ? lost : e.arguments[0] ? texts.of(e.arguments[0], [name === baseOf ? m.row.base.at : "method"]) : none;
    }
    if (!ts.isIdentifier(e)) return undefined;
    const d = this.p.meaning(e).symbol?.valueDeclaration;
    return d ? (this.p.names.isInside(d) ? undefined : none) : this.packageOf(e) ? none : undefined;
  };

  // ### What changes a client for each of its calls

  private readonly changes = new Map<string, string | undefined>();
  private hasOtherBase = false;

  /** `window.fetch = …` puts something else in the place of the client. */
  private changedAt(name: string, texts: Texts): string | undefined {
    if (!this.changes.has(name)) this.changes.set(name, this.findChange(name, texts));
    return this.changes.get(name);
  }

  private findChange(name: string, texts: Texts): string | undefined {
    for (const n of texts.mentions(name)) {
      if (isTest(n)) continue;
      const x = texts.reference(n);
      const s = x && texts.symbolAt(n);
      const isIt = x ? (s ? s.declarations?.some((d) => this.rowOf(d)) : true) && texts.isWritten(x) : ts.isStringLiteralLike(n) && ts.isCallExpression(n.parent) && /^(Object\.defineProperty|Reflect\.set)$/.test(n.parent.expression.getText());
      if (isIt) return `${this.p.at(n)} puts something else in the place of ${name}`;
    }
    return undefined;
  }

  /** Interceptors and defaults of axios, and plugins of superagent. One that is not understood can change each request. */
  private isChanged(row: Row, texts: Texts): string | undefined {
    const [name = ""] = row.from;
    if (!this.changes.has(name)) this.changes.set(name, row.base ? this.findInterceptor(texts) : this.findPlugin(texts));
    return this.changes.get(name);
  }

  private findPlugin(texts: Texts): string | undefined {
    for (const n of texts.mentions("use")) {
      const x = texts.reference(n);
      const d = x && texts.symbolAt(n)?.declarations?.[0];
      if (d && !isTest(n) && !this.p.names.isInside(d) && this.p.names.module(d.getSourceFile()) === "superagent") return `${this.p.at(n)} uses a plugin that can change it`;
    }
    return undefined;
  }

  private findInterceptor(texts: Texts): string | undefined {
    const isOf = (n: Mention): ts.Expression | undefined => {
      const x = texts.reference(n);
      const of = x && (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x)) ? x.expression : undefined;
      return of && this.objectOf(of)?.base ? x : undefined;
    };
    for (const n of texts.mentions("defaults")) {
      const x = isTest(n) ? undefined : isOf(n);
      const what = x && texts.changeOf(x);
      if (what === undefined || /^(headers|timeout|withCredentials|params|responseType|validateStatus|xsrf\w+|maxRedirects|httpAgent|httpsAgent|signal)$/.test(what)) continue;
      if (what === "baseURL") this.hasOtherBase = true;
      else return `${this.p.at(n)} changes the defaults of axios`;
    }
    for (const n of texts.mentions("interceptors")) {
      const x = isTest(n) ? undefined : isOf(n);
      if (!x) continue;
      const kind = whole(x).parent;
      if (ts.isPropertyAccessExpression(kind) && kind.name.text === "response") continue;
      const use = ts.isPropertyAccessExpression(kind) && kind.name.text === "request" ? whole(kind).parent : undefined;
      if (use && ts.isPropertyAccessExpression(use) && /^(eject|clear)$/.test(use.name.text)) continue;
      const call = use && ts.isPropertyAccessExpression(use) && use.name.text === "use" && ts.isCallExpression(use.parent) ? use.parent : undefined;
      const [f] = call?.arguments ?? [];
      if (!f || !this.keeps(f, texts)) return `${this.p.at(n)} has an interceptor that can change it`;
    }
    return undefined;
  }

  /** Whether an interceptor gives back the options that it got, with the same address and method. */
  private keeps(value: ts.Expression, texts: Texts): boolean {
    const f = texts.oneFunction(value);
    const own = f?.parameters[0]?.name;
    if (!f || !own || !ts.isIdentifier(own) || !("body" in f) || !f.body) return value.kind === ts.SyntaxKind.NullKeyword || value.getText() === "undefined";
    const s = this.p.checker.getSymbolAtLocation(own);
    const isOwn = (e: ts.Expression | undefined): boolean => {
      const x = e && bare(e);
      if (!x) return false;
      if (ts.isIdentifier(x)) return this.p.meaning(x).symbol === s;
      return ts.isCallExpression(x) && (x.expression.getText() === "Promise.reject" || (x.expression.getText() === "Promise.resolve" && isOwn(x.arguments[0])));
    };
    const body = f.body as ts.ConciseBody;
    const isFine = (n: ts.Node, isInner: boolean): boolean => {
      if (ts.isReturnStatement(n) && !isInner && !isOwn(n.expression)) return false;
      if (ts.isIdentifier(n) && n !== own && n.text === own.text && this.p.meaning(n).symbol === s) {
        const { parent } = whole(n);
        const isBack = (ts.isReturnStatement(parent) && !isInner) || (ts.isCallExpression(parent) && parent.expression.getText() === "Promise.resolve");
        const what = isBack ? undefined : texts.changeOf(n);
        if (what !== undefined && !/^(headers|params|data|timeout|withCredentials|signal|cancelToken|responseType|metadata)$/.test(what)) return false;
      }
      return !ts.forEachChild(n, (c) => !isFine(c, isInner || ts.isFunctionLike(n)));
    };
    return ts.isBlock(body) ? isFine(body, false) : isOwn(body);
  }

  // ### A client as a value

  /** The key in `useSWR(key, f)`. */
  readonly keyFor = (call: ts.Node, f?: ts.Node): ts.Expression | undefined => {
    if (!ts.isCallExpression(call) || !ts.isIdentifier(bare(call.expression)) || call.arguments.some(ts.isSpreadElement)) return undefined;
    const by = this.packageOf(call.expression);
    const row = by && by.name === undefined ? keyed.find((k) => k.from.includes(by.package)) : undefined;
    const a = row && call.arguments[row.by];
    return row && a && (f === undefined || bare(a) === f) ? call.arguments[row.key] : undefined;
  };

  /** What `useSWR(key, axios.get)` sends. */
  readKeyed(value: ts.Expression, url: Option[], texts: Texts): Option[] | string {
    const m = this.memberOf(value);
    const changed = m ? this.isChanged(m.row, texts) : this.changedAt("fetch", texts);
    if (changed !== undefined) return changed;
    const verb = m?.row.verbs?.[m.name];
    return m ? request(verb ? said(verb[0]) : lost, verb ? url : lost, this.base(m.row, m.object, none, texts)) : request(none, url);
  }

  /** Whether the word alone allows that this names a function that sends. */
  mayBeFunction(id: ts.Identifier): boolean {
    return clients.some((r) => r.name === id.text || (r.verbs && Object.hasOwn(r.verbs, id.text))) || id.text === "Request";
  }

  /** Whether this stands for a function that sends, such as `fetch` and `axios.get`. */
  isFunction(e: ts.Expression): boolean {
    const f = bare(e);
    const m = this.memberOf(f);
    if (m) return m.name === "request" || Object.hasOwn(m.row.verbs ?? {}, m.name);
    const id = ts.isIdentifier(f) ? f : ts.isPropertyAccessExpression(f) && ts.isIdentifier(f.name) ? f.name : undefined;
    if (!id) return false;
    const { symbol, known } = this.p.meaning(id);
    if (!symbol) return !known && ts.isIdentifier(f) && id.text === "fetch";
    return (symbol.declarations ?? []).some((d) => this.rowOf(d) !== undefined);
  }

  /** The name of a client that is known and not read, if this calls one. */
  unread(n: ts.CallExpression | ts.NewExpression): string | undefined {
    const f = bare(n.expression);
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    // `axios[method](url)`
    if (ts.isElementAccessExpression(f)) return this.objectOf(f.expression) && "a method whose name is computed";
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

  /** The words of which a file needs one before it can send something. */
  static readonly words = new RegExp(`\\b(${["fetch", "fetchEventSource", "Request", "EventSource", "superagent", "axios", "swr", "WebSocket", "sendBeacon", "XMLHttpRequest", "https?", ...others.at(-1)!.from].join("|")})\\b`);
}
