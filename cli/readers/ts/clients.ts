// The clients that send an HTTP request, one row for each. A client is known by what declares it: a function of the repository with the name `fetch` is none.
import fs from "node:fs";
import { isBuiltin } from "node:module";
import path from "node:path";
import ts from "typescript";
import { bare, isFunctionValue, memberName, whole } from "./names.js";
import { isRequire, type Program } from "./program.js";
import { missing, pairs, replaces, soleSlot, type Mention, type Option, type Texts, type Value } from "./texts.js";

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
const keyed: readonly { from: readonly string[]; key: number; by: number }[] = [{ from: ["swr", "swr/immutable", "swr/infinite"], key: 0, by: 1 }];
/** They all call a function that a component above gave to `SWRConfig`, if they get none. */
const keyedElsewhere = /^swr(\/|$)/;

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
const plainRequest = (method: Option[], url: Option[], base = none): Option[] => pairs(pairs(method, url, (x, y) => [...x, ...y]), base, (x, y) => [...x, ...y]);

/** A change to a client: how one sees it, which client it is if that is known, and what it can change: the base address, the method if a call has none, the
 * address if it has one of these words, or each request. */
interface Change { why: string; of: ts.Node | "all" | undefined; what: "base" | "options" | "each" | "words"; words?: readonly string[] }

/** The name of what is declared here: `fetch` for a function or a member, `EventSource` for what `new EventSource()` calls. */
function nameOf(d: ts.Node): string | undefined {
  let n: ts.Node | undefined = d;
  while (n && (ts.isConstructorDeclaration(n) || ts.isConstructSignatureDeclaration(n) || ts.isCallSignatureDeclaration(n) || ts.isTypeLiteralNode(n) || ts.isFunctionTypeNode(n))) n = n.parent;
  return n && "name" in n ? memberName(n.name as ts.Node) : undefined;
}

/** What stands for a function in a declaration file: `declare const get: (u: string) => …` has it in its type. */
const codeDeclaration = (d: ts.Node): ts.Node => (ts.isVariableDeclaration(d) && d.type && ts.isFunctionTypeNode(d.type) ? d.type : d);

/** What `fetch` takes, in the types of a library. */
const takesRequest = /\bRequestInit\b|\bRequestInfo\b|\btypeof (globalThis\.|window\.)?fetch\b/;

/** `window`, also as `(window as any)`. */
const isGlobalObject = (e: ts.Expression): boolean => /^(globalThis|window|self|global)$/.test(bare(e).getText());

const isGlobalFetch = (e: ts.Expression): boolean => /^(globalThis|window|self|global)\.fetch$/.test(bare(e).getText());

/** Whether a function gives all that it gets to `fetch`, each time and unchanged: `f(...args)`, `f(u, o)` or `f.apply(x, args)`. Its parameters are for nothing else but to be read. `isFetch` knows the other
 * one. */
function forwards(f: ts.SignatureDeclaration, isFetch: (e: ts.Expression) => boolean, own = f.parameters): boolean {
  if (!("body" in f) || !f.body || !own.length || own.some((x) => !ts.isIdentifier(x.name) || x.initializer) || /\barguments\b/.test(f.getText())) return false;
  const names = own.map((x) => (x.name as ts.Identifier).text);
  const isRest = own.length === 1 && !!own[0]!.dotDotDotToken || own !== f.parameters;
  if (!isRest && own.some((x) => x.dotDotDotToken)) return false;
  let is = false, isOther = false;
  const passed = new Set<ts.Node>();
  const visit = (n: ts.Node): void => {
    if (ts.isIdentifier(n) && names.includes(n.text) && !own.some((x) => x.name === n)) {
      const up = n.parent;
      if ((ts.isPropertyAccessExpression(up) || ts.isPropertyAssignment(up)) && up.name === n) return;
      const spread = ts.isSpreadElement(up) ? up : n;
      const call = spread.parent;
      if (ts.isCallExpression(call) && call.expression !== spread) {
        const to = bare(call.expression);
        const apply = ts.isPropertyAccessExpression(to) && /^(apply|call)$/.test(to.name.text) ? to : undefined;
        const given = apply ? call.arguments.slice(1) : [...call.arguments];
        const fits = isRest ? given.length === 1 && given[0] === spread && ts.isSpreadElement(spread) !== (apply?.name.text === "apply") : given.length === names.length && given.every((x, i) => ts.isIdentifier(x) && x.text === names[i]);
        if (fits && isFetch(apply ? apply.expression : to)) { is = true; passed.add(call); return; }
      }
      isOther = true;
    }
    ts.forEachChild(n, visit);
  };
  visit(f);
  // Another call of `fetch` in it is one more request.
  const isAlone = (n: ts.Node): boolean => !(ts.isCallExpression(n) && !passed.has(n) && isFetch(n.expression)) && !ts.forEachChild(n, (c) => !isAlone(c));
  return is && !isOther && isAlone(f);
}

/** Whether the function with this name in a file of a library does that, also through another one of the file. */
function passesOn(sf: ts.SourceFile, name: string, depth = 4): boolean {
  let own: ts.SignatureDeclaration | undefined;
  let other = name;
  for (const s of sf.statements) if (ts.isExportDeclaration(s) && !s.moduleSpecifier && s.exportClause && ts.isNamedExports(s.exportClause)) for (const e of s.exportClause.elements) if (e.name.text === name && e.propertyName) other = e.propertyName.text;
  let several = false;
  for (const s of sf.statements) {
    if (ts.isFunctionDeclaration(s) && s.name?.text === other) { several ||= own !== undefined; own = s; }
    if (ts.isVariableStatement(s)) for (const d of s.declarationList.declarations) if (ts.isIdentifier(d.name) && d.name.text === other) { several ||= own !== undefined || !(s.declarationList.flags & ts.NodeFlags.Const); const f = d.initializer && bare(d.initializer); own = f && isFunctionValue(f) ? f : undefined; if (!own) return false; }
  }
  if (!own || several || new RegExp(`\\b${other}\\s*=[^=>]`).test(sf.text.replace(new RegExp(`const\\s+${other}\\s*=`), ""))) return false;
  if (/\b(globalThis|window|self|global)\.fetch\s*=[^=]/.test(sf.text)) return false;
  const isLocal = (n: string): boolean => sf.statements.some((s) => (ts.isFunctionDeclaration(s) && s.name?.text === n) || (ts.isVariableStatement(s) && s.declarationList.declarations.some((d) => d.name.getText().includes(n))) || (ts.isImportDeclaration(s) && !!s.importClause && new RegExp(`\\b${n}\\b`).test(s.importClause.getText())));
  return forwards(own, (e) => isGlobalFetch(e) || (ts.isIdentifier(e) && (e.text === "fetch" && !isLocal("fetch") || (depth > 0 && e.text !== other && passesOn(sf, e.text, depth - 1)))));
}

export class Clients {
  constructor(private readonly p: Program) {}

  // ### Which client

  private readonly packages = new Set([...clients.flatMap((r) => r.from), ...others.flatMap((o) => o.from), ...keyed.flatMap((k) => k.from)]);
  /** Whether this call can be one of a client, from what declares it. It is asked for each call of the repository, so it is quick. */
  canSend(n: ts.CallExpression | ts.NewExpression): boolean {
    const f = bare(n.expression);
    const named = this.p.named(f)?.declarations;
    // What the name stands for says enough if it is a function or a method. To find the signature of the call takes much longer.
    if (named?.length && named.every((d) => (ts.isFunctionLike(d) || ts.isClassLike(d)) && !this.canDeclare(d, n))) return false;
    if (ts.isCallExpression(n) && isFunctionValue(f)) return false;
    const t = this.p.checker.getTypeAtLocation(f);
    const all = this.signatures(t, n);
    return !all.length || all.some((s) => !s.declaration || this.canDeclare(s.declaration, n));
  }

  /** The signatures of a call, also of each function that can be there: `(on ? fetch : other)(url)`. */
  private signatures(t: ts.Type, n: ts.CallExpression | ts.NewExpression): readonly ts.Signature[] {
    return t.isUnion() ? t.types.flatMap((x) => this.signatures(x, n)) : this.p.checker.getSignaturesOfType(t, ts.isNewExpression(n) ? ts.SignatureKind.Construct : ts.SignatureKind.Call);
  }

  private canDeclare(d: ts.Node, n: ts.CallExpression | ts.NewExpression): boolean {
    const sf = d.getSourceFile();
    // A file of the repository can declare `fetch` for others.
    if (this.p.names.isInside(d)) return sf.isDeclarationFile || /\bdeclare\b/.test(sf.text) || this.p.isAny(this.p.checker.getTypeAtLocation(n.expression));
    const module = this.p.names.module(sf);
    if (this.handsOn(d)) return true;
    if (!runtime.includes(module)) return this.packages.has(module) || /^swr(\/|$)/.test(module);
    return /^(fetch|EventSource|WebSocket|Request|sendBeacon|open|request|get|stream|pipeline|connect|call|apply|bind)$/.test(nameOf(d) ?? "");
  }

  isObject(e: ts.Expression): boolean { return this.objectOf(e) !== undefined; }
  isObjectType(t: ts.Type): boolean { return this.rowOfType(t) !== undefined; }

  private readonly holders = new Map<ts.Type, boolean>();
  /** Whether an object of the repository has such an object in a member, also two members down. */
  holds(t: ts.Type, depth = 2): boolean {
    const known = this.holders.get(t);
    if (known !== undefined) return known;
    if (!(t.flags & ts.TypeFlags.Object) || depth === 0) return false;
    this.holders.set(t, false);
    const is = this.p.checker.getPropertiesOfType(t).some((s) => {
      const d = s.valueDeclaration;
      if (!d || !this.p.names.isInside(d) || ts.isMethodDeclaration(d)) return false;
      const own = this.p.checker.getTypeOfSymbol(s);
      return this.isObjectType(own) || this.holds(own, depth - 1);
    });
    if (is || depth === 2) this.holders.set(t, is); else this.holders.delete(t);
    return is;
  }

  private readonly handers = new Map<ts.Node, "same" | "unknown" | undefined>();
  /** Whether a function of a library takes what `fetch` takes, by its type, and then whether its JavaScript hands all of that on to `fetch`. */
  private handsOn(d: ts.Node): "same" | "unknown" | undefined {
    if (this.handers.has(d)) return this.handers.get(d);
    this.handers.set(d, undefined);
    const sf = d.getSourceFile();
    const name = nameOf(d);
    if (!name || !("parameters" in d) || !sf.isDeclarationFile || !/\/node_modules\//.test(sf.fileName) || this.packages.has(this.p.names.module(sf))) return undefined;
    const takes = (d.parameters as ts.NodeArray<ts.ParameterDeclaration>).map((x) => x.type?.getText() ?? "").join(" ");
    if (!takesRequest.test(takes) || (ts.isConstructorDeclaration(d) || ts.isConstructSignatureDeclaration(d))) return undefined;
    const file = sf.fileName.replace(/\.d\.([cm]?)ts$/, ".$1js");
    const is = fs.existsSync(file) && passesOn(ts.createSourceFile(file, fs.readFileSync(file, "utf8"), ts.ScriptTarget.Latest, true), name) ? "same" as const : "unknown" as const;
    this.handers.set(d, is);
    return is;
  }

  private takers: ReadonlySet<string> | undefined;
  /** The names of all such functions in the libraries of the program, also in a class. A name in the repository says nothing, since `import * as lib` or another export can bring it. */
  private get library(): ReadonlySet<string> {
    if (this.takers) return this.takers;
    const all = new Set<string>();
    const visit = (n: ts.Node): void => { if (this.handsOn(n)) all.add(nameOf(n)!); ts.forEachChild(n, visit); };
    for (const sf of this.p.program.getSourceFiles()) if (sf.isDeclarationFile && /\/node_modules\//.test(sf.fileName) && takesRequest.test(sf.text) && !this.packages.has(this.p.names.module(sf))) visit(sf);
    return this.takers = all;
  }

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
    return clients.find((r) => r.name === name && r.from.includes(module)) ?? (this.handsOn(d) === "same" ? clients[0] : undefined);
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
    return this.rowOfType(t);
  }

  private readonly rows = new Map<ts.Type, Row | undefined>();
  private rowOfType(t: ts.Type): Row | undefined {
    if (!this.rows.has(t)) this.rows.set(t, this.findRow(t));
    return this.rows.get(t);
  }

  private findRow(t: ts.Type): Row | undefined {
    return clients.find((r) => {
      const s = r.has === undefined || this.p.isAny(t) ? undefined : this.p.checker.getPropertyOfType(this.p.checker.getNonNullableType(t), r.has);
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
    const hook = ts.isIdentifier(f) ? this.packageOf(f) : undefined;
    if (hook && hook.name === undefined && keyedElsewhere.test(hook.package) && args[0] && !args.some((a, i) => i > 0 && this.p.isCallable(a))) {
      return texts.key(args[0]).length && !this.given(texts) ? "it calls a function that is given elsewhere" : undefined;
    }
    let row = this.rowOf(d);
    if (!row && ts.isIdentifier(f) && !this.p.meaning(f).symbol) {
      const by = this.packageOf(f);
      row = clients.find((r) => r.name === (by?.name ?? f.text) && r.from.includes(by?.package ?? "js"));
    }
    // `(window as any).fetch("/users")`
    if (!row && !d && ts.isPropertyAccessExpression(f) && isGlobalObject(f.expression)) row = clients.find((r) => r.name === f.name.text && r.from.includes("js"));
    if (row) {
      if (!this.isAlways(f)) return "one of several functions is called";
      const changed = this.changedAt(row.name!, texts);
      if (changed !== undefined) return changed;
      if (row.options === undefined) return plainRequest(none, at(0));
      return plainRequest(this.first(at(row.options, ["method"]), at(0, [methodOf]), texts), at(0, [urlOf]));
    }
    const m = this.memberOf(f);
    const row2 = m?.row ?? (ts.isCallExpression(n) ? this.objectOf(f) : undefined);
    if (!row2) return this.isMember(d) ? `${f.getText().slice(0, 40)} is a client that is not followed` : undefined;
    const verb = m && row2.verbs && Object.hasOwn(row2.verbs, m.name) ? row2.verbs[m.name] : undefined;
    const isRequest = m?.name === "request" && row2.call === "options";
    if (m && !verb && !isRequest) return undefined;
    const client = m ? m.object : f;
    const changes = this.changesOf(row2, client, texts);
    const words = changes.filter((c) => c.words);
    const request = (...a: Parameters<typeof plainRequest>): Option[] => plainRequest(...a).map((o) => (words.length ? { ...o, when: new Map([...o.when, [replaces, { is: JSON.stringify(words.map((c) => [c.why, ...c.words!])), in: n.getSourceFile() }]]) } : o));
    const each = changes.find((c) => c.what === "each");
    if (each) return each.why;
    if (verb) return request(said(verb[0]), at(0), this.base(row2, client, verb[1] === undefined ? none : at(verb[1], [row2.base?.at ?? ""]), texts));
    const [first, second] = args;
    if (!first || args.some(ts.isSpreadElement)) return request(lost, lost);
    if (row2.call === "method first" && !m) return second && !this.p.isCallable(second) ? request(at(0), at(1)) : request(none, at(0));
    const isText = (this.p.checker.getTypeAtLocation(first).flags & ts.TypeFlags.StringLike) !== 0;
    const options = isText && !isRequest ? 1 : 0;
    const method = this.first(at(options, ["method"]), client && !changes.some((c) => c.what === "options") ? texts.settle(texts.of(client, [verbOf])) : lost, texts);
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
    return this.first(own, client && !this.changesOf(row, client, texts).some((c) => c.what !== "words") ? texts.settle(texts.of(client, [baseOf])) : lost, texts);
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
      if (e.arguments.some(ts.isSpreadElement)) return lost;
      const own = e.arguments[0] ? texts.of(e.arguments[0], [name === baseOf ? m.row.base.at : "method"]) : none;
      // A client that another one makes starts with what that one has.
      return m.object ? this.first(own, texts.of(m.object, [name]), texts) : lost;
    }
    if (!ts.isIdentifier(e)) return undefined;
    const d = this.p.meaning(e).symbol?.valueDeclaration;
    return d ? (this.p.names.isInside(d) ? undefined : none) : this.packageOf(e) ? none : undefined;
  };

  // ### What changes a client for each of its calls

  private readonly changes = new Map<string, readonly Change[]>();
  private changed(name: string, find: () => readonly Change[]): readonly Change[] {
    let all = this.changes.get(name);
    if (!all) this.changes.set(name, (all = find()));
    return all;
  }

  /** Whether a file is a test, by its name or since it uses a library for tests. What it puts in the place of a client is not there when the program runs. */
  private isTest(n: ts.Node): boolean {
    const sf = n.getSourceFile();
    return /(^|\/)(__tests__|__mocks__)\/|[.-](test|spec)\.[cm]?[jt]sx?$/.test(this.p.names.inside(sf.fileName) ?? sf.fileName) || /["'](vitest|@jest\/globals|@testing-library\/[\w/-]+|jest-fetch-mock|@playwright\/test)["']|\b(jest|vi)\.(fn|mock|spyOn|stubGlobal)\b/.test(sf.text) || this.isSetup(sf.fileName);
  }

  private readonly setups = new Map<string, string>();
  /** Whether the settings of a test runner in a folder above name this file, as in `setupFiles: ["./setup.ts"]`. */
  private isSetup(file: string): boolean {
    const name = path.basename(file).replace(/\.[^.]+$/, "");
    for (let dir = path.dirname(file); this.p.names.inside(dir + "/x") !== undefined; dir = path.dirname(dir)) {
      let text = this.setups.get(dir);
      if (text === undefined) {
        const files = ["jest.config", "vitest.config", "vite.config"].flatMap((x) => ["js", "cjs", "mjs", "ts", "mts", "cts"].map((end) => `${dir}/${x}.${end}`)).concat(dir + "/package.json", dir + "/jest.config.json");
        // Only what follows such a word up to the end of its list.
        text = files.filter((f) => fs.existsSync(f)).flatMap((f) => fs.readFileSync(f, "utf8").match(/\b(setupFiles|setupFilesAfterEnv|globalSetup)\b["']?\s*:\s*(\[[^\]]*\]|["'][^"']*["'])/g) ?? []).join("\n");
        this.setups.set(dir, text);
      }
      if (new RegExp(`[/"']${name.replace(/[^\w-]/g, "\\$&")}(\\.\\w+)?["']`).test(text)) return true;
      if (dir === path.dirname(dir)) break;
    }
    return false;
  }

  /** `window.fetch = …` puts something else in the place of the client. */
  private changedAt(name: string, texts: Texts): string | undefined {
    return this.changed(name, () => {
      for (const n of texts.mentions(name)) {
        if (this.isTest(n)) continue;
        const x = texts.reference(n);
        const s = x && texts.symbolAt(n);
        let call: ts.Node = n.parent;
        while (ts.isObjectLiteralElement(call) || ts.isObjectLiteralExpression(call)) call = call.parent;
        const isIt = x && x !== n || (x && ts.isBinaryExpression(whole(x).parent)) ? (s ? s.declarations?.some((d) => this.rowOf(d)) : true) && texts.isWritten(x!)
          : ts.isCallExpression(call) && /^(Object\.(defineProperty|assign|defineProperties)|Reflect\.set)$/.test(call.expression.getText()) && /^(window|globalThis|self|global)$/.test(bare(call.arguments[0] ?? call.expression).getText().replace(/ as .*/, ""));
        if (isIt && name === "fetch" && x && this.isSameFetch(x)) continue;
        if (isIt) return [{ why: `${this.p.at(n)} puts something else in the place of ${name}`, of: "all", what: "each" }];
      }
      return [];
    })[0]?.why;
  }

  /** `window.fetch = (...args) => real(...args)`: each request stays as it is. Also with a `Proxy` whose `apply` does that. */
  isSameFetch(x: ts.Expression): boolean {
    const at = whole(x).parent;
    if (!ts.isBinaryExpression(at) || at.left !== whole(x) || at.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return false;
    const by = bare(at.right);
    if (isFunctionValue(by)) return forwards(by, (e) => this.isFetch(e));
    if (!ts.isNewExpression(by) || by.expression.getText() !== "Proxy" || !by.arguments?.[0] || !this.isFetch(by.arguments[0])) return false;
    const o = by.arguments[1] && bare(by.arguments[1]);
    const [m, ...more] = o && ts.isObjectLiteralExpression(o) ? o.properties : [];
    const f = m && !more.length && m.name && memberName(m.name) === "apply" ? (ts.isMethodDeclaration(m) ? m : ts.isPropertyAssignment(m) && isFunctionValue(bare(m.initializer)) ? bare(m.initializer) as ts.ArrowFunction : undefined) : undefined;
    const target = f?.parameters[0]?.name.getText();
    const args = f?.parameters[2];
    return !!f && !!args && target !== undefined && forwards(f, (e) => e.getText() === target, ts.factory.createNodeArray([args]));
  }

  /** `fetch`, also as a constant that kept it: `const real = window.fetch` and `fetch.bind(window)`. */
  private isFetch(value: ts.Expression, depth = 4): boolean {
    const e = bare(value);
    const d = ts.isIdentifier(e) ? this.p.meaning(e).symbol?.valueDeclaration : undefined;
    if (d && depth > 0 && this.p.names.isInside(d) && ts.isVariableDeclaration(d)) return !!d.initializer && (ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) !== 0 && this.isFetch(d.initializer, depth - 1);
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "bind" && e.arguments.length === 1) return this.isFetch(e.expression.expression, depth - 1);
    return /(^|\.)fetch$/.test(e.getText()) && this.isFunction(e);
  }

  /** What can have changed this client. A change to a client that is not known can be one to this. */
  private changesOf(row: Row, client: ts.Expression | undefined, texts: Texts): readonly Change[] {
    const all = this.changed(row.from[0] ?? "", () => (row.base ? this.findChanges(texts) : this.findPlugin(texts)));
    if (!all.length) return all;
    const of = client && this.clientAt(client);
    return all.filter((c) => c.of === "all" || c.of === undefined || of === undefined || c.of === of);
  }

  /** The place that makes this client, or that imports the one that the package has. Nothing if several can be there. */
  private clientAt(value: ts.Expression, depth = 6): ts.Node | undefined {
    const e = bare(value);
    if (!ts.isIdentifier(e) || depth === 0) return ts.isCallExpression(e) ? e : undefined;
    const d = this.p.meaning(e).symbol?.valueDeclaration;
    if (d && !this.p.names.isInside(d)) return d.getSourceFile();
    return d && ts.isVariableDeclaration(d) && d.initializer && ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const ? this.clientAt(d.initializer, depth - 1) : undefined;
  }

  private findPlugin(texts: Texts): Change[] {
    const all: Change[] = [];
    for (const n of texts.mentions("use")) {
      const isApart = ts.isBindingElement(n.parent) && this.takenFrom(n) !== undefined;
      const d = texts.reference(n) && texts.symbolAt(n)?.declarations?.[0];
      if (!this.isTest(n) && (isApart || (d && !this.p.names.isInside(d) && this.p.names.module(d.getSourceFile()) === "superagent"))) all.push({ why: `${this.p.at(n)} uses a plugin that can change it`, of: "all", what: "each" });
    }
    return all;
  }

  /** The client in `const { defaults } = axios`, for the name in the pattern. */
  private takenFrom(n: Mention): ts.Expression | undefined {
    const up = n.parent;
    if (!ts.isBindingElement(up) || (up.propertyName ?? up.name) !== n || !ts.isObjectBindingPattern(up.parent)) return undefined;
    const from = up.parent.parent;
    return ts.isVariableDeclaration(from) && from.initializer && this.objectOf(from.initializer) ? from.initializer : undefined;
  }

  /** Defaults and interceptors of axios. */
  private findChanges(texts: Texts): Change[] {
    const all: Change[] = [];
    const isGlobal = (e: ts.Expression): boolean => { const at = this.clientAt(e); return at !== undefined && ts.isSourceFile(at); };
    const each = (name: string, f: (n: Mention, x: ts.Expression | undefined, client: ts.Expression) => void): void => {
      for (const n of texts.mentions(name)) {
        if (this.isTest(n)) continue;
        const apart = this.takenFrom(n);
        const x = texts.reference(n);
        const of = x && (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x)) && this.objectOf(x.expression)?.base ? x.expression : undefined;
        if (apart) f(n, undefined, apart);
        else if (of) f(n, x, of);
      }
    };
    each("defaults", (n, x, client) => {
      const change = x ? texts.changeOf(x) : "?";
      if (change === undefined || /^(headers|timeout|withCredentials|params|paramsSerializer|responseType|validateStatus|xsrf\w+|max\w+|httpAgent|httpsAgent|signal|transformRe(quest|sponse))$/.test(change)) return;
      let at: ts.Node = n;
      while (!ts.isStatement(at) && !ts.isSourceFile(at)) at = at.parent;
      const what = change === "baseURL" ? "base" : change === "adapter" || /\badapter\b/.test(at.getText()) ? "each" : "options";
      // Each client that is made later starts with what the one of the package has.
      all.push({ why: `${this.p.at(n)} changes the defaults of axios`, of: isGlobal(client) ? "all" : this.clientAt(client), what });
    });
    each("interceptors", (n, x, client) => {
      const kind = x && whole(x).parent;
      if (kind && ts.isPropertyAccessExpression(kind) && kind.name.text === "response") return;
      const use = kind && ts.isPropertyAccessExpression(kind) && kind.name.text === "request" ? whole(kind).parent : undefined;
      if (use && ts.isPropertyAccessExpression(use) && /^(eject|clear)$/.test(use.name.text)) return;
      const call = use && ts.isPropertyAccessExpression(use) && use.name.text === "use" && ts.isCallExpression(use.parent) ? use.parent : undefined;
      const [f] = call?.arguments ?? [];
      const words = f && this.keeps(f, texts);
      if (!words || words.length) all.push({ why: `${this.p.at(n)} has an interceptor that can change it`, of: this.clientAt(client), ...(words ? { what: "words", words } : { what: "each" }) });
    });
    return all;
  }

  /** The words that an interceptor puts another text in the place of, in the address. None if it gives back the options that it got, with the same address and method, and nothing
   * if that is not sure. */
  private keeps(value: ts.Expression, texts: Texts): string[] | undefined {
    const f = texts.oneFunction(value);
    const first = f?.parameters[0]?.name;
    if (!f || !first || !ts.isIdentifier(first) || !("body" in f) || !f.body) return value.kind === ts.SyntaxKind.NullKeyword || value.getText() === "undefined" ? [] : undefined;
    const same = /^(headers|params|data|timeout|withCredentials|signal|cancelToken|responseType|metadata)$/;
    const symbolOf = (n: ts.Node): ts.Symbol | undefined => this.p.checker.getSymbolAtLocation(n);
    const own = new Set([symbolOf(first)]);
    const isOwn = (e: ts.Expression | undefined): boolean => {
      const x = e && bare(e);
      if (!x) return false;
      if (ts.isIdentifier(x)) return own.has(this.p.meaning(x).symbol);
      if (ts.isObjectLiteralExpression(x)) return !!x.properties[0] && ts.isSpreadAssignment(x.properties[0]) && isOwn(x.properties[0].expression) && x.properties.slice(1).every((m) => !ts.isSpreadAssignment(m) && same.test(memberName(m.name) ?? ""));
      return ts.isCallExpression(x) && (x.expression.getText() === "Promise.reject" || (x.expression.getText() === "Promise.resolve" && isOwn(x.arguments[0])));
    };
    const words: string[] = [];
    /** `c.url = c.url.replace(/word/, x)` */
    const isReplaced = (n: ts.Identifier): boolean => {
      const at = whole(whole(n).parent).parent;
      if (!ts.isBinaryExpression(at) || at.operatorToken.kind !== ts.SyntaxKind.EqualsToken || !/^\w+\.url$/.test(at.left.getText())) return false;
      const call = bare(at.right);
      const by = ts.isCallExpression(call) ? bare(call.expression) : undefined;
      const what = ts.isCallExpression(call) && call.arguments[0] ? bare(call.arguments[0]) : undefined;
      const word = what && ts.isStringLiteral(what) ? what.text : what && ts.isRegularExpressionLiteral(what) ? /^\/([\w-]+)\/g?$/.exec(what.text)?.[1] : undefined;
      if (!word || !by || !ts.isPropertyAccessExpression(by) || !/^replace(All)?$/.test(by.name.text) || by.expression.getText().replace(/[?!]/g, "") !== at.left.getText()) return false;
      words.push(word);
      return true;
    };
    const body = f.body as ts.ConciseBody;
    const isFine = (n: ts.Node, isInner: boolean): boolean => {
      if (ts.isReturnStatement(n) && !isInner && !isOwn(n.expression)) return false;
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && ts.getCombinedNodeFlags(n) & ts.NodeFlags.Const && isOwn(n.initializer)) { own.add(symbolOf(n.name)); return true; }
      if (ts.isIdentifier(n) && n !== first && own.has(this.p.meaning(n).symbol)) {
        const { parent } = whole(n);
        const isBack = (ts.isReturnStatement(parent) && !isInner) || (ts.isCallExpression(parent) && parent.expression.getText() === "Promise.resolve") || ts.isSpreadAssignment(parent);
        const what = isBack ? undefined : texts.changeOf(n);
        if (what !== undefined && !same.test(what) && !(what === "url" && isReplaced(n))) return false;
      }
      return !ts.forEachChild(n, (c) => !isFine(c, isInner || ts.isFunctionLike(n)));
    };
    return (ts.isBlock(body) ? isFine(body, false) && !this.canEnd(f) : isOwn(body)) ? words : undefined;
  }

  /** Whether a function can end without a `return`, as far as the checker knows. */
  private canEnd(f: ts.SignatureDeclaration): boolean {
    const t = this.p.checker.getSignatureFromDeclaration(f)?.getReturnType();
    return !!t && (t.flags & (ts.TypeFlags.Void | ts.TypeFlags.Undefined)) !== 0;
  }

  // ### A client as a value

  /** The key in `useSWR(key, f)`. */
  readonly keyFor = (call: ts.Node, f?: ts.Node): ts.Expression | undefined => {
    if (!ts.isCallExpression(call) || !ts.isIdentifier(bare(call.expression)) || call.arguments.some(ts.isSpreadElement)) return undefined;
    const by = this.packageOf(call.expression);
    const row = by && by.name === undefined ? keyed.find((k) => k.from.includes(by.package)) : undefined;
    const a = row && call.arguments[row.by];
    if (row && f === undefined && this.withGiven?.calls.includes(call)) return call.arguments[row.key];
    return row && a && (f === undefined || bare(a) === f) ? call.arguments[row.key] : undefined;
  };

  private withGiven: { f: ts.SignatureDeclaration; calls: ts.CallExpression[] } | undefined;
  private isGivenKnown = false;
  /** The one function that `SWRConfig` gives to each `useSWR(key)` without one, and these calls. Nothing if there are several, or one that nobody can tell. */
  given(texts: Texts): { f: ts.SignatureDeclaration; calls: ts.CallExpression[] } | undefined {
    if (this.isGivenKnown) return this.withGiven;
    this.isGivenKnown = true;
    const all = new Set<ts.SignatureDeclaration | undefined>();
    for (const n of texts.mentions("SWRConfig")) {
      const x = this.isTest(n) || !ts.isIdentifier(n) ? undefined : texts.reference(n);
      if (!x || (ts.isJsxClosingElement(x.parent))) continue;
      const up = x.parent;
      const props = ts.isJsxOpeningLikeElement(up) ? up.attributes.properties : ts.isCallExpression(up) && up.arguments[0] === x && up.arguments[1] && ts.isObjectLiteralExpression(bare(up.arguments[1])) ? (bare(up.arguments[1]) as ts.ObjectLiteralExpression).properties : undefined;
      const m = props?.find((q) => (ts.isJsxAttribute(q) || ts.isPropertyAssignment(q)) && q.name.getText() === "value");
      const v = m && ts.isJsxAttribute(m) ? (m.initializer && ts.isJsxExpression(m.initializer) ? m.initializer.expression : undefined) : m && ts.isPropertyAssignment(m) ? m.initializer : undefined;
      const o = v && bare(v);
      if (!o || !ts.isObjectLiteralExpression(o) || o.properties.some((q) => ts.isSpreadAssignment(q) || (q.name && ts.isComputedPropertyName(q.name)))) { all.add(undefined); continue; }
      const own = o.properties.find((q) => q.name?.getText() === "fetcher");
      if (own) all.add(ts.isPropertyAssignment(own) ? texts.oneFunction(own.initializer) : ts.isShorthandPropertyAssignment(own) ? texts.oneFunction(own.name) : undefined);
    }
    const [f] = all;
    if (all.size !== 1 || !f) return undefined;
    const calls: ts.CallExpression[] = [];
    const visit = (n: ts.Node): void => {
      const by = ts.isCallExpression(n) && ts.isIdentifier(bare(n.expression)) ? this.packageOf(n.expression) : undefined;
      if (by && by.name === undefined && keyed.some((k) => k.from.includes(by.package)) && !(n as ts.CallExpression).arguments.some((a, i) => ts.isSpreadElement(a) || (i > 0 && this.p.isCallable(a)))) calls.push(n as ts.CallExpression);
      ts.forEachChild(n, visit);
    };
    for (const sf of this.p.program.getSourceFiles()) if (!sf.isDeclarationFile && this.p.names.inside(sf.fileName) !== undefined && /["']swr\b/.test(sf.text)) visit(sf);
    return this.withGiven = { f, calls };
  }

  /** What `useSWR(key, axios.get)` sends. */
  readKeyed(value: ts.Expression, url: Option[], texts: Texts): Option[] | string {
    const m = this.memberOf(value);
    const changed = m ? this.changesOf(m.row, m.object, texts).find((c) => c.what === "each" || c.what === "words")?.why : this.changedAt("fetch", texts);
    if (changed !== undefined) return changed;
    const verb = m?.row.verbs?.[m.name];
    return m ? plainRequest(verb ? said(verb[0]) : lost, verb ? url : lost, this.base(m.row, m.object, none, texts)) : plainRequest(none, url);
  }

  /** Whether this stands for a function that sends, such as `fetch` and `axios.get`, by its type also under another name. */
  isFunction(e: ts.Expression): boolean {
    const f = bare(e);
    const m = this.memberOf(f);
    if (m) return m.name === "request" || Object.hasOwn(m.row.verbs ?? {}, m.name);
    const id = ts.isIdentifier(f) ? f : ts.isPropertyAccessExpression(f) && ts.isIdentifier(f.name) ? f.name : undefined;
    if (!id) return this.isTyped(f);
    if (this.isTarget(f)) return false;
    const { symbol, known } = this.p.meaning(id);
    if (!symbol && !ts.isIdentifier(f)) return this.isSenderName(id.text) && this.p.isAny(this.p.checker.getTypeAtLocation(f));
    if (!symbol) return !known && id.text === "fetch";
    return (symbol.declarations ?? []).some((d) => this.rowOf(d) !== undefined || this.handsOn(codeDeclaration(d)) !== undefined) || this.isTyped(f);
  }

  private isTyped(e: ts.Expression): boolean { return this.typed(e).some((d) => this.rowOf(d) !== undefined || this.isMember(d) !== undefined || this.handsOn(d) !== undefined); }

  /** Whether each choice of `on ? fetch : other` sends. If `on` decides the address too, the two belong together, and nobody follows that. */
  private isAlways(value: ts.Expression, depth = 4): boolean {
    const e = bare(value);
    if (ts.isConditionalExpression(e)) return [e.whenTrue, e.whenFalse].every((x) => this.isFunction(x) && this.isAlways(x, depth));
    if (ts.isBinaryExpression(e)) return [e.left, e.right].every((x) => this.isFunction(x) && this.isAlways(x, depth));
    const d = ts.isIdentifier(e) && depth > 0 ? this.p.meaning(e).symbol?.valueDeclaration : undefined;
    return !d || !this.p.names.isInside(d) || !ts.isVariableDeclaration(d) || !d.initializer || this.isAlways(d.initializer, depth - 1);
  }

  /** Whether this is the `fetch` that `window.fetch = new Proxy(fetch, { apply(target, …) {} })` gets and only passes on. */
  private isTarget(e: ts.Expression): boolean {
    const d = ts.isIdentifier(e) ? this.p.meaning(e).symbol?.valueDeclaration : undefined;
    const set = d && ts.isParameter(d) ? ts.findAncestor(d, (n) => ts.isNewExpression(n)) : undefined;
    const at = set && whole(set).parent;
    return !!d && !!at && ts.isBinaryExpression(at) && this.isSameFetch(at.left) && ts.isNewExpression(set!) && !!set.arguments?.[1] && ts.findAncestor(d.parent.parent, (n) => n === set!.arguments![1]) !== undefined;
  }

  /** The declarations of the signatures that a value has by its type. */
  typed(e: ts.Expression): ts.Node[] {
    const of = (t: ts.Type): ts.Node[] => (t.isUnion() ? t.types.flatMap(of) : t.getCallSignatures().flatMap((s) => s.declaration ?? []));
    return of(this.p.checker.getTypeAtLocation(e));
  }

  /** The name of a client that is known and not read, if this calls one. */
  unread(n: ts.CallExpression | ts.NewExpression): string | undefined {
    const f = bare(n.expression);
    const d = this.p.checker.getResolvedSignature(n)?.declaration;
    const isAny = this.p.isAny(this.p.checker.getTypeAtLocation(f));
    // `axios[method](url)`
    if (ts.isElementAccessExpression(f) && !ts.isStringLiteralLike(f.argumentExpression) && (this.objectOf(f.expression) || isGlobalObject(f.expression))) return "a method whose name is computed";
    const on = ts.isPropertyAccessExpression(f) || ts.isElementAccessExpression(f) ? this.p.checker.getTypeAtLocation(f.expression) : undefined;
    if (on?.isUnion() && on.types.some((x) => this.isObjectType(x))) return "one of several objects";
    const word = isAny && !d ? this.wordOf(f) : undefined;
    if (word !== undefined && this.isSenderName(word)) return `${word} of a value whose type is any`;
    if (!isAny && this.signatures(this.p.checker.getTypeAtLocation(f), n).some((x) => x.declaration && x.declaration !== d && (this.rowOf(x.declaration) || this.handsOn(x.declaration)))) return "one of several functions";
    if (d && this.p.names.isInside(d) && !isAny) return undefined;
    if (d && this.handsOn(d) === "unknown") return `${nameOf(d) ?? "a function"} of ${this.p.names.module(d.getSourceFile())}`;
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

  /** Whether a member with this name most likely sends, where no type says what it is. */
  private isSenderName(word: string): boolean { return /^(XMLHttpRequest|WebSocket|sendBeacon)$/.test(word) || clients.some((r) => r.name === word) || this.library.has(word); }

  /** The member that is called: `fetch` for `x.fetch`, and for a name that was taken out of `x`. */
  private wordOf(f: ts.Expression): string | undefined {
    if (ts.isPropertyAccessExpression(f)) return f.name.text;
    if (ts.isElementAccessExpression(f) && ts.isStringLiteralLike(f.argumentExpression)) return f.argumentExpression.text;
    const d = ts.isIdentifier(f) ? this.p.meaning(f).symbol?.valueDeclaration : undefined;
    return d && ts.isBindingElement(d) ? memberName(d.propertyName ?? d.name) : undefined;
  }

  /** The package that this value comes from, if it is not installed or has no types: an import, or what one of its functions gave back. Servers have a hole of their own. */
  foreign(value: ts.Expression, texts: Texts, depth = 10): string | undefined {
    const e = bare(value);
    if (depth === 0) return undefined;
    const next = (x: ts.Expression | undefined): string | undefined => x && this.foreign(x, texts, depth - 1);
    const spec = (m: ts.Expression | undefined): string | undefined => {
      if (!m || !ts.isStringLiteralLike(m) || /^([./#~]|@\/)/.test(m.text) || isBuiltin(m.text) || servers.test(m.text) || this.packages.has(m.text)) return undefined;
      // `declare module "x";` says no type either.
      return this.p.checker.getSymbolAtLocation(m)?.declarations?.some((d) => !ts.isModuleDeclaration(d) || d.body) ? undefined : m.text;
    };
    const by = (d: ts.Node | undefined): string | undefined => {
      if (!d) return undefined;
      if (ts.isExportAssignment(d)) return next(d.expression);
      const from = ts.findAncestor(d, (n) => ts.isImportDeclaration(n) || ts.isExportDeclaration(n) || ts.isImportEqualsDeclaration(n) || ts.isBlock(n));
      if (from && ts.isImportEqualsDeclaration(from)) return ts.isExternalModuleReference(from.moduleReference) ? spec(from.moduleReference.expression) : undefined;
      if (from && (ts.isImportDeclaration(from) || ts.isExportDeclaration(from))) {
        const own = from.moduleSpecifier && spec(from.moduleSpecifier);
        if (own !== undefined) return own;
        const name = ts.isImportClause(d) ? "default" : ts.isImportSpecifier(d) || ts.isExportSpecifier(d) ? (d.propertyName ?? d.name).text : undefined;
        if (name === undefined || depth < 2) return undefined;
        if (!from.moduleSpecifier) return ts.isExportSpecifier(d) ? by(this.p.checker.getExportSpecifierLocalTargetSymbol(d)?.declarations?.[0]) : undefined;
        const module = this.p.checker.getSymbolAtLocation(from.moduleSpecifier);
        const there = module?.exports?.get(ts.escapeLeadingUnderscores(name))?.declarations?.[0];
        return there && there !== d ? by(there) : undefined;
      }
      let root = d;
      while (ts.isBindingElement(root)) root = root.parent.parent;
      if (ts.isVariableDeclaration(root) || ts.isPropertyAssignment(root)) return next(root.initializer);
      if (ts.isPropertyDeclaration(root)) return next(root.initializer) ?? texts.mentions(memberName(root.name) ?? "").map((n) => {
        const x = texts.reference(n);
        const up = x && whole(x).parent;
        return up && ts.isBinaryExpression(up) && up.left === whole(x) && up.operatorToken.kind === ts.SyntaxKind.EqualsToken && texts.symbolAt(n)?.valueDeclaration === root ? next(up.right) : undefined;
      }).find((x) => x !== undefined);
      // `import("x").then((m) => m.get("/users"))`
      const call = ts.isParameter(root) && isFunctionValue(root.parent) ? whole(root.parent).parent : undefined;
      const then = call && ts.isCallExpression(call) ? bare(call.expression) : undefined;
      return then && ts.isPropertyAccessExpression(then) && then.name.text === "then" ? next(then.expression) : undefined;
    };
    if (ts.isCallExpression(e)) {
      if (e.expression.kind === ts.SyntaxKind.ImportKeyword || (isRequire as (n: ts.Node) => boolean)(e)) return spec(e.arguments[0]);
      const f = texts.oneFunction(e.expression);
      if (!f || !("body" in f) || !f.body) return next(e.expression);
      if (!ts.isBlock(f.body)) return next(f.body as ts.Expression);
      const visit = (n: ts.Node): string | undefined => (ts.isFunctionLike(n) ? undefined : ts.isReturnStatement(n) ? next(n.expression) : ts.forEachChild(n, visit));
      return visit(f.body);
    }
    if (ts.isNewExpression(e) || ts.isAwaitExpression(e)) return next(e.expression);
    if (ts.isConditionalExpression(e)) return next(e.whenTrue) ?? next(e.whenFalse);
    if (ts.isBinaryExpression(e)) return next(e.left) ?? next(e.right);
    if (ts.isPropertyAccessExpression(e)) return by(this.p.meaning(e.name).symbol?.valueDeclaration) ?? next(e.expression);
    if (ts.isElementAccessExpression(e)) return next(e.expression);
    if (!ts.isIdentifier(e)) return undefined;
    const { symbol, local } = this.p.meaning(e);
    return by(symbol?.declarations?.[0]) ?? by(local);
  }

  private importOf(e: ts.Expression): { package: string; name: string | undefined } | undefined {
    const f = bare(e);
    return this.packageOf(f) ?? (ts.isPropertyAccessExpression(f) ? this.packageOf(f.expression) : undefined);
  }
}
