// Makes small pages that send one request each, or a few, out of forms that real code has: `node pages.ts <folder> <seed> <how many>`. With the seed 0 there is one page for each
// form. Each page is a file `src/k<n>.ts` with a function `page(on)`, which `run.ts` calls with `true` and with `false`. `Suite/Pages.lean` compares what the server saw with
// what `mitos` says: an operation that it calls known has to be among them, and a request that it does not know has to be at a hole.
import fs from "node:fs";

/** An address: the code before it and the expression. `$` is a number that no other page has. */
interface Form { before?: string; is: string; top?: string }
/** Code that sends. `@` is the address. */
interface Sender { before?: string; top?: string; send: string }

const addresses: Record<string, Form> = {
  text: { is: `"/$/a"` },
  slash: { is: `"/$/a/"` },
  colon: { is: `"/$/" + encodeURIComponent("a:b")` },
  encoded: { is: `"/$/" + encodeURIComponent("a/b") + "/c"` },
  template: { is: "`/$/${on ? 1 : 2}/a`" },
  query: { is: "`/$/a?x=${on}`" },
  constant: { top: `const base = "/$/v1";`, is: `base + "/users"` },
  table: { top: `const paths = { a: "/$/a", b: "/$/b" } as const;`, is: `paths.a` },
  tableByKey: { top: `const paths = { a: "/$/a", b: "/$/b" };`, before: `const key = on ? "a" as const : "b" as const;`, is: `paths[key]` },
  either: { is: `on ? "/$/a" : "/$/b"` },
  or: { before: `const given = on ? "" : "/$/given";`, is: `given || "/$/other"` },
  nullish: { before: `const given = on ? null : "/$/given";`, is: `given ?? "/$/other"` },
  nullishEmpty: { before: `const given = on ? "" : "/$/given";`, is: `"/$/x" + (given ?? "/$/other")` },
  zero: { before: `const id = on ? 0 : 7;`, is: `id ? "/$/users/" + id : "/$/users"` },
  zeroConst: { before: `const id = 0;`, is: `id ? "/$/users/" + id : "/$/users"` },
  emptyConst: { before: `const q = "";`, is: `q ? "/$/search" : "/$/all"` },
  nullConst: { before: `const q = null as string | null;`, is: `q ? "/$/search" : "/$/all"` },
  textZero: { before: `const id = "0";`, is: `id ? "/$/users" : "/$/none"` },
  setLater: { before: `let u = "/$/a"; u = "/$/b";`, is: `u` },
  setIf: { before: `let u = "/$/a"; if (on) u = "/$/b";`, is: `u` },
  added: { before: `let u = "/$/a"; u += "/b";`, is: `u` },
  addedIf: { before: `let u = "/$/a"; if (on) { u += "/b" }`, is: `u` },
  loop: { before: `let u = "/$"; for (const x of ["a", "b"]) u += "/" + x;`, is: `u` },
  closure: { before: `let u = "/$/a"; const set = () => { u = "/$/b" }; set();`, is: `u` },
  switched: { before: `let u = "/$/z"; switch (on ? 1 : 2) { case 1: u = "/$/one"; case 2: u = "/$/two" }`, is: `u` },
  switchReturn: { top: `function where(n: number) { switch (n) { case 1: case 2: return "/$/few"; default: return "/$/many" } }`, is: `where(on ? 1 : 3)` },
  ifReturn: { top: `function where(k: string) { if (k === "a") return "/$/a"; return "/$/b" }`, is: `where(on ? "a" : "b")` },
  ifReturnConst: { top: `function where(k: string) { if (k === "a") { return "/$/a" } return "/$/b" }`, is: `where("b")` },
  tried: { top: `function where() { try { throw 1 } catch { return "/$/caught" } }`, is: `where()` },
  arrow: { top: `const where = (id: number) => "/$/users/" + id;`, is: `where(7)` },
  defaulted: { top: `function where(p = "/a", q?: string) { return "/$" + p + (q ?? "/q") }`, is: `where(undefined, on ? undefined : "/given")` },
  nullToDefault: { top: `function where(p: string | null = "/a") { return "/$" + (p ?? "/none") }`, is: `where(null)` },
  tableOfFunctions: { top: `const make = { a: () => "/$/a", b: () => "/$/b" };`, before: `const key = on ? "a" as const : "b" as const;`, is: `make[key]()` },
  eitherFunction: { before: `const make = on ? () => "/$/a" : () => "/$/b";`, is: `make()` },
  functionSet: { before: `let make = () => "/$/a"; if (on) make = () => "/$/b";`, is: `make()` },
  memberSet: { before: `const o = { u: "/$/a" }; o.u = "/$/b";`, is: `o.u` },
  memberSetIf: { before: `const o = { u: "/$/a" }; if (on) o.u = "/$/b";`, is: `o.u` },
  memberByKey: { before: `const o: Record<string, string> = { u: "/$/a" }; o["u"] = "/$/b";`, is: `o.u` },
  filled: { top: `function fill(o: { u: string }) { o.u = "/$/b" }`, before: `const o = { u: "/$/a" }; fill(o);`, is: `o.u` },
  assigned: { before: `const o = { u: "/$/a" }; Object.assign(o, { u: "/$/b" });`, is: `o.u` },
  alias: { before: `const o = { u: "/$/a" }; const p = o; p.u = "/$/b";`, is: `o.u` },
  kept: { before: `const o = { u: "/$/a" }; const all = [o]; all[0]!.u = "/$/b";`, is: `o.u` },
  ownMethod: { before: `const o = { u: "/$/a", go() { this.u = "/$/b" } }; o.go();`, is: `o.u` },
  spread: { before: `const given: { u?: string } = on ? {} : { u: "/$/b" }; const o = { u: "/$/a", ...given };`, is: `o.u` },
  spreadUndefined: { before: `const given: { u?: string } = { u: undefined }; const o = { u: "/$/a", ...given };`, is: `"/$/" + (o.u ? "x" : "y")` },
  pattern: { before: `const { u = "/$/d" } = (on ? {} : { u: "/$/b" }) as { u?: string };`, is: `u` },
  patternNull: { before: `const { u = "/$/d" } = { u: null } as { u?: string | null };`, is: `u ?? "/$/none"` },
  rest: { before: `const { gone, ...more } = { gone: 1, u: "/$/a" }; void gone;`, is: `more.u` },
  list: { before: `const [, u] = ["/$/a", "/$/b"];`, is: `u!` },
  listPushed: { before: `const all = ["/$/a"]; all.reverse(); all.unshift("/$/b");`, is: `all[0]!` },
  field: { top: `class Api { base = "/$/a"; at(p: string) { return this.base + p } }`, is: `new Api().at("/x")` },
  fieldSet: { top: `class Api { base = "/$/a"; constructor(b?: string) { if (b) this.base = b } at(p: string) { return this.base + p } }`, is: `new Api(on ? "/$/b" : undefined).at("/x")` },
  fieldByPattern: { top: `class Api { base = "/$/a"; constructor(x: { u: string }) { ({ u: this.base } = x) } at(p: string) { return this.base + p } }`, is: `new Api({ u: "/$/b" }).at("/x")` },
  fieldOnce: { top: `class Api { readonly base: string; constructor() { this.base = "/$/a" } at() { return this.base } }`, is: `new Api().at()` },
  replacedMethod: { top: `class Base { path() { return "/$/a" } at() { return this.path() } } class Below extends Base { path() { return "/$/b" } }`, is: `new Below().at()` },
  getter: { top: `const o = { get u() { return "/$/a" } };`, is: `o.u` },
  replace: { is: `"/$/users/{id}".replace("{id}", "7")` },
  replaceAll: { is: `"/$/:id/:id".replace(/:id/g, "7")` },
  replaceAcross: { before: `const base = "/$/api"; const p = on ? "/v1" : "/v2";`, is: `(base + p + "/users").replace("/api/v1", "/api/v3")` },
  replaceMark: { is: `"/$/{id}/a".replace("{id}", "x$&y".replace("$&", "-"))` },
  urlQuery: { is: `new URL("?q=1", "http://h/$/users")` },
  urlFolder: { is: `new URL("a", "http://h/$/x/y")` },
  urlRoot: { is: `new URL("/$/a", "http://h/x/y").pathname` },
  urlSet: { before: `const u = new URL("http://h/$/a"); u.pathname = "/$/b";`, is: `u` },
  urlSearch: { before: `const u = new URL("http://h/$/a"); u.searchParams.set("q", "1");`, is: `u` },
  dots: { is: `"/$/a/../b/./c"` },
  joinedList: { is: `["", "$", "a"].join("/")` },
  other: { is: `atob("${Buffer.from("/x/y").toString("base64")}").replace("/x", "/$")` },
  foreign: { is: `"http://h.example/$/a"` },
  late: { before: `const u = "/$/late"; const run = () => u;`, is: `run()` },
  later: { before: `let u = "/$/a"; const run = () => u; u = "/$/b";`, is: `run()` },
};

/** Ways for an address to go through other code before it is sent. */
const ways: Record<string, Form> = {
  none: { is: "@" },
  function: { top: `const same = (x: string) => x;`, is: `same(String(@))` },
  options: { top: `const urlOf = (o: { url: string; more?: string }) => o.url + (o.more ?? "");`, is: `urlOf({ url: String(@) })` },
  pattern: { top: `function urlOf({ url, end = "/end" }: { url: string; end?: string }) { return url + end }`, is: `urlOf({ url: String(@) })` },
  constant: { is: "String(@)", before: "" },
  text: { is: "`${@}`" },
  early: { top: `function checked(u: string | undefined, on: boolean) { if (!u) throw new Error("none"); if (on) return u; return u + "/off" }`, is: `checked(String(@), on)` },
};

const api = `const send = (m: string, u: string) => fetch(u, { method: m });\nconst api = { get: (u: string) => send("GET", u), del: (u: string) => send("DELETE", u) };`;
const senders: Record<string, Sender> = {
  fetch: { send: `await fetch(@)` },
  method: { send: `await fetch(@, { method: "PUT" })` },
  lower: { send: `await fetch(@, { method: "delete" })` },
  methodIf: { send: `await fetch(@, { method: on ? "POST" : "PUT" })` },
  methodType: { top: `async function go(u: string | URL, method: "PUT" | "POST") { await fetch(u, { method }) }`, send: `await go(@, on ? "PUT" : "POST")` },
  methodUnknown: { top: `const verbs: ("PUT" | "POST")[] = ["PUT", "POST"];`, send: `const m = verbs[on ? 0 : 1]; await fetch(@, { method: m })` },
  options: { before: `const options: RequestInit = { cache: "no-store" }; options.method = "PATCH";`, send: `await fetch(@, options)` },
  optionsIf: { before: `const options: RequestInit = {}; if (on) options.method = "PATCH";`, send: `await fetch(@, options)` },
  rest: { top: `async function go(u: string | URL, o?: RequestInit) { o = o || {}; o.headers = o.headers || {}; const { headers, ...rest } = o; await fetch(u, { headers: { ...headers }, ...rest }) }`, send: `await go(@, { method: "PUT" }); await go(@)` },
  spreadBefore: { top: `async function go(u: string | URL, o?: RequestInit) { await fetch(u, { method: "POST", ...o }) }`, send: `await go(@, on ? {} : { method: "PUT" }); await go(@)` },
  spreadUndefined: { send: `await fetch(@, { method: "POST", ...{ method: undefined } })` },
  helper: { top: `async function go(u: string | URL) { await fetch(u) }`, send: `await go(@)` },
  helperTwice: { top: `async function go(u: string | URL) { await fetch(u) } const twice = async (u: string | URL) => { await go(u) }`, send: `await twice(@)` },
  helperKind: { top: `async function go(k: string, u: string | URL) { if (k === "read") return fetch(u); return fetch(u, { method: "POST" }) }`, send: `await go("read", @); await go("write", @)` },
  returnsSender: { top: `const make = () => (u: string | URL) => fetch(u);`, send: `await make()(@)` },
  recursive: { top: `async function go(n: number, u: string): Promise<void> { if (n === 0) { await fetch(u); return } await go(n - 1, u + "/r") }`, send: `await go(2, String(@))` },
  request: { send: `await fetch(new Request(@, { method: "PUT" }))` },
  requestChanged: { send: `await fetch(new Request(@), { method: "DELETE" })` },
  requestTwice: { send: `const r = new Request(@, { method: "PUT" }); await fetch(new Request(r, { method: "PATCH" }))` },
  requestKept: { send: `const r = new Request(@, { method: "PUT" }); await fetch(r)` },
  renamed: { before: `const f = fetch;`, send: `await f(@)` },
  called: { send: `await fetch.call(globalThis, @)` },
  applied: { send: `await fetch.apply(globalThis, [@])` },
  boundTo: { send: `const f = fetch.bind(globalThis); await f(@)` },
  handed: { top: `const run = (f: any, u: any) => f(u);`, send: `await run(fetch, @)` },
  typed: { top: `const run = (f: typeof fetch, u: string | URL) => f(u);`, send: `await run(fetch, @)` },
  mapped: { send: `await Promise.all([@].map((u) => fetch(u)))` },
  mappedPlain: { send: `const calls = [String(@)]; calls.push("/$/pushed"); await Promise.all(calls.map((u) => fetch(u)))` },
  forOf: { send: `for (const each of [@, "/$/second"]) await fetch(each)` },
  takenApart: { top: api, send: `const { get } = api; await get(String(@))` },
  takenApartRenamed: { top: api, send: `const { get: g, del } = api; await g(String(@)); await del(String(@))` },
  hook: { top: `function useApi() { const get = (u: string) => fetch(u); const del = (u: string) => fetch(u, { method: "DELETE" }); return { get, del } }`, send: `const { get, del } = useApi(); await get(String(@)); await del(String(@))` },
  byText: { top: api, send: `await api["get"](String(@))` },
  byKey: { top: api, send: `await api[on ? "get" : "del"](String(@))` },
  anyObject: { top: api, send: `const x: any = api; await x.get(String(@))` },
  anyApart: { top: api, send: `const x: any = api; const { get } = x; await get(String(@))` },
  values: { top: api, send: `for (const f of Object.values(api)) await f(String(@))` },
  memberCall: { top: api, send: `await api.get.call(null, String(@))` },
  behindInterface: { top: `interface Api { get(u: string): Promise<unknown> } class One implements Api { get(u: string) { return fetch(u) } } class Two implements Api { get(u: string) { return fetch(u, { method: "POST" }) } }`, send: `const a: Api = on ? new One() : new Two(); await a.get(String(@))` },
  overridden: { top: `class One { get(u: string) { return fetch(u) } } class Two extends One { override get(u: string) { return fetch(u, { method: "POST" }) } }`, send: `const a: One = on ? new One() : new Two(); await a.get(String(@))` },
  setAgain: { top: `const sender = { get: (u: string) => fetch(u) };`, send: `sender.get = (u) => fetch(u, { method: "POST" }); await sender.get(String(@))` },
  thenGet: { top: `const get = (u: string) => fetch(u);`, send: `await Promise.resolve(String(@)).then(get)` },
  axios: { top: `import axios from "axios";`, send: `await axios.get(String(@)); await axios.delete(String(@))` },
  axiosOptions: { top: `import axios from "axios";`, send: `await axios({ url: String(@), method: "put" }); await axios.request({ url: String(@) })` },
  axiosBase: { top: `import axios from "axios"; const client = axios.create({ baseURL: "/v0/" });`, send: `await client.post(String(@), {})` },
  axiosBaseCall: { top: `import axios from "axios"; const client = axios.create({ baseURL: "/v0" });`, send: `await client.get(String(@), { baseURL: "/v9" })` },
  axiosMethod: { top: `import axios from "axios"; const client = axios.create({ method: "post" });`, send: `await client({ url: String(@) })` },
  axiosApart: { top: `import axios from "axios"; const { get } = axios; const { put: send } = axios;`, send: `await get(String(@)); await send(String(@))` },
  axiosKept: { top: `import axios from "axios"; const get = axios.get;`, send: `await get(String(@))` },
  axiosKey: { top: `import axios from "axios";`, send: `await axios[on ? "get" : "delete"](String(@))` },
  axiosHanded: { top: `import axios from "axios"; const run = (f: (u: string) => Promise<unknown>, u: string) => f(u);`, send: `await run(axios.get, String(@))` },
  superagent: { top: `import agent from "superagent";`, send: `await agent.del(String(@))` },
  superagentCall: { top: `import agent from "superagent";`, send: `await agent("PUT", String(@)); await agent(String(@))` },
  superagentApart: { top: `import agent from "superagent"; const { get } = agent;`, send: `await get(String(@))` },
};

/** Code that changes a client for each of its calls, so each has a folder of its own. */
export const changed: Record<string, string> = {
  interceptorUrl: `import axios from "axios"; axios.interceptors.request.use((c) => { c.url = "/other" + c.url; return c });`,
  interceptorOther: `import axios from "axios"; axios.interceptors.request.use((c) => ({ ...c, method: "put" }));`,
  interceptorKeeps: `import axios from "axios"; axios.interceptors.request.use((c) => { c.headers.set("a", "b"); return c });`,
  defaultsBase: `import axios from "axios"; axios.defaults.baseURL = "/base";`,
  defaultsAssigned: `import axios from "axios"; Object.assign(axios.defaults, { baseURL: "/base" });`,
  fetchReplaced: `const real = globalThis.fetch; globalThis.fetch = (u, o) => real("/other" + u, o);`,
};

const [folder = "pages", seed = "0", count = "0"] = process.argv.slice(2);
let state = Number(seed) * 7919 + 1;
const next = (n: number): number => { state = (Math.imul(state, 1103515245) + 12345) & 0x7fffffff; return (state >> 8) % n; };
const pick = <T>(xs: readonly T[]): T => xs[next(xs.length)]!;

/** The imports first, since they have to be there. */
function page(id: string, a: Form, s: Sender): string {
  const imports = /^import .*?;/.exec(s.top ?? "")?.[0] ?? "";
  const lines = [imports, a.top, (s.top ?? "").slice(imports.length), "export async function page(on: boolean): Promise<void> {", "  void on;", a.before, s.before, `  ${s.send.replaceAll("@", a.is)}`, "}"];
  return lines.filter(Boolean).join("\n").replaceAll("/$", "/" + id).replaceAll('"$"', `"${id}"`) + "\n";
}

const pages: [string, Form, Sender][] = seed === "0"
  ? [...Object.entries(addresses).map(([n, a]): [string, Form, Sender] => ["address " + n, a, senders["fetch"]!]), ...Object.entries(senders).map(([n, s]): [string, Form, Sender] => ["sender " + n, addresses["text"]!, s])]
  : Array.from({ length: Number(count) }, () => { 
    const [a, w, s] = [pick(Object.keys(addresses)), pick(Object.keys(ways)), pick(Object.keys(senders))];
    const [f, way] = [addresses[a]!, ways[w]!];
    return [`${a} ${w} ${s}`, { ...f, is: way.is.replace("@", () => f.is), top: [f.top, way.top].filter(Boolean).join("\n") }, senders[s]!];
  });
fs.mkdirSync(folder + "/src", { recursive: true });
const names: Record<string, string> = {};
pages.forEach(([name, a, s], i) => { names["k" + i] = name; fs.writeFileSync(`${folder}/src/k${i}.ts`, page("k" + i, a, s)); });
if (seed === "0" && count in changed) {
  fs.rmSync(folder + "/src", { recursive: true });
  fs.mkdirSync(folder + "/src", { recursive: true });
  fs.writeFileSync(`${folder}/src/k0.ts`, changed[count] + `\nexport async function page(): Promise<void> { ${changed[count]!.includes("axios") ? `await axios.get("/k0/a")` : `await fetch("/k0/a")`} }\n`);
  fs.writeFileSync(folder + "/names.json", JSON.stringify({ k0: count }));
} else fs.writeFileSync(folder + "/names.json", JSON.stringify(names));
