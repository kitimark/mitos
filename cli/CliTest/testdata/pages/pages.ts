// Makes small pages that send one request each, or a few, out of forms that real code has: `node pages.ts <folder> <seed> <how many>`. With the seed 0 there is one page for each
// form. Each page is a file `src/k<n>.ts` with a function `page(on)`, which `run.ts` calls with `true` and with `false`. `Suite/Pages.lean` compares what the server saw with
// what `mitos` says: an operation that it calls known has to be among them, and a request that it does not know has to be at a hole.
import fs from "node:fs";

/** An address: the code before it and the expression. `isAlone` is for one that has a page of its own only: it has a `/` where `{}` is said to have none, so more text behind it is no test. `isHidden` is for one that asks something else that
 * depends on `on`, such as `this.first`. Nobody can see that in the code, so it only goes with code that does not ask `on` too. `$` is a number that no other page has. */
interface Form { before?: string; is: string; top?: string; isAlone?: true; isHidden?: true }
/** Code that sends. `@` is the address. */
interface Sender { before?: string; top?: string; send: string }

/** Its loop is not followed, so only its type is known. */
const word = `function word(on: boolean): string { for (;;) return on ? "w" : "" }`;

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
  // An object with a second name. Who has that name can change it.
  aliasRead: { before: `const o = { u: "/$/a" }; const p = o; o.u = "/$/b";`, is: `p.u` },
  aliasBoth: { before: `const o = { u: "/$/a" }; const p = o; p.u = "/$/b"; o.u = "/$/c";`, is: `p.u` },
  aliasFine: { before: `const o = { u: "/$/a" }; const p = o;`, is: `p.u + (o.u ? "/x" : "")` },
  aliasNested: { before: `const at = { u: "/$/a" }; const o = { at }; at.u = "/$/b";`, is: `o.at.u` },
  aliasNestedSet: { before: `const at = { u: "/$/a" }; const o = { at }; o.at.u = "/$/b";`, is: `at.u` },
  aliasPattern: { before: `const o = { at: { u: "/$/a" } }; const { at } = o; at.u = "/$/b";`, is: `o.at.u` },
  aliasPatternRead: { before: `const o = { at: { u: "/$/a" } }; const { at } = o; o.at.u = "/$/b";`, is: `at.u` },
  aliasPatternFine: { before: `const o = { at: { u: "/$/a" } }; const { at } = o;`, is: `at.u` },
  aliasSpread: { before: `const o = { at: { u: "/$/a" } }; const c = { ...o }; c.at.u = "/$/b";`, is: `o.at.u` },
  aliasSpreadRead: { before: `const o = { at: { u: "/$/a" } }; const c = { ...o }; o.at.u = "/$/b";`, is: `c.at.u` },
  aliasSpreadTop: { before: `const o = { u: "/$/a" }; const c = { ...o }; o.u = "/$/b";`, is: `c.u` },
  aliasLoop: { before: `const all = [{ u: "/$/a" }]; for (const x of all) x.u = "/$/b";`, is: `all[0]!.u` },
  aliasLoopPattern: { before: `const all = [{ at: { u: "/$/a" } }]; for (const { at } of all) at.u = "/$/b";`, is: `all[0]!.at.u` },
  aliasEach: { before: `const all = [{ u: "/$/a" }]; all.forEach((x) => { x.u = "/$/b" });`, is: `all[0]!.u` },
  aliasEachList: { before: `const all = [{ u: "/$/a" }]; all.forEach((_, i, list) => { list[i]!.u = "/$/b" });`, is: `all[0]!.u` },
  aliasEachFine: { before: `const all = [{ u: "/$/a" }]; all.forEach((x) => { void x.u });`, is: `all[0]!.u` },
  aliasEachNamed: { top: `const move = (x: { u: string }) => { x.u = "/$/b" };`, before: `const all = [{ u: "/$/a" }]; all.forEach(move);`, is: `all[0]!.u` },
  aliasValues: { before: `const o = { at: { u: "/$/a" } }; Object.values(o).forEach((x) => { x.u = "/$/b" });`, is: `o.at.u` },
  aliasEntries: { before: `const o = { at: { u: "/$/a" } }; for (const [, x] of Object.entries(o)) x.u = "/$/b";`, is: `o.at.u` },
  aliasFind: { before: `const all = [{ u: "/$/a" }]; all.find((x) => x.u)!.u = "/$/b";`, is: `all[0]!.u` },
  aliasFindKept: { before: `const all = [{ u: "/$/a" }]; const x = all.find((y) => y.u)!; x.u = "/$/b";`, is: `all[0]!.u` },
  aliasAt: { before: `const all = [{ u: "/$/a" }]; all.at(0)!.u = "/$/b";`, is: `all[0]!.u` },
  aliasCopy: { before: `const all = [{ u: "/$/a" }]; [...all][0]!.u = "/$/b";`, is: `all[0]!.u` },
  aliasFilter: { before: `const all = [{ u: "/$/a" }]; for (const x of all.filter(Boolean)) x.u = "/$/b";`, is: `all[0]!.u` },
  aliasMapped: { before: `const all = [{ u: "/$/a" }]; all.map((x) => x)[0]!.u = "/$/b";`, is: `all[0]!.u` },
  aliasReturned: { top: `const kept = { u: "/$/a" }; const give = () => kept;`, before: `kept.u = "/$/a"; give().u = "/$/b";`, is: `kept.u` },
  aliasArgument: { top: `const move = (x: { at: { u: string } }) => { const { at } = x; at.u = "/$/b" };`, before: `const o = { at: { u: "/$/a" } }; move(o);`, is: `o.at.u` },
  aliasArgumentFine: { top: `const look = (x: { u: string }) => x.u.length;`, before: `const o = { u: "/$/a" }; look(o);`, is: `o.u` },
  aliasArgumentTwice: { top: `const one = (n: number, x: { u: string }) => { if (n) two(n - 1, x); x.u = "/$/b" }; const two = (n: number, x: { u: string }) => { if (n) one(n - 1, x) };`, before: `const o = { u: "/$/a" }; two(1, o);`, is: `o.u` },
  aliasFrozen: { before: `const o = Object.freeze({ at: { u: "/$/a" } }); o.at.u = "/$/b";`, is: `o.at.u` },
  aliasFunction: { before: `const o = { path: () => "/$/a" }; Object.assign(o, { path: () => "/$/b" });`, is: `o.path()` },
  aliasFunctionByKey: { before: `const o: Record<string, () => string> = { path: () => "/$/a" }; for (const k of ["path"]) o[k] = () => "/$/b";`, is: `o.path!()` },
  aliasLength: { before: `const all = ["/$/a"]; all.length = 0;`, is: `all[0] ?? "/$/none"` },
  aliasList: { before: `const all = [{ u: "/$/a" }]; const [x] = all; x!.u = "/$/b";`, is: `all[0]!.u` },
  aliasEither: { before: `const o = { u: "/$/a" }; const p = { u: "/$/c" }; (on ? o : p).u = "/$/b";`, is: `o.u` },
  aliasIn: { before: `const o = { u: "/$/a" }; for (const x of [o]) x.u = "/$/b";`, is: `o.u` },
  aliasMade: { top: `const make = () => ({ u: "/$/a" });`, before: `const o = make(); const p = o; p.u = "/$/b";`, is: `o.u` },
  aliasMadeFine: { top: `const make = () => ({ u: "/$/a" });`, before: `const o = make();`, is: `o.u` },
  aliasClosure: { top: `const keep = (x: { u: string }) => () => { x.u = "/$/b" };`, before: `const o = { u: "/$/a" }; const later = keep(o); later();`, is: `o.u` },
  aliasMap: { before: `const o = { u: "/$/a" }; const kept = new Map([["a", o]]); kept.get("a")!.u = "/$/b";`, is: `o.u` },
  aliasReduced: { before: `const all = [{ u: "/$/a" }]; all.reduce((_, x) => x).u = "/$/c"; all.reduce((n, x) => { x.u = "/$/b"; return n }, 0);`, is: `all[0]!.u` },
  aliasSwapped: { before: `let o = { u: "/$/a" }; let p = { u: "/$/b" }; [o, p] = [p, o];`, is: `o.u` },
  variableTwice: { before: `let first = on; const u = first ? "/$/a" : "/$/b"; first = !first;`, is: `u + (first ? "/c" : "/d")` },
  fieldStatic: { top: `class Api { static base = "/$/a" } const move = () => { Api.base = "/$/b" };`, before: `move();`, is: `Api.base` },
  fieldOther: { top: `class Api { base = "/$/a"; at() { return this.base } }`, before: `const api = new Api(); const c = api; c.base = "/$/b";`, is: `api.at()` },
  // Other orders of things.
  setEither: { before: `let u: string; if (on) u = "/$/a"; else u = "/$/b";`, is: `u` },
  setNested: { before: `let u = "/$/a"; if (on) { if (u) { u += "/b" } else { u = "/$/c" } }`, is: `u` },
  setOwn: { top: `function make(u: string, on?: boolean) { if (!u) u = "/$/none"; if (on) { u = u + "/on" } return u }`, is: `make("", on) + make("/$/a").length` },
  setLeaves: { top: `function make(on: boolean) { let u = "/$/a"; if (on) { u = "/$/b"; return u + "/early" } return u }`, is: `make(on)` },
  setAfterLeave: { top: `function make(on: boolean) { let u = "/$/a"; try { if (u) { if (on) throw 1; u = "/$/b" } } catch { void 0 } return u }`, is: `make(on)` },
  setTwice: { before: `let u = "/$/a"; if (on) u = "/$/b"; if (on) u += "/c"; else u += "/d";`, is: `u` },
  setCaseChanged: { before: `let n = on; let u = "/$/a"; if (n) u = "/$/b"; n = !n; if (n) u += "/c";`, is: `u` },
  setMemberIf: { before: `const o = { u: "/$/a", v: 1 }; if (on) { o.u = "/$/b" }`, is: `o.u` },
  setInTry: { before: `let u = "/$/a"; try { u = "/$/b"; throw 1 } catch { u = "/$/c" }`, is: `u` },
  setInFinally: { before: `let u = "/$/a"; try { void 0 } finally { u = "/$/b" }`, is: `u` },
  setInDo: { before: `let u = "/$/a"; do { u = "/$/b" } while (!u);`, is: `u` },
  setNullish: { before: `let u: string | undefined; u ??= "/$/a"; u ??= "/$/b";`, is: `u` },
  setAnd: { before: `let u = "/$/a"; u &&= "/$/b";`, is: `u` },
  setByThen: { before: `let u = "/$/a"; await Promise.resolve().then(() => { u = "/$/b" });`, is: `u` },
  setInBlock: { before: `let u = "/$/a"; { u = "/$/b" }`, is: `u` },
  setInCondition: { before: `let u = "/$/a"; if ((u = "/$/b") && on) void 0;`, is: `u` },
  hidden: { before: `const u = "/$/a"; { const u = "/$/b"; void u }`, is: `u` },
  hiddenInside: { before: `const u = "/$/a"; const make = (u: string) => u + "/x";`, is: `make("/$/b") + (u ? "" : "/y")` },
  givenLater: { top: `class Api { o: { u: string }; constructor(o: { u: string }) { this.o = o } at() { return this.o.u } }`, before: `const o = { u: "/$/a" }; const api = new Api(o); o.u = "/$/b";`, is: `api.at()` },
  returnedSet: { top: `const make = () => { const o = { u: "/$/a" }; o.u = "/$/b"; return o };`, is: `make().u` },
  returnedSetIf: { top: `const make = (on: boolean) => { const o = { u: "/$/a" }; if (on) o.u = "/$/b"; return o };`, is: `make(on).u` },
  nestedReplaced: { before: `const o = { at: { u: "/$/a" } }; o.at = { u: "/$/b" };`, is: `o.at.u` },
  spreadTwo: { before: `const o = { ...{ u: "/$/a" }, ...{ u: "/$/b" } };`, is: `o.u` },
  keyComputed: { before: `const k = "u"; const o = { u: "/$/a", [k]: "/$/b" };`, is: `o.u` },
  keyText: { before: `const o = { "u": "/$/a", ["u"]: "/$/b" };`, is: `o.u` },
  optional: { before: `const o = (on ? { u: "/$/a" } : undefined) as { u: string } | undefined;`, is: `o?.u ?? "/$/none"` },
  parameterOther: { top: `const make = (a: string, b = a + "/x") => b;`, is: `make("/$/a")` },
  parameterSet: { top: `function make(a: string, on: boolean) { if (on) a = "/$/b"; return a }`, is: `make("/$/a", on)` },
  parameterMember: { top: `function make(o: { u: string }) { o.u = o.u + "/x"; return o.u }`, is: `make({ u: "/$/a" })` },
  cased: { is: `"/$/" + "ABC".toLowerCase()` },
  number: { is: "`/$/${0}/${1.50}/${1e3}`" },
  truth: { is: "`/$/${on && true}/${!on}`" },
  none: { before: `const o: { u?: string } = {};`, is: "`/$/${o.u}`" },
  equal: { before: `const k: number = on ? 1 : 2;`, is: `k === 1 ? "/$/one" : k === 2 ? "/$/two" : "/$/none"` },
  notEqual: { before: `const k = on ? null : "x";`, is: `k != null ? "/$/" + k : "/$/none"` },
  either3: { before: `const yes = on; const no = !on;`, is: `yes && no ? "/$/both" : yes || no ? "/$/one" : "/$/none"` },
  early: { top: `function make(on: boolean) { if (on) { if (!on) return "/$/never"; return "/$/a" } else { return "/$/b" } }`, is: `make(on)` },
  // What own clients of real projects have.
  baseOrRoot: { top: `const settings: { base?: string } = {}; function root() { let base = "/"; if (settings.base) { if (settings.base === "{{.Base}}") { base = "/" } else { base = settings.base } } return base }`, before: `settings.base = on ? atob("L3AvcS8=") : "";`, is: "`${root()}§/a/b`", isHidden: true },
  baseOrRootSlash: { top: `const settings: { base?: string } = {}; const root = () => settings.base || "";`, before: `settings.base = on ? atob("L3AvcQ==") : "";`, is: "`${root()}/$/a`", isHidden: true },
  baseTrimmed: { top: `const trim = (x: string) => x.endsWith("/") ? x.slice(0, -1) : x; const root = trim(atob("L3AvcS8=") || "");`, is: "`${root}/$/a`" },
  rootOnly: { top: `const whole = (x: string) => "/" + x;`, is: `whole(["$", "a", "b"].reduce((a, x) => a + "/" + x))`, isAlone: true },
  built: { top: `function build(o: { kind: string; name?: string; under?: string; query?: URLSearchParams; root?: string }) { let u = o.root === undefined ? "/v1" : o.root; if (o.under !== undefined && o.under.length > 0) { u = u + "/in/" + encodeURIComponent(o.under) } u = u + "/$/" + o.kind; if (o.name !== undefined && o.name.length > 0) u = u + "/" + encodeURIComponent(o.name); if (o.query !== undefined) u = u + "?" + o.query.toString(); return u }`, is: `build({ kind: on ? "one" : "two", name: String(on), query: new URLSearchParams() })` },
  builtShort: { top: `function build(o: { kind: string; name?: string; under?: string }) { let u = ""; if (o.under && o.under.length > 0) u = u + "/in/" + o.under; u = u + "/$/" + o.kind; if (o.name?.length) u += "/" + o.name; return u }`, is: `build({ kind: "one", under: on ? "x" : "" })` },
  builtSuffix: { top: `function build(o: { kind: string; more?: string[] }) { let u = "/$/" + o.kind; if (o.more && o.more.length > 0) u = u + "/" + o.more.join("/"); return u }`, is: `build({ kind: "one", more: on ? ["a", "b"] : [] })`, isHidden: true },
  addedAfterLoop: { top: `function add(u: string, q?: Record<string, string | undefined>) { if (q) { const all: string[] = []; for (const [k, v] of Object.entries(q)) { if (v === undefined) continue; all.push(k + "=" + v) } if (all.length) { u += "?" + all.join("&") } } return u }`, is: `add("/$/a", on ? { x: "1", y: undefined } : undefined)`, isHidden: true },
  askedNearTwice: { top: `const settings: { kind?: string } = {};`, before: `settings.kind = on ? "x" : ""; let u = "/$/none"; if (settings.kind) { u = "/$/some"; if (settings.kind) u += "/b"; else u += "/c" }`, is: `u`, isHidden: true },
  // A text whose type says that it is there, and that is empty.
  emptyOwn: { top: word, before: `const w = word(on);`, is: `w ? "/$/p/" + encodeURIComponent(w) + "/x" : "/$/x"`, isHidden: true },
  emptyParameter: { top: word + ` function where(name: string) { if (name) return "/$/p/" + name + "/x"; return "/$/x" }`, is: `where(word(on))`, isHidden: true },
  emptyMember: { top: word + ` const where = (o: { name: string }) => { if (!o.name) { return "/$/none" } return "/$/p/" + o.name };`, is: `where({ name: word(on) })`, isHidden: true },
  emptyLength: { top: word + ` function where(name: string) { let u = "/$/b"; if (name.length > 0) u += "/n/" + name; return u }`, is: `where(word(on))`, isHidden: true },
  emptyOr: { top: word + ` const where = (name: string) => "/$/o/" + (name || "none/at/all");`, is: `where(word(on))`, isHidden: true },
  emptyQuery: { top: word + ` const where = (name: string) => "/$/q" + (name ? "?n=" + name : "");`, is: `where(word(on))`, isHidden: true },
  emptyNever: { top: `const where = (kind: "a" | "b") => (kind ? "/$/k/" + kind : "/$/none");`, is: `where(on ? "a" : "b")` },
  // A condition that is asked twice, and has another answer then.
  thisTwice: { top: `class Turn { first = true; at() { const u = this.first ? "/$/first" : "/$/next"; this.first = false; return u + (this.first ? "/again" : "/then") } }`, is: `new Turn().at()` },
  thisTwiceBehind: { top: `class Turn { first = true; bump() { this.first = false } at() { const u = this.first ? "/$/first" : "/$/next"; this.bump(); return u + (this.first ? "/again" : "/then") } }`, is: `new Turn().at()` },
  thisOnce: { top: `class Turn { readonly first: boolean; constructor(first: boolean) { this.first = first } at() { return (this.first ? "/$/first" : "/$/next") + (this.first ? "/again" : "/then") } }`, is: `new Turn(on).at()`, isHidden: true },
  callTwice: { before: `let n = 0; const flip = () => n++ === 0;`, is: `(flip() ? "/$/a" : "/$/b") + (flip() ? "/c" : "/d")` },
  memberTwice: { before: `const o = { first: on }; const turn = (x: { first: boolean }) => { x.first = !x.first }; const u = o.first ? "/$/a" : "/$/b"; turn(o);`, is: `u + (o.first ? "/c" : "/d")` },
  // A field that somebody writes without its name.
  fieldAssigned: { top: `class Api { base = "/$/a"; at() { return this.base } }`, is: `Object.assign(new Api(), { base: "/$/b" }).at()` },
  fieldAssignedBelow: { top: `class Api { base = "/$/a"; at() { return this.base } } class Below extends Api { constructor(o: { base: string }) { super(); Object.assign(this, o) } }`, is: `new Below({ base: "/$/b" }).at()` },
  fieldByKey: { top: `class Api { base = "/$/a"; at() { return this.base } }`, before: `const o: Partial<Api> = { base: "/$/b" }; const api = new Api(); for (const k of Object.keys(o) as "base"[]) api[k] = o[k]!;`, is: `api.at()` },
  fieldPattern: { top: `class Api { o = { u: "/$/a" }; at() { return this.o.u } }`, before: `const api = new Api(); const { o } = api; o.u = "/$/b";`, is: `api.at()` },
  fieldShared: { top: `const shared = { u: "/$/a" }; class Api { o = shared; at() { return this.o.u } } shared.u = "/$/b";`, is: `new Api().at()` },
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
  aliasMethod: { send: `const all = [{ url: String(@), method: "GET" }]; for (const r of all) r.method = "POST"; for (const r of all) await fetch(r.url, { method: r.method })` },
  aliasMethodFine: { send: `const all = [{ url: String(@), method: "PUT" }]; for (const r of all) await fetch(r.url, { method: r.method })` },
  aliasOptions: { send: `const o = { method: "PUT" }; const p = o; p.method = "POST"; await fetch(@, o)` },
  optionsTwice: { send: `const o = { method: "PUT" }; await fetch(@, o); o.method = "POST"; await fetch(@, o)` },
  optionsLater: { top: `async function go(u: string | URL, o: { method: string }) { await null; await fetch(u, { method: o.method }) }`, send: `const o = { method: "PUT" }; const p = go(@, o); o.method = "POST"; await p` },
  optionsUndefined: { top: `async function go(u: string | URL, { method = "POST" }: { method?: string | undefined } = {}) { await fetch(u, { method }) }`, send: `const m = on ? undefined : "PUT"; await go(@, { method: m }); await go(@)` },
  optionsUndefinedOver: { top: `const go = (u: string | URL, o: { method?: string | undefined }) => fetch(u, { method: "POST", ...o } as RequestInit); const out = (u: string | URL, m?: string) => go(u, { method: m });`, send: `await out(@); await out(@, "PUT")` },
  thisMethod: { top: `class Turn { first = true; async go(u: string | URL) { const v = this.first ? String(u) + "/first" : String(u) + "/next"; this.first = false; await fetch(v, { method: this.first ? "GET" : "POST" }) } }`, send: `await new Turn().go(@)` },
  otherObject: { top: api + `\nconst v2 = (x: typeof api): typeof api => ({ ...x, get: (u) => x.del(u) });`, send: `await v2(api).get(String(@))` },
  otherObjectKept: { top: api + `\nconst v2 = (x: typeof api): typeof api => ({ ...x, get: (u) => x.del(u) }); const newer = v2(api);`, send: `await newer.get(String(@))` },
  assignedSender: { top: api, send: `Object.assign(api, { get: (u: string) => send("PATCH", u) }); await api.get(String(@))` },
  axiosBelow: { top: `import axios from "axios"; const client = axios.create({ baseURL: "/v0" }); const below = (client as any).create({ timeout: 100000 });`, send: `await below.get(String(@))` },
  ownClient: { top: `interface Config { method?: string; body?: object; query?: Record<string, string> } async function own(u: string, c: Config = {}) { const init: RequestInit = { method: c.method!, headers: { a: "b" } }; if (c.body) { init.body = JSON.stringify(c.body); if (typeof c.body === "object") { init.headers = { ...init.headers, c: "d" } } } if (c.query) { u += "?" + new URLSearchParams(c.query).toString() } const back = await fetch(u, init); if (back.status !== 500) { await fetch("/$/health") } return back } const app = { Get: (u: string, c: Config = {}) => own(u, { ...c, method: "GET" }), Delete: (u: string, c: Config = {}) => own(u, { ...c, method: "DELETE" }), Put: (u: string, c: Config = {}) => own(u, { ...c, method: "PUT" }) }; const calls = { users: { list: (u: string) => app.Get(u), put: (u: string) => app.Put(u, { body: { a: 1 } }), drop: (u: string) => app.Delete(u, { query: { a: "b" } }) } };`, send: `await calls.users.list(String(@)); await calls.users.put(String(@)); await calls.users.drop(String(@))` },
  library: { top: `import { fetchJson, load } from "sends-for-you";`, send: `await fetchJson(@); await load(String(@), { method: "PUT" })` },
  libraryBehind: { top: `import { fetchJson } from "sends-for-you"; const get = (u: string) => fetchJson(u, { method: "GET" });`, send: `await get(String(@))` },
  libraryOther: { top: `import { alsoOther, withPrefix, byMethod } from "sends-for-you";`, send: `await alsoOther(String(@)); await withPrefix(String(@)); await byMethod(String(@))` },
  libraryGiven: { top: `import { fetchJson } from "sends-for-you"; const run = (f: (u: string) => Promise<unknown>, u: string) => f(u);`, send: `await run(fetchJson, String(@))` },
  fetchKeptGiven: { top: `const kept = fetch; const run = (f: any, u: any) => f(u);`, send: `await run(kept, @)` },
  fetchTypedGiven: { top: `const run = (f: any, u: any) => f(u); const through = (f: typeof fetch, u: any) => run(f, u);`, send: `await through(fetch, @)` },
  fetchBackGiven: { top: `const make = (): typeof fetch => fetch; const run = (f: any, u: any) => f(u);`, send: `await run(make(), @)` },
  fetchOr: { top: `const go = (u: any, f?: typeof fetch) => (f ?? fetch)(u);`, send: `await go(@)` },
  fetchOrOther: { top: `const other = async (u: any) => { await fetch("/$/other") };`, send: `const f = on ? fetch : other; await f(@)` },
  axiosKeptGiven: { top: `import axios from "axios"; const read = axios.get; const run = (f: any, u: string) => f(u);`, send: `await run(read, String(@))` },
  axiosOrOther: { top: `import axios from "axios"; const other = { get: (u: string) => fetch(u, { method: "PUT" }) };`, send: `await (on ? axios : other).get(String(@))` },
  axiosPicked: { top: `import axios from "axios"; const other = { get: (u: string) => fetch(u, { method: "PUT" }) }; const choose = (x: boolean) => { if (x) return axios; return other };`, send: `await choose(on).get(String(@))` },
  axiosByName: { top: `import axios from "axios"; const both = { axios, other: { get: (u: string) => fetch(u, { method: "PUT" }) } };`, send: `await both[on ? "axios" : "other"].get(String(@))` },
  axiosAwaited: { top: `import axios from "axios"; const later = async () => axios; const run = (x: any, u: string) => x.get(u);`, send: `await run(await later(), String(@))` },
  axiosInAny: { top: `import axios from "axios"; class Api { client = axios } const run = (x: any, u: string) => x.client.get(u);`, send: `await run(new Api(), String(@))` },
  // A package without types. It is a hole only if the start of the address is known, and that is not so for each address here.
  plain: { top: `import { send } from "sends-without-types";`, send: `await send("/v1" + String(@))` },
  plainBehind: { top: `import * as lib from "sends-without-types"; const client = lib.make("PUT"); const go = (u: string) => client.send(u);`, send: `await go("/v1" + String(@))` },
  libraryStar: { top: `import * as lib from "sends-for-you"; const run = (f: any, u: string) => f(u);`, send: `await lib.load(String(@), { method: "PUT" }); await run(lib.fetchJson, String(@))` },
  libraryWhole: { top: `import * as lib from "sends-for-you"; const run = (x: any, u: string) => x.fetchJson(u);`, send: `await run(lib, String(@))` },
  libraryOtherGiven: { top: `import { byMethod } from "sends-for-you"; const run = (f: any, u: string) => f(u);`, send: `await run(byMethod, String(@))` },
  libraryKey: { top: `import * as lib from "sends-for-you";`, send: `await lib[on ? "load" : "byMethod"](String(@))` },
  globalAny: { send: `await (globalThis as any).fetch(@, { method: "PUT" })` },
  globalAnyKept: { send: `const w: any = globalThis; await w.fetch(@); const f = (globalThis as any).fetch; await f(@)` },
  globalAnyApart: { send: `const { fetch: f } = globalThis as any; await f(@)` },
  globalAnyGiven: { top: `const run = (o: { f: any }, u: any) => o.f(u);`, send: `await run({ f: (globalThis as any).fetch }, @)` },
  globalKey: { top: `const called: string = "fet" + "ch";`, send: `await (globalThis as any)[called](@)` },
  swr: { top: `import useSWR from "swr"; const load = (u: string) => fetch(u);`, send: `await useSWR(String(@), load)` },
  swrFunction: { top: `import useSWR from "swr"; const load = (u: string) => fetch(u);`, send: `await useSWR(() => (on ? String(@) : null), load)` },
  swrList: { top: `import useSWR from "swr"; async function many(key: unknown) { const [base, all] = key as [string, string[]]; if (!all) return; return Promise.all(all.map((x) => { const u = base + "/" + x; return fetch(u) })) }`, send: `await useSWR(() => [String(@), ["one", "two"]], many)` },
  swrInfinite: { top: `import useSWRInfinite from "swr/infinite"; const load = (u: string) => fetch(u, { method: "PUT" });`, send: `const pageKey = (page: number, last: { data?: unknown[] } | null): string | null => { if (last && !last.data?.length) return null; return String(@) + "?page=" + page }; await useSWRInfinite(pageKey, load)` },
  axiosGiven: { top: `import axios from "axios"; const run = (c: { get(u: string): Promise<unknown> }, u: string) => c.get(u);`, send: `await run(axios, String(@))` },
  axiosGivenAny: { top: `import axios from "axios"; const run = (c: any, u: string) => c.get(u);`, send: `await run(axios, String(@))` },
  axiosTyped: { top: `import axios from "axios"; interface Http { get(u: string): Promise<unknown> } const http: Http = axios;`, send: `await http.get(String(@))` },
  axiosCast: { top: `import axios from "axios"; const http = axios.create({ baseURL: "/v0" }) as unknown as { get(u: string): Promise<unknown> };`, send: `await http.get(String(@))` },
  axiosMadeGiven: { top: `import axios from "axios"; const run = (c: any, u: string) => c.get(u);`, send: `await run(axios.create({ baseURL: "/v0" }), String(@))` },
  axiosReturned: { top: `import axios from "axios"; const make = (): { get(u: string): Promise<unknown> } => axios.create({ baseURL: "/v0" });`, send: `await make().get(String(@))` },
  axiosListed: { top: `import axios from "axios"; const kept: any[] = [axios];`, send: `await kept[0].get(String(@))` },
  axiosHeld: { top: `import axios from "axios"; const held = { http: axios.create({ baseURL: "/v0" }) };`, send: `await held.http.get(String(@)); await held.http({ url: String(@) })` },
  axiosField: { top: `import axios, { type AxiosInstance } from "axios"; class Http { inner: AxiosInstance; constructor(x: AxiosInstance) { this.inner = x } load(u: string) { return this.inner.get(u) } }`, send: `await new Http(axios).load(String(@))` },
  axiosClass: { top: `import axios, { type AxiosInstance } from "axios"; const client = axios.create({ baseURL: "/v0" });\nclass Http { inner: AxiosInstance; constructor(x: AxiosInstance) { this.inner = x } load(u: string) { return this.inner.get(u) } }\nconst http = new Http(client);`, send: `await http.load(String(@)); await new Http(client).load(String(@))` },
  axiosClassOptions: { top: `import axios, { type AxiosInstance } from "axios"; const client = axios.create({ baseURL: "/v0" });\nclass Http { inner: AxiosInstance; constructor(o: { client: AxiosInstance }) { this.inner = o.client } send(u: string) { return this.inner({ url: u, method: "put" }) } }\nconst http = new Http({ client });`, send: `await http.send(String(@))` },
  axiosClassAny: { top: `import axios from "axios"; const client = axios.create({ baseURL: "/v0" });\nclass Http { inner: any; constructor(x: any) { this.inner = x } load(u: string) { return this.inner.get(u) } }\nconst http = new Http(client);`, send: `await http.load(String(@))` },
  axiosClassMade: { top: `import axios from "axios";\nclass Http { inner = axios.create({ baseURL: "/v0" }); load(u: string) { return this.inner.get(u) } }\nconst http = new Http();`, send: `await http.load(String(@))` },
  fetchClass: { top: `const load = fetch;\nclass Http { inner: typeof fetch; constructor(x: typeof fetch) { this.inner = x } load(u: string) { const f = this.inner; return f(u) } }\nconst http = new Http(load);`, send: `await http.load(String(@))` },
  axiosDirect: { top: `import axios from "axios"; const client = axios.create({ baseURL: "/v0" });`, send: `await client(String(@)); await client({ url: String(@), method: "put" })` },
  fetchKept: { top: `const load = fetch;`, send: `await load(@)` },
  fetchHeld: { top: `const held = { load: fetch };`, send: `await held.load(@)` },
  fetchGiven: { top: `const make = () => fetch;`, send: `await make()(@)` },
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
  interceptorCopies: `import axios from "axios"; function mark(c: any) { if (!c.url) return c; const next = { ...c }; next.headers["x"] = "1"; return next } axios.interceptors.request.use(mark);`,
  interceptorReplaces: `import axios from "axios"; axios.interceptors.request.use(async (given) => { try { const c = given; if (c.url?.match(/k0/)) c.url = c.url?.replace(/k0/, "k0/v1"); return c } catch { return given } });`,
  interceptorReplacesBehind: `import axios from "axios"; const send = (u: string) => axios.get(u); axios.interceptors.request.use((c) => { c.url = c.url!.replace(/k0/, "k0/v1"); return c });`,
  interceptorReplacesOther: `import axios from "axios"; axios.interceptors.request.use((c) => { c.url = c.url!.replace(/docker/, "docker/v1"); return c });`,
  interceptorForgets: `import axios from "axios"; axios.interceptors.request.use((c) => { const next = { ...c, method: "put" }; return next });`,
  interceptorsApart: `import axios from "axios"; const { interceptors } = axios; interceptors.request.use((c) => { c.url = "/other" + c.url; return c });`,
  interceptorsKept: `import axios from "axios"; const own = axios.interceptors.request; own.use((c) => { c.url = "/other" + c.url; return c });`,
  defaultsApart: `import axios from "axios"; const { defaults } = axios; defaults.baseURL = "/base";`,
  defaultsReplaced: `import axios from "axios"; axios.defaults = { ...axios.defaults, baseURL: "/base", method: "put" };`,
  fetchAssigned: `const real = globalThis.fetch; Object.assign(globalThis, { fetch: (u: string, o?: RequestInit) => real("/other" + u, o) });`,
  fetchPassedOn: `const real = globalThis.fetch; globalThis.fetch = async (...args) => { const back = await real(...args); if (back.status === 401) return real(...args); return back };`,
  fetchPassedOnNamed: `const real = globalThis.fetch; globalThis.fetch = (u, o) => real(u, o);`,
  fetchPassedOnProxy: `globalThis.fetch = new Proxy(globalThis.fetch, { apply: async function (target, that, args: Parameters<typeof fetch>) { return target.apply(that, args).then((back) => (back.status === 401 ? target.apply(that, args) : back)) } });`,
  fetchPassedOnOther: `const real = globalThis.fetch; globalThis.fetch = (u, o) => { o = { ...o, method: "PUT" }; return real(u, o) };`,
  fetchPassedOnTurned: `globalThis.fetch = new Proxy(globalThis.fetch, { apply: (target, that, args: any) => { args[0] = "/other" + args[0]; return target.apply(that, args) } });`,
  swrGiven: `import useSWR, { SWRConfig } from "swr"; import { createElement } from "react"; const load = (u: string) => fetch("/v0" + u, { method: "PUT" }); createElement(SWRConfig, { value: { fetcher: load } }); const send = (u: string) => useSWR(u);`,
  swrGivenTwo: `import useSWR, { SWRConfig } from "swr"; import { createElement } from "react"; const load = (u: string) => fetch("/v0" + u); const other = (u: string) => fetch("/v1" + u); createElement(SWRConfig, { value: { fetcher: load } }); createElement(SWRConfig, { value: { fetcher: other } }); const send = (u: string) => useSWR(u);`,
  fetchReplaced: `const real = globalThis.fetch; globalThis.fetch = (u, o) => real("/other" + u, o);`,
};

const [folder = "pages", seed = "0", count = "0"] = process.argv.slice(2);
let state = Number(seed) * 7919 + 1;
const next = (n: number): number => { state = (Math.imul(state, 1103515245) + 12345) & 0x7fffffff; return (state >> 8) % n; };
const pick = <T>(xs: readonly T[]): T => xs[next(xs.length)]!;

/** The page, and with `files` 2 a file beside it that has what stands at the top. With 3 the page gets that through an index: the first name is its default, and the others have
 * their own name or another one. With 4 each class is in a file of its own too. */
function page(id: string, a: Form, s: Sender, files: number): Record<string, string> {
  // The address and the code that sends it can have names in common.
  const own = (x: string | undefined): string | undefined => x?.replace(/(?<![\w"/])(o|p|c|r|m|x|all|api|Api|Turn|make|move|one|two|look|kept|give|send|run)(?![\w"/])/g, "$1_");
  a = { is: own(a.is)!, ...(a.top && { top: own(a.top)! }), ...(a.before && { before: own(a.before)! }) };
  const imports = /^import .*?;/.exec(s.top ?? "")?.[0] ?? "";
  const top = [a.top, (s.top ?? "").slice(imports.length)].filter(Boolean).join("\n");
  const body = ["export async function page(on: boolean): Promise<void> {", "  void on;", a.before, s.before, `  ${s.send.replaceAll("@", a.is)}`, "}"];
  const done = (lines: (string | undefined)[]): string => lines.filter(Boolean).join("\n").replaceAll("/$", "/" + id).replaceAll('"$"', `"${id}"`).replaceAll("§", id) + "\n";
  // Only what stands outside of all braces, but for a pattern: `{ get: g }` declares `g`.
  let flat = top.replace(/(const|let) \{([^{}]*)\} = /g, (_, k: string, x: string) => `${k} <${x.replace(/\w+: /g, "").trim()}> = `);
  for (let last = ""; last !== flat;) { last = flat; flat = flat.replace(/\{[^{}]*\}/g, ";"); }
  const names = [...flat.matchAll(/\b(?:async function|function|const|let|class) (?:(\w+)|<([\w, ]+)>)/g)].flatMap((m) => m[1] ?? m[2]!.split(", "));
  const types = [...top.matchAll(/\binterface (\w+)/g)].map((m) => m[1]!);
  if (files < 2 || !names.length) return { [id]: done([imports, top, ...body]) };
  const typed = types.length ? `import type { ${types.join(", ")} } from "./${id}.lib.ts";` : "";
  // A class has one line, and needs no other name of the top but a class or a type.
  const classes = files === 4 ? top.split("\n").flatMap((l) => l.match(/\bclass \w+[^{]*\{.*?\}(?= class | const | interface | function |$)/g) ?? []) : [];
  const moved = classes.map((c) => /class (\w+)/.exec(c)![1]!);
  const rest = classes.reduce((t, c) => t.replace(c, ""), top);
  const out: Record<string, string> = {
    [id + ".lib"]: done([imports, moved.length ? `import { ${moved.join(", ")} } from "./${id}.more.ts";` : "", rest, `export { ${names.join(", ")} };`, types.length ? `export type { ${types.join(", ")} };` : ""]),
  };
  if (moved.length) out[id + ".more"] = done([imports, typed, ...classes, `export { ${moved.join(", ")} };`]);
  let uses = `import { ${names.join(", ")} } from "./${id}.lib.ts";`;
  if (files > 2) {
    const [first = "", ...more] = names;
    const other = more.filter((_, k) => k % 2 === 0);
    out[id + ".index"] = done([`export * from "./${id}.lib.ts";`, `export { ${[first + " as default", ...other.map((n) => `${n} as ${n}Too`)].join(", ")} } from "./${id}.lib.ts";`]);
    uses = `import ${first}${more.length ? `, { ${more.map((n) => (other.includes(n) ? `${n}Too as ${n}` : n)).join(", ")} }` : ""} from "./${id}.index.ts";`;
  }
  out[id] = done([imports, uses, typed, ...body]);
  return out;
}

// Code that writes to an object without the name of a member makes the fields of each class unknown that it can mean, also in other pages. So these pages are apart, or a fault
// in others could hide behind them. A seed that is even has them too.
const fills = (f: Form | Sender): boolean => /Object\.assign\(|\w\[k\] = /.test(JSON.stringify(f));
const isOne = Number(seed) % 2 === 0 && seed !== "0" ? () => true : (f: Form | Sender): boolean => fills(f) === (count === "fills");
for (const all of [addresses, senders]) for (const [n, f] of Object.entries(all)) if (!isOne(f)) delete (all as Record<string, unknown>)[n];

const pages: [string, Form, Sender][] = seed === "0"
  ? [...Object.entries(addresses).map(([n, a]): [string, Form, Sender] => ["address " + n, a, { send: `await fetch(@)` }]), ...Object.entries(senders).map(([n, s]): [string, Form, Sender] => ["sender " + n, { is: `"/$/a"` }, s])]
  : Array.from({ length: Number(count) }, () => { 
    const [a, w, s] = [pick(Object.keys(addresses).filter((x) => !addresses[x]!.isAlone)), pick(Object.keys(ways)), pick(Object.keys(senders))];
    const [f, way] = [addresses[a]!, ways[w]!];
    const asks = (x: Form | Sender): boolean => /\bon\b/.test(JSON.stringify(x));
    if (f.isHidden && (asks(way) || asks(senders[s]!))) return [`${a} none fetch`, f, senders["fetch"]!];
    return [`${a} ${w} ${s}`, { ...f, is: way.is.replace("@", () => f.is), top: [f.top, way.top].filter(Boolean).join("\n") }, senders[s]!];
  });
fs.mkdirSync(folder + "/src", { recursive: true });
// Small packages: one that sends for who calls it, and the parts of `swr` and `react` that count here.
const small: Record<string, Record<string, string>> = {
  "sends-for-you": {
    "index.js": `export async function load(...args) { const back = await globalThis.fetch(...args); if (!back.ok) throw new Error("no"); return back }
export async function fetchJson(...args) { const back = await load(...args); return back.text() }
export const withPrefix = (u, o) => load("/lib" + u, o);
export async function alsoOther(...args) { await load("/other/" + 1); return load(...args) }
export async function byMethod(u, o) { return fetch(u, { ...o, method: "PATCH" }) }\n`,
    "index.d.ts": `export declare function load(...args: Parameters<typeof globalThis.fetch>): Promise<Response>;
export declare function fetchJson<T>(...args: Parameters<typeof globalThis.fetch>): Promise<T>;
export declare const withPrefix: (u: string, o?: RequestInit) => Promise<Response>;
export declare function alsoOther(...args: Parameters<typeof globalThis.fetch>): Promise<Response>;
export declare function byMethod(u: string, o?: RequestInit): Promise<Response>;\n`,
  },
  swr: {
    "index.js": `let given;\nexport const SWRConfig = (p) => { given = p.value.fetcher };\nexport default (key, f) => { const k = typeof key === "function" ? key() : key; return k ? (typeof f === "function" ? f : given)(k) : undefined };\n`,
    "index.d.ts": `declare const useSWR: (key: any, f?: ((key: any) => unknown) | null, o?: object) => any;\nexport default useSWR;\nexport declare const SWRConfig: (p: { value: { fetcher?: (key: any) => unknown } }) => null;\n`,
    "infinite.js": `export default (key, f) => { const k = key(0, null); return k ? f(k) : undefined };\n`,
    "infinite.d.ts": `declare const useSWRInfinite: (key: (page: number, last: any) => any, f: (key: any) => unknown) => any;\nexport default useSWRInfinite;\n`,
  },
  react: { "index.js": "export const createElement = (c, p) => c(p);\n", "index.d.ts": "export declare const createElement: (c: (p: any) => unknown, p: object) => unknown;\n" },
};
fs.mkdirSync(`${folder}/node_modules/sends-without-types`, { recursive: true });
fs.writeFileSync(`${folder}/node_modules/sends-without-types/package.json`, JSON.stringify({ name: "sends-without-types", version: "1.0.0", type: "module", main: "index.js" }));
fs.writeFileSync(`${folder}/node_modules/sends-without-types/index.js`, `export const send = (u) => fetch(u);\nexport const make = (method) => ({ send: (u) => fetch(u, { method }) });\n`);
for (const [n, files] of Object.entries(small)) {
  fs.mkdirSync(`${folder}/node_modules/${n}`, { recursive: true });
  const more = n === "swr" ? { "./infinite": { types: "./infinite.d.ts", default: "./infinite.js" } } : {};
  files["package.json"] = JSON.stringify({ name: n, version: "1.0.0", type: "module", types: "index.d.ts", exports: { ".": { types: "./index.d.ts", default: "./index.js" }, ...more } });
  for (const [f, text] of Object.entries(files)) fs.writeFileSync(`${folder}/node_modules/${n}/${f}`, text);
}
// With `strict` a type says whether a text can be `undefined`. About half of the folders have that.
if (seed === "0" ? count === "2" || count === "4" : Number(seed) % 4 > 1) fs.writeFileSync(folder + "/tsconfig.json", JSON.stringify({ compilerOptions: { strict: true, module: "esnext", moduleResolution: "bundler", lib: ["esnext", "dom", "dom.iterable"], target: "esnext", noEmit: true, allowImportingTsExtensions: true }, include: ["src"] }));
else fs.rmSync(folder + "/tsconfig.json", { force: true });
const names: Record<string, string> = {};
pages.forEach(([name, a, s], i) => { names["k" + i] = name; for (const [f, text] of Object.entries(page("k" + i, a, s, seed !== "0" ? 1 + next(4) : Number(count) || (count === "fills" ? 1 + (i % 4) : 1)))) fs.writeFileSync(`${folder}/src/${f}.ts`, text); });
if (seed === "0" && count in changed) {
  fs.rmSync(folder + "/src", { recursive: true });
  fs.mkdirSync(folder + "/src", { recursive: true });
  fs.writeFileSync(`${folder}/src/k0.ts`, changed[count] + `\nexport async function page(): Promise<void> { ${changed[count]!.includes("send = ") ? `await send("/k0/a")` : changed[count]!.includes("axios") ? `await axios.get("/k0/a")` : `await fetch("/k0/a")`} }\n`);
  fs.writeFileSync(folder + "/names.json", JSON.stringify({ k0: count }));
} else fs.writeFileSync(folder + "/names.json", JSON.stringify(names));
