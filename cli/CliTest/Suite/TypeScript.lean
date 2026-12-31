module

public import CliTest.Suite.Grpc
public import Cli.Reader

public section

/-! A client in TypeScript, its server in Go, and what the reader for TypeScript cannot know. -/

namespace CliTest

/-- The example, as a project of its own, with the packages of its page. -/
def Context.typescript (c : Context) : IO Project := do
  let p ← c.copy "shop" (c.cli / "examples/shop") fun p => IO.FS.rename (p.dir / "go.mod.txt") (p.dir / "go.mod")
  discard <| must (p.dir / "web") "npm" #["ci", "--ignore-scripts", "--no-audit", "--no-fund"]
  return p

namespace Suite

private def page := "web/src/page.ts"
private def opens := ["ask", "OrderPage.open"]
private def returned := "return `Order: ${title}`;"
/-- What reaches the function that `returned` stands in. -/
private def heading := ["ask", "OrderPage.heading", "--back"]

private def slotTypes := "export function run(f: () => void) { f(); }
export function given(f: () => void): () => void { return () => f(); }
export function same(f: () => void): () => void { return f; }
export declare function outside<T>(f: T): T;\n"

/-- What is put into `s#.i`, where `set#` does it. Then `to#` runs when somebody calls the slot, and `not#` does not. -/
private def slots : List (String × String) := [
  ("an arrow in an object", "export function set#() { not#(); s#.i = { m#: () => to#() }; }"),
  ("a method in an object", "export function set#() { not#(); s#.i = { m#() { to#(); } }; }"),
  ("a getter", "export function set#() { not#(); s#.i = { get m#() { return () => to#(); } }; }"),
  ("a function in a variable", "export function set#() { not#(); const f = () => to#(); s#.i = { m#: f }; }"),
  ("a short property", "export function set#() { not#(); const m# = () => to#(); s#.i = { m# }; }"),
  ("a variable that is set again", "export function set#(b: boolean) { not#(); let f = () => {}; if (b) f = () => to#(); s#.i.m# = f; }"),
  ("a slot that is set again", "export function set#() { not#(); s#.i.m# = () => {}; s#.i.m# = () => to#(); }"),
  ("one of two", "export function set#(b: boolean) { not#(); s#.i.m# = b ? () => {} : () => to#(); }"),
  ("a function inside of a function", "export function set#() { not#(); function f() { g(); } function g() { to#(); } s#.i.m# = f; }"),
  ("a variable from around", "export function set#() { not#(); const f = () => to#(); s#.i.m# = () => f(); }"),
  ("a pattern", "export function set#() { not#(); const { f } = { f: () => to#() }; s#.i.m# = () => f(); }"),
  ("a class inside of a function", "export function set#() { not#(); class C { f = () => to#(); m#() { this.f(); } } s#.i = new C(); }"),
  ("a class without a name", "export function set#() { not#(); s#.i = new (class { m#() { to#(); } })(); }"),
  ("a loop of a library around it", "export function set#() { not#(); [1].forEach((n: any) => { s#.i.m# = () => { to#(); String(n); }; }); }"),
  ("a function that returns one", "function make#() { return () => to#(); }\nexport function set#() { not#(); s#.i.m# = make#(); }"),
  ("one that is called at once", "export function set#() { not#(); s#.i.m# = (() => () => to#())(); }"),
  ("a default parameter", "export function set#() { not#(); s#.i.m# = (f = () => to#()) => f(); }"),
  ("a parameter from around", "export function set#(f: () => void) { s#.i.m# = () => f(); }\nexport function start#() { not#(); set#(() => to#()); }"),
  ("a parameter in a pattern", "type P# = { f: () => void };\nexport function set#({ f }: P#) { s#.i.m# = () => f(); }\nexport function start#() { not#(); set#({ f: () => to#() }); }"),
  ("a function of the repository around it", "export function set#() { not#(); s#.i.m# = given(() => to#()); }"),
  ("a function of a library around it", "export function set#() { not#(); s#.i.m# = outside(() => to#()); }"),
  ("a function in a function in a function", "export function set#() { not#(); run(() => run(() => { s#.i.m# = () => run(() => to#()); })); }"),
  ("a field of a class", "class K# { f = () => {}; m#() { this.f(); } }\nexport function set#() { not#(); const k = new K#(); k.f = () => to#(); s#.i = k; }")]

/-- The same, where only the function around it says what is taken from it. So all of `set#` counts. -/
private def around : List (String × String) := [
  ("an object from around", "export function set#() { const o = { f: () => to#() }; s#.i.m# = () => o.f(); }"),
  ("a member that is set again", "export function set#() { const o = { f: () => {} }; o.f = to#; s#.i.m# = o.f; }"),
  ("a pattern that puts something into a variable", "export function set#() { let f = () => {}; ({ f } = { f: to# }); s#.i.m# = () => f(); }"),
  ("a loop that does", "export function set#() { let f = () => {}; for ({ f } of [{ f: to# }]); s#.i.m# = () => f(); }"),
  ("what was thrown", "export function set#() { try { throw to# } catch (e) { s#.i.m# = () => (e as () => void)(); } }"),
  ("arguments", "function set#(_f: () => void) { s#.i.m# = () => { arguments[0](); }; }\nexport function start#() { set#(to#); }"),
  ("the rest of the parameters", "function set#(...f: any[]) { s#.i.m# = () => { f[0](); }; }\nexport function start#() { set#(to#); }"),
  ("a parameter of type Function", "function set#(f: Function) { s#.i.m# = () => { f(); }; }\nexport function start#() { set#(to#); }"),
  ("a parameter of type unknown", "function set#(f: unknown) { s#.i.m# = () => { (f as () => void)(); }; }\nexport function start#() { set#(to#); }"),
  ("a field of type unknown", "class K# { f: unknown; constructor(g: unknown) { this.f = g; s#.i = { m#: () => { (this.f as () => void)(); } }; } }\nexport function start#() { new K#(to#); }"),
  ("a map", "export function set#() { const h = new Map([[\"a\", to#]]); s#.i = { m#: h.get(\"a\")! }; }"),
  ("a list that is filled later", "export function set#() { const l: Function[] = []; l.push(to#); s#.i.m# = () => l.forEach((f) => f()); }"),
  ("a parameter that a library gives", "export function set#() { const l: any[] = [to#]; l.forEach((f) => { s#.i.m# = () => f(); }); }"),
  ("a promise", "export function set#() { const p = Promise.resolve(to#); s#.i.m# = async () => { (await p)(); }; }"),
  ("an object that another function fills", "function fill#(o: { f: () => void }) { o.f = to#; }\nexport function set#() { const o = { f: () => {} }; fill#(o); s#.i.m# = () => o.f(); }"),
  ("an object that a library fills", "export function set#() { const o = { f() {} }; Object.assign(o, { f: to# }); s#.i.m# = () => o.f(); }"),
  ("an object that is filled under another type", "const o# = { f() {} };\nexport function set#() { const p: { f: () => void } = o#; p.f = to#; s#.i.m# = () => o#.f(); }"),
  ("an instance that another function fills", "class K# { f = () => {}; }\nfunction fill#(o: { f: () => void }) { o.f = to#; }\nexport function set#() { const o = new K#(); fill#(o); s#.i.m# = () => o.f(); }"),
  ("an object that is filled under a key", "interface O# { f#: () => void }\nexport function set#() { const o: O# = { f#() {} }; const k: keyof O# = \"f#\"; o[k] = to#; s#.i.m# = () => o.f#(); }"),
  ("a template", "function set#(_s: TemplateStringsArray, f: any) { s#.i.m# = () => { f(); }; }\nexport function start#() { set#`a${to#}`; }"),
  ("a member of a type without a name", "function set#(p: { f: () => void }) { s#.i.m# = () => p.f(); }\nexport function start#() { set#({ f: to# }); }")]

/-- `run#` gets `to#` from `one#`, and `not#` from `two#`. In the first list it only calls what it gets, so `one#` does not lead to `not#`. -/
private def onlyCalls : List (String × String) := [
  ("a call", "function run#(f: () => void) { f(); }"),
  ("a call if it is there", "function run#(f?: () => void) { if (f) f(); f?.(); f && f(); if (typeof f === \"function\" && f !== undefined) f.call(null); }"),
  ("a parameter that has something by itself", "function run#(f: () => void = () => {}) { f(); }"),
  ("handed on to one that only calls it", "function last#(g: () => void) { g(); }\nfunction run#(f: () => void) { last#(f); }"),
  ("a function without a name that is handed on", "function last#(g: () => void) { g(); }\nfunction run#(f: () => void) { last#(() => f()); }"),
  ("a function without a name in a library", "function run#(f: () => void) { [1].forEach(() => f()); return (() => f())(); }"),
  ("a function that calls itself", "function run#(f: () => void, n = 1) { if (n) run#(f, n - 1); f(); }"),
  ("one that can be called in two ways", "function run#(f: () => void): void;\nfunction run#(f: () => void, n: number): void;\nfunction run#(f: () => void, n?: number) { f(); }"),
  ("a parameter after `this`", "function run#(this: void, f: () => void) { f(); }"),
  ("an async function", "async function run#(f: () => void) { await f(); }"),
  ("a constant", "const run# = (f: () => void) => { f(); };")]

/-- Here somebody can keep what `run#` gets, so all stays as wide as it is. -/
private def keeps : List (String × String) := [
  ("it is put somewhere", "const kept# = {} as { f: () => void };\nfunction run#(f: () => void) { kept#.f = f; kept#.f(); }"),
  ("it is returned", "function give#(f: () => void) { return f; }\nfunction run#(f: () => void) { give#(f)(); }"),
  ("it is put into a variable", "function run#(f: () => void) { const g = f; g(); }"),
  ("it is set again", "function run#(f: () => void) { f = f ?? (() => {}); f(); }"),
  ("a function without a name keeps it", "function run#(f: () => void) { const g = () => f(); g(); }"),
  ("all arguments", "function run#(f: () => void) { arguments[0](); f; }"),
  ("the rest of the parameters", "function run#(...fs: (() => void)[]) { fs[0](); }"),
  ("a list", "function run#(f: () => void) { for (const g of [f]) g(); }")]

/-- `call#` runs `to#`, and the language makes the call. `not#` is a member with the same name of something else. -/
private def language : List (String × String) := [
  ("a loop", "class I# { *[Symbol.iterator]() { to#(); yield 1 } }\nexport function call#() { for (const _ of new I#()); }"),
  ("a loop over an interface", "class I# implements Iterable<number> { *[Symbol.iterator]() { to#(); yield 1 } }\nfunction all#(i: Iterable<number>) { for (const _ of i); }\nexport function call#() { all#(new I#()) }"),
  ("a loop that waits", "class I# { async *[Symbol.asyncIterator]() { to#(); yield 1 } }\nexport async function call#() { for await (const _ of new I#()); }"),
  ("the next value", "class N# { next() { to#(); return { done: true as const, value: 1 } } }\nclass I# { [Symbol.iterator]() { return new N#() } }\nexport function call#() { for (const _ of new I#()); }"),
  ("a list of all", "class I# { *[Symbol.iterator]() { to#(); yield 1 } }\nexport function call#() { return [...new I#()] }"),
  ("arguments", "class I# { *[Symbol.iterator]() { to#(); yield 1 } }\nfunction f#(..._n: number[]) {}\nexport function call#() { f#(...new I#()) }"),
  ("the first of a list", "class I# { *[Symbol.iterator]() { to#(); yield 1 } }\nexport function call#() { const [a] = new I#(); return a }"),
  ("yield*", "class I# { *[Symbol.iterator]() { to#(); yield 1 } }\nfunction* g#() { yield* new I#() }\nexport function call#() { g#().next() }"),
  ("Array.from", "class I# { *[Symbol.iterator]() { to#(); yield 1 } }\nexport function call#() { return Array.from(new I#()) }"),
  ("a template", "class X# { toString() { to#(); return 'x' } }\nexport function call#() { return `${new X#()}` }"),
  ("a sum with a text", "class X# { toString() { to#(); return 'x' } }\nexport function call#() { return 'a' + new X#() }"),
  ("String", "class X# { toString() { to#(); return 'x' } }\nexport function call#() { return String(new X#()) }"),
  ("a list as a text", "class X# { toString() { to#(); return 'x' } }\nexport function call#() { return [new X#()].join() }"),
  ("a number", "class X# { valueOf() { to#(); return 1 } }\nexport function call#() { return +new X#() }"),
  ("what is less", "class X# { valueOf() { to#(); return 1 } }\nexport function call#() { return new X#() < new X#() }"),
  ("Symbol.toPrimitive", "class X# { [Symbol.toPrimitive]() { to#(); return 1 } }\nexport function call#() { return `${new X#()}` }"),
  ("a text of an interface", "interface T# { a#: number }\nclass X# implements T# { a# = 1; toString() { to#(); return 'x' } }\nfunction show#(t: T#) { return t.toString() }\nexport function call#() { return show#(new X#()) }"),
  ("JSON", "class X# { toJSON() { to#(); return 1 } }\nexport function call#() { return JSON.stringify({ x: new X#() }) }"),
  ("await", "class P# { then(f: (n: number) => void) { to#(); f(1) } }\nexport async function call#() { await new P#() }"),
  ("instanceof", "class K# { static [Symbol.hasInstance](_x: unknown) { to#(); return true } }\nexport function call#() { return {} instanceof K# }"),
  ("using", "class D# { [Symbol.dispose]() { to#() } }\nexport function call#() { using d = new D#(); void d }"),
  ("a value of its own in a pattern", "export function call#() { let f: () => void; ({ f = to# } = {} as { f?: () => void }); f() }")]

/-- `set#` hands `to#` over in a way that no type names, and `call#` runs it. -/
private def otherWays : List (String × String) := [
  ("Object.defineProperty", "interface S# { run#(): void }\nconst s#: S# = { run#() {} };\nexport function set#() { Object.defineProperty(s#, 'run#', { value: () => to#() }) }\nexport function call#() { s#.run#() }"),
  ("Object.assign", "interface S# { run#(): void; b#: number }\nconst s#: S# = { run#() {}, b#: 1 };\nexport function set#() { Object.assign(s#, { run#: to# }) }\nexport function call#() { s#.run#() }"),
  ("Reflect.set", "interface S# { run#(): void }\nconst s#: S# = { run#() {} };\nexport function set#() { Reflect.set(s#, 'run#', to#) }\nexport function call#() { s#.run#() }"),
  ("a proxy", "interface S# { run#(): void }\nlet s#: S# = { run#() {} };\nexport function set#() { s# = new Proxy(s#, { get: () => to# }) }\nexport function call#() { s#.run#() }"),
  ("a member of `this`", "let g# = () => {};\nfunction f#(this: { go#(): void }) { g# = () => this.go#() }\nexport function set#() { f#.call({ go#: to# }) }\nexport function call#() { g#() }"),
  ("`this` as a function", "let g# = () => {};\nfunction f#(this: () => void) { g# = () => this() }\nexport function set#() { f#.call(to#) }\nexport function call#() { g#() }"),
  ("a class for another one", "class K# { static m#() { to#() } }\nclass L# { static m#() {} }\nlet k#: typeof L# = L#;\nexport function set#() { k# = K# }\nexport function call#() { k#.m#() }"),
  ("a class below", "class K# { static m#() {} }\nclass L# extends K# { static m#() { to#() } }\nlet k#: typeof K# = K#;\nexport function set#() { k# = L# }\nexport function call#() { k#.m#() }"),
  ("a type parameter", "let g# = () => {};\nfunction put#<T extends { f#: () => void }>(t: T) { g# = () => t.f#() }\nexport function set#() { put#({ f#: to# }) }\nexport function call#() { g#() }"),
  ("any object", "let g# = () => {};\nfunction put#(t: object) { g# = () => (t as { f#(): void }).f#() }\nexport function set#() { put#({ f#: to# }) }\nexport function call#() { g#() }")]

def typescript : Suite where
  name := "TypeScript"
  run c := do
    let p ← c.typescript
    p.case "from the page to the server" do
      let j ← p.answer 0 opens
      reaches j "operation:shop.orders.v1.Orders/Get"
      step j "server/orders.Server.Get" "server/orders/orders.go:15"
      reaches j "code:server/store.Find"
      noReach j "Orders/Cancel"
      let given ← texts j "given"
      expect "both readers are named" (given.any (has · "TypeScript's type checker") && given.any (has · "Go's type checker")) s!"{given}"
      (← p.run opens).says ["missing: none", "operation shop.orders.v1.Orders/Get  web/src/page.ts:8", "=> server/orders.Server.Get"]
      expectEq "the project is as it was" (← p.git #["status", "--porcelain"]) ""
    p.case "from the server to the page" do
      let j ← p.answer 0 ["ask", "store.Remove", "--back"]
      step j "web/src/page.OrderPage.close" "web/src/page.ts:13"
      noReach j "OrderPage.open"
    p.case "a server in TypeScript" do
      p.write "web/src/server.ts" "import type { ConnectRouter, ServiceImpl } from \"@connectrpc/connect\";
import { Orders } from \"../gen/orders/v1/orders_pb\";
const orders: ServiceImpl<typeof Orders> = { get: () => ({ title: \"\" }), cancel };
function cancel() { return {}; }
export function routes(r: ConnectRouter) { r.service(Orders, orders); }
export function unknown(r: ConnectRouter, o: ServiceImpl<typeof Orders>) { return r; }\n"
      step (← p.answer 0 ["ask", "Orders/Get"]) "web/src/server.orders.get" "web/src/server.ts:3"
      step (← p.answer 0 ["ask", "Orders/Cancel"]) "web/src/server.cancel" "web/src/server.ts:4"
      p.edit "web/src/server.ts" "{ return r; }" "{ r.service(Orders, o); }"
      openFor (← p.answer 3 ["ask", "Orders/Get"]) "registers a value that does not show what serves shop.orders.v1.Orders/Get"
    p.case "a client behind an interface" do
      p.write "web/src/api.ts" "import { ordersClient } from \"./client\";
export interface Api { get(r: { id: string }): Promise<{ title: string }> }
const api: Api = ordersClient(null!);
export const load = () => api.get({ id: \"1\" });\n"
      reaches (← p.answer 0 ["ask", "api.load"]) "operation:shop.orders.v1.Orders/Get"
    p.case "a package of the repository that is not built" do
      p.write "kit/package.json" "{ \"name\": \"@shop/kit\", \"exports\": { \"./v2\": { \"types\": \"./dist/v2.d.ts\" } } }\n"
      p.write "kit/src/v2.ts" "export function shout(s: string) { return s + \"!\"; }\n"
      p.edit page "\nexport class" "import { shout } from \"@shop/kit/v2\";\n\nexport class"
      p.edit page returned "return shout(title);"
      reaches (← p.answer 0 ["ask", "v2.shout", "--back"]) "code:web/src/page.OrderPage.open"
    p.case "a type parameter that can be nothing" do
      -- Asking such a type for its parts never ended in the login app of ZITADEL.
      p.write "web/src/box.ts" "export type Box<T> = { get?: T };
export function open<T>(b: Box<T>) { return (b.get as NonNullable<T>); }\nexport const load = () => open({ get: 1 });\n"
      reaches (← p.answer 0 ["ask", "box.open", "--back"]) "code:web/src/box.load"
    p.case "a value of type any" do
      p.edit page returned "return (title as any).heading();"
      openFor (← p.answer 3 heading) "web/src/page.ts:18 calls heading of a value whose type is any"
      -- It can only be something with this name.
      expectEq "another name is not touched" ((← texts (← p.answer 0 ["ask", "clientFor", "--back"]) "open_because")) []
    p.case "an operation that a client calls by another spelling" do
      -- No `.proto` file is read here, so only the row knows the operation. `@grpc/proto-loader` names it with lodash's camelCase.
      p.append "mitos.toml" "[[link]]\nrel = \"serves\"\nfrom = \"server/store.Find\"\nto = \"k.Keys/ListAPIKeys\"\n
[[link]]\nrel = \"serves\"\nfrom = \"server/store.Find\"\nto = \"k.Keys/get_user\"\n
[[link]]\nrel = \"serves\"\nfrom = \"server/store.Find\"\nto = \"k.Keys/toString\"\n"
      p.write "web/src/keys.ts" "declare function load(p: string): any;
const client = load(\"keys.proto\");
export function listKeys() { return client.listApiKeys({}); }
export function user() { const { getUser } = client; return getUser({}); }
export function later() { const f = client.listApiKeys; return f({}); }
export function text() { return client.toString$({}); }
export function handed(run: (f: unknown) => void) { run(client.listApiKeys); }\n"
      let why (line name : String) := s!"web/src/keys.ts:{line} calls {name} of a value whose type is any"
      let j ← p.answer 3 ["ask", "ListAPIKeys", "--back"]
      openFor j (why "3" "listApiKeys"); openFor j (why "5" "listApiKeys")
      openFor j "web/src/keys.ts:7 takes listApiKeys of a value whose type is any"
      openFor (← p.answer 3 ["ask", "k.Keys/get_user", "--back"]) (why "4" "getUser")
      openFor (← p.answer 3 ["ask", "k.Keys/toString", "--back"]) (why "6" "toString$")
      openFor (← p.answer 3 ["ask", "keys.listKeys"]) (why "3" "listApiKeys")
      let r ← p.run ["ask", "keys.listKeys", "--to", "ListAPIKeys"]
      r.silent "? no,"; r.silent "? no\n"
      -- Another operation is not meant.
      discard <| p.answer 0 ["ask", "Orders/Get", "--back"]
    p.case "a text that spells an operation in another way" do
      p.append "mitos.toml" "[[link]]\nrel = \"serves\"\nfrom = \"server/store.Find\"\nto = \"k.Keys/ListAPIKeys\"\n"
      p.write "web/keys.vue" "<script>client.listApiKeys({})</script>\n"
      openFor (← p.answer 3 ["ask", "ListAPIKeys", "--back"]) "web/keys.vue is not read, and its text has the name"
    p.case "an import that is not there" do
      p.edit page "\nexport class" "import { heading } from \"./gone\";\n\nexport class"
      p.edit page returned "return heading(title);"
      openFor (← p.answer 3 heading) "web/src/page.ts:3 imports ./gone, which is not found"
    p.case "a client that is not read" do
      p.edit page "\nexport class" "import { createChannel } from \"nice-grpc\";\n\nexport class"
      openFor (← p.answer 3 opens) "web/src/page.ts:3 uses nice-grpc, and this client of gRPC is not read"
    p.case "a file that is not read" do
      p.write "web/old.vue" "<script>
import { createClient } from \"@connectrpc/connect\";
import { Orders } from \"./gen/orders/v1/orders_pb.js\";
import { ordersClient } from './src/client'; ordersClient();
export const drop = (transport, id) => createClient(Orders, transport).cancel({ id });
</script>\n"
      let why := "web/old.vue is not read, and its text has the name"
      openFor (← p.answer 3 ["ask", "client.ordersClient", "--back"]) why
      openFor (← p.answer 3 ["ask", "Orders/Cancel", "--back"]) why
      openFor (← p.answer 3 ["ask", "Orders/Cancel"]) why
      -- Its text has no `get`.
      discard <| p.answer 0 ["ask", "Orders/Get", "--back"]
    p.case "a client and a server in JavaScript" do
      p.write "web/old.js" "const { createClient } = require('@connectrpc/connect');
const { Orders } = require('./gen/orders/v1/orders_pb');
exports.drop = (transport, id) => createClient(Orders, transport).cancel({ id });
exports.routes = (/** @type {import('@connectrpc/connect').ConnectRouter} */ r) => r.service(Orders, { get });
function get() { return {}; }\n"
      step (← p.answer 0 ["ask", "Orders/Cancel", "--back"]) "web/old.drop" "web/old.js:3"
      step (← p.answer 0 ["ask", "Orders/Get"]) "web/old.get" "web/old.js:5"
      -- Without the type, only the name of the member tells.
      p.edit "web/old.js" "/** @type {import('@connectrpc/connect').ConnectRouter} */ " ""
      openFor (← p.answer 3 ["ask", "Orders/Get"]) "web/old.js:4 calls service of a value whose type is any, and that can register a service"
    p.case "without the packages" do
      IO.FS.removeDirAll (p.dir / "web/node_modules")
      let j ← p.answer 3 opens
      openFor j "imports @connectrpc/connect, which is not found. There is no node_modules, so install the packages first"
      discard <| must (p.dir / "web") "npm" #["ci", "--ignore-scripts", "--no-audit", "--no-fund"]
      discard <| p.answer 0 opens
    p.case "a function that is called through a value" do
      p.write "web/src/value.ts" "export function sync() {}
export function sent() {}
export function shown() {}
export function kept() {}
export function listed() {}
export class Disk { constructor(private go: () => void) {} flush() { this.go(); } }
export const disk = () => new Disk(sync);
export function each(f: () => void) { [1].forEach(f); }
export const run = () => each(sent);
type Props = { on: () => void };
export function view(p: Props) { p.on(); }
export const page = () => view({ on: shown });
const pick = () => kept;
export function chosen() { const f = pick(); f.call(null); }
export function loop(all: Props[\"on\"][]) { for (const f of all) f(); }
export const start = () => loop([listed]);
export function loose(f: () => void) { f(); }
export const table = [loose];\n"
      -- A field, a parameter, a property and a result, from the caller and back.
      for (caller, f) in [("Disk.flush", "sync"), ("value.each", "sent"), ("value.view", "shown"), ("value.chosen", "kept")] do
        reaches (← p.answer 0 ["ask", caller]) s!"code:web/src/value.{f}"
        reaches (← p.run ["ask", s!"value.{f}", "--back", "--json"] >>= fun r => IO.ofExcept (Lean.Json.parse r.out)) s!"code:web/src/{if caller == "Disk.flush" then "value." else ""}{caller}"
      -- What stands in a list has the type of the list.
      reaches (← p.answer 0 ["ask", "value.loop"]) "code:web/src/value.listed"
      reaches (← p.answer 3 ["ask", "value.listed", "--back"]) "code:web/src/value.loop"
      openFor (← p.answer 3 ["ask", "value.loose"]) "web/src/value.ts:17 has the parameter f, and nobody knows all that its function gets"
      discard <| p.answer 0 ["ask", "OrderPage.heading", "--back"]
    p.case "the calls that an extension asks for" do
      p.write "web/src/track.ts" "export function send(topic: string, by: unknown, more?: unknown) {}\n"
      p.edit page "\nexport class" "import * as track from \"./track\";\nconst topic = \"seen\";\nexport function look() { track.send(topic, look, 1 + 1); }\n\nexport class"
      let some r := Cli.readers.find? (·.name == "ts") | throw (.userError "no reader for TypeScript")
      let ran ← exec p.dir ((← Cli.home) / "mitos" / s!"ts-{hash r.source}" / "reader").toString #[p.dir.toString, "track.send"]
      let calls := (ran.out.splitOn "\n").filter (has · "\"call\":true")
      -- The same form as from Go. The last argument is known only when the program runs.
      expectEq "one call, with what its arguments are" calls ["{\"unit\":\"TypeScript project web\",\"call\":true,\"from\":\"web/src/page.look\"," ++
        "\"to\":\"web/src/track.send\",\"path\":\"web/src/page.ts\",\"line\":5,\"args\":[{\"text\":\"seen\"},{\"name\":\"web/src/page.look\"},{}]}"]
    p.case "doctor and setup" do
      p.write "web/old.js" "export function old() {}\n"
      p.edit page returned "return (title as any).heading();"
      let r ← p.run ["doctor"]; r.code? 0
      r.says ["3 files of TypeScript and 1 file of JavaScript, ", "This TypeScript and JavaScript code could not be read", "web/src/page.ts:18 calls heading of a value whose type is any"]
      let q ← c.project "plain" [("package.json", "{}\n"), ("lib/a.js", "exports.f = () => g();\nfunction g() {}\n")]
      let r ← q.run ["setup"]; r.code? 0; r.says ["1 file of JavaScript, ", "All of the TypeScript and JavaScript code could be read"]
      let r ← q.run ["ask", "a.g", "--back"]; r.code? 0 "a question without --use"; r.says ["lib/a.f"]
    -- `Story` puts a function into `getApp`. It is no `getApp` itself, so who uses `Story` or what stands where it does is not asked for.
    p.case "a function without a name that is put somewhere" do
      let q ← c.project "double" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("client.ts", "export interface IClient { getApp(): number }
export class Client implements IClient { getApp() { return 1 } }
export function realCaller(c: IClient) { return c.getApp() }\n"),
        ("ui.ts", "export function show(component: () => unknown) { return component() }
export function Button() { return 1 }
export function Page() { return show(Button) }
export function Other() { return Button() }\n"),
        ("story.ts", "import type { IClient } from \"./client\";
import { show } from \"./ui\";
export function Story(ctx: { tshd: IClient }) { ctx.tshd.getApp = () => 2; return 1 }
export const meta = { component: Story };
export function run() { return show(() => Story({ tshd: { getApp: () => 3 } })) }\n")]
      let users (n : String) (more : List String := []) : CheckM (List String) := do return (← (← items (← q.answer 0 (["uses", n] ++ more)) "uses").mapM (text · "name")).eraseDups.mergeSort
      expectEq "who uses it" (← users "Client.getApp") ["client.realCaller", "story.Story", "story.run"]
      expectEq "who uses a function that is put next to one without a name" (← users "ui.Button") ["ui.Other", "ui.Page", "ui.show"]
      expectEq "and what needs its signature" (← users "ui.Button" ["--signature"]) ["story.run", "ui.Other", "ui.Page", "ui.show"]
      let r ← q.run ["uses", "Client.getApp", "--signature"]
      r.says ["missing: none", "  story.Story.func1  story.ts:3\n", "client.Client.getApp, what must I edit with a new signature: 3 users"]; r.silent "ui."
    -- Here the whole test file is around the function. The code that it tests does not lead to what the file uses.
    p.case "a function without a name at the top of a file" do
      let q ← c.project "top" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("a.ts", "export interface Api { less(): boolean }\nexport function run(api: Api) { return api.less() }\n"),
        ("reg.ts", "export function secret() { return 1 }\nexport const start = secret()\n"),
        ("a.spec.ts", "import { run } from \"./a\";\nimport { start } from \"./reg\";\nrun({ less: () => true })\nif (start) run({ less() { return false } })\n")]
      (← q.run ["ask", "a.run", "--to", "reg.secret"]).says ["? no"]
      let j ← q.answer 0 ["ask", "a.run"]; reaches j "code:a.spec.func1"; reaches j "code:a.spec.func2"; noReach j "reg.start"
    -- What such a function calls is found through the place that it is in, also if it takes that from the code around it.
    p.case "what a function without a name calls" do
      let q ← c.project "slots" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"target\": \"es2022\", \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("v.ts", slotTypes ++ String.join ((slots ++ around).mapIdx fun i (_, code) => ("interface S# { m#(): void }\nexport const s# = {} as { i: S# };
export function to#() {}\nexport function not#() {}\nexport function call#() { s#.i.m#(); }\n" ++ code ++ "\n").replace "#" s!"{i}"))]
      -- Some of these are open for another reason, and the link is there all the same.
      let reached (args : List String) : CheckM Lean.Json := do IO.ofExcept (Lean.Json.parse (← q.run (args ++ ["--json"])).out)
      for ((says, _), i) in (slots ++ around).zipIdx do
        group says do
          let j ← reached ["ask", s!"v.call{i}"]
          reaches j s!"code:v.to{i}"
          if i < slots.length then expect "complete" (← flag j "complete") j.compress; noReach j s!"v.not{i}"
          reaches (← reached ["ask", s!"v.to{i}", "--back"]) s!"code:v.call{i}"
    for (says, list, only) in [("a function that only calls its parameter", onlyCalls, true), ("a function that keeps its parameter", keeps, false)] do p.case says do
      let q ← c.project s!"calls{only}" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"target\": \"es2022\", \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("v.ts", String.join (list.mapIdx fun i (_, code) => ("export function to#() {}\nexport function not#() {}\n" ++ code ++
          "\nexport function one#() { run#(to#); }\nexport function two#() { run#(() => not#()); }\n").replace "#" s!"{i}"))]
      for ((says, _), i) in list.zipIdx do
        group says do
          let whole (args : List String) : CheckM Lean.Json := do IO.ofExcept (Lean.Json.parse (← q.run (args ++ ["--json"])).out)
          -- Who asks for the function itself gets all that anybody hands over.
          let j ← whole ["ask", s!"v.run{i}"]; reaches j s!"code:v.to{i}"; reaches j s!"code:v.not{i}"
          reaches (← whole ["ask", s!"v.one{i}"]) s!"code:v.to{i}"; reaches (← whole ["ask", s!"v.two{i}"]) s!"code:v.not{i}"
          let j ← whole ["ask", s!"v.to{i}", "--back"]; reaches j s!"code:v.one{i}"; reaches j s!"code:v.run{i}"
          if only then
            noReach (← q.answer 0 ["ask", s!"v.one{i}"]) s!"v.not{i}"
            (← q.run ["ask", s!"v.one{i}", "--to", s!"v.not{i}"]).says ["? no"]
            noReach (← q.answer 0 ["ask", s!"v.not{i}", "--back"]) s!"v.one{i}"
            let j ← q.answer 0 ["uses", s!"v.one{i}"]
            expectEq "nobody uses the caller" (← (← items j "uses").mapM (text · "name")) []
    -- A list calls it, so nobody can say what it gets.
    p.case "a function that calls its parameter and is a value itself" do
      let q ← c.project "taken" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("v.ts", "export function run(f: () => void) { f(); }
export function a() {}
export function one() { run(a); }
export const all = [run];
export interface I { m(f: () => void): void }
export class C implements I { m(f: () => void) { f(); } }
export function b() {}
export function byInterface(i: I) { i.m(b); }\n")]
      openFor (← q.answer 3 ["ask", "v.run"]) "v.ts:1 has the parameter f, and nobody knows all that its function gets"
      reaches (← q.answer 3 ["ask", "v.one"]) "code:v.a"
      -- What the interface gets, the code behind it gets.
      reaches (← q.answer 0 ["ask", "C.m"]) "code:v.b"
      reaches (← q.answer 0 ["ask", "v.byInterface"]) "code:v.b"
    p.case "a method that replaces the one of its base class" do
      let q ← c.project "override" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("a.ts", "export function secret() { return 1 }
export class Base { cmp() { return secret() } }
export class Own extends Base { override cmp() { return 2 } }
export class Low extends Own { override cmp() { return 3 } }
export class Sup extends Base { override cmp() { return super.cmp() } }
export function viaBase(b: Base) { return b.cmp() }
export function viaOwn(o: Own) { return o.cmp() }
export abstract class Shape { abstract area(): number }
export class Box extends Shape { area() { return 4 } }
export function viaShape(s: Shape) { return s.area() }\n"),
        ("mixed.ts", "import { Base, Own } from \"./a\";
export function start() { return [new Base()].map((o: Own) => o.cmp()) }
export class Field extends Base { override cmp() { return 5 } }
export function own() { return new Field().cmp() }
export function put() { return 6 }
export function fill(b: Base) { b.cmp = put }
export const kept = { f: (o: Own) => o.cmp };\n")]
      for n in ["Own.cmp", "Low.cmp", "Field.cmp", "mixed.own"] do (← q.run ["ask", n, "--to", "a.secret"]).says ["? no"]
      -- To the type checker a `Base` can stand where an `Own` is asked for, so who calls an `Own` can come to `Base.cmp`.
      for n in ["Sup.cmp", "a.viaBase", "a.viaOwn", "mixed.start"] do (← q.run ["ask", n, "--to", "a.secret"]).says ["? yes"]
      let j ← q.answer 0 ["ask", "a.viaBase"]
      for n in ["a.Base", "a.Own", "a.Low", "a.Sup"] do reaches j s!"code:{n}.cmp"
      reaches (← q.answer 0 ["ask", "mixed.own"]) "code:mixed.put"
      reaches (← q.answer 0 ["ask", "a.viaShape"]) "code:a.Box.area"
      -- All of them have to change with one signature.
      let j ← q.answer 0 ["uses", "Own.cmp"]
      expect "the base method has the same signature" ((← (← items j "same_signature").mapM (text · "name")).contains "a.Base.cmp") j.compress
    p.case "a list as arguments" do
      let q ← c.project "rest" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"target\": \"es2022\" } }\n"),
        ("a.ts", "export function join(...parts: string[]) { return parts.join('/') }
export function caller(n: string) { return join('a', ...n.split('/').map(encodeURIComponent)) }
export function pairs(n: [string, number][]) { return Math.max(...n.map((x) => x[1])) + join(...n[0]!.map(String)) }\n"),
        ("b.ts", "export function runAll(...fs: (() => void)[]) { for (const f of fs) f() }
export function runTwo(f: () => void, g: () => void) { f(); g() }
export function runAny(...fs: unknown[]) { (fs[0] as () => void)() }
export function a() {}\nexport function b() {}\nexport function c() {}\nexport function d() {}
export function list() { return [a] }
export function giveAll() { runAll(...list()) }
export function giveTwo() { const two = [b, b] as const; runTwo(...two) }
export function giveAny() { const l: unknown[] = [c]; runAny(...l) }
export function e() {}\nexport function goesOn(...l: [() => void]) { runAll(...l) }\nexport function giveOn() { goesOn(e) }
export function giveSet() { runAll(...new Set([d])) }\n")]
      let r ← q.run ["ask", "a.join", "--direct", "--in", "a.ts"]; r.says ["what does it use in a.ts: nothing\n"]; r.silent "caller"
      (← q.run ["ask", "a.join", "--to", "a.caller"]).silent "? yes"
      let j ← IO.ofExcept (Lean.Json.parse (← q.run ["uses", "b.e", "--json"]).out)
      expect "the function that calls it in the end counts too" ((← (← items j "same_signature").mapM (text · "name")).contains "b.runAll") j.compress
      -- Functions that are handed over like this are still found.
      for (f, n) in [("runAll", "a"), ("runTwo", "b"), ("runAny", "c"), ("runAll", "d")] do
        reaches (← IO.ofExcept (Lean.Json.parse (← q.run ["ask", s!"b.{f}", "--json"]).out)) s!"code:b.{n}"
    p.case "a call that the language makes" do
      let q ← c.project "language" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"target\": \"es2022\", \"lib\": [\"esnext\"], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("v.ts", String.join (language.mapIdx fun i (_, code) => ("export function to#() {}\n" ++ code ++ "\n").replace "#" s!"{i}") ++
          "export function data() { const o = { next: 'a', toString: undefined }; return [o].length }
export function plain() { for (const x of [1, 2]) void `${x}` }\n")]
      for ((says, _), i) in language.zipIdx do
        group says do
          reaches (← q.answer 0 ["ask", s!"v.call{i}"]) s!"code:v.to{i}"
          reaches (← q.answer 0 ["ask", s!"v.to{i}", "--back"]) s!"code:v.call{i}"
      -- A list of numbers has nothing of the repository, and a field is no method.
      for n in ["plain", "data"] do (← q.run ["ask", s!"v.{n}"]).says ["missing: none", "what does it reach: nothing"]
      -- Of `unknown` nobody knows it.
      q.append "v.ts" "export function any(x: unknown) { return `${x}` }\n"
      openFor (← q.answer 3 ["ask", "v.any"]) "makes a text of x, and nobody knows what that is"
      discard <| q.answer 0 ["ask", "v.call0"]
    p.case "a function that gets somewhere in another way" do
      let tsconfig := "{ \"compilerOptions\": { \"strict\": true, \"noImplicitAny\": false, \"skipLibCheck\": true, \"types\": [], \"target\": \"es2022\", \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"jsx\": \"preserve\" } }\n"
      let q ← c.project "ways" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", tsconfig),
        ("v.ts", String.join (otherWays.mapIdx fun i (_, code) => ("export function to#() {}\n" ++ code ++ "\n").replace "#" s!"{i}"))]
      for ((says, _), i) in otherWays.zipIdx do
        group says do
          reaches (← q.answer 0 ["ask", s!"v.call{i}"]) s!"code:v.to{i}"
          reaches (← q.answer 0 ["ask", s!"v.to{i}", "--back"]) s!"code:v.call{i}"
      let q ← c.project "jsx" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", tsconfig),
        ("jsx.d.ts", "declare namespace JSX { interface Element {} interface ElementChildrenAttribute { children: {} } }\n"),
        ("v.tsx", "type P = { children: () => void };
export function View(p: P) { p.children(); return null! as JSX.Element }
export function Plain(p: { children: () => void }) { p.children(); return null! as JSX.Element }
export function a() {}\nexport function b() {}
export const one = () => <View>{a}</View>;
export const two = () => <Plain>{() => b()}</Plain>;\n")]
      reaches (← q.answer 0 ["ask", "v.View"]) "code:v.a"; reaches (← q.answer 0 ["ask", "v.Plain"]) "code:v.b"
      let q ← c.project "call" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", tsconfig),
        ("v.ts", "let g = () => {};\nfunction f(a: () => void) { g = a }\nexport function to() {}\nexport function set() { f.call(null, to) }\nexport function call() { g() }\n")]
      reaches (← q.answer 3 ["ask", "v.call"]) "code:v.to"
      -- What only runs under a computed name or behind `unknown` is a hole.
      let q ← c.project "open" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", tsconfig),
        ("v.ts", "export interface Named { name: string }
export function key(o: Named, k: string) { return o[k]() }
export function read(o: Named, k: string) { return o[k] }
export function cast(o: { [k: string]: unknown }) { return (o.f as () => void)() }
export function each(all: Set<unknown>) { all.forEach((x) => (x as () => void)()) }
export function to() {}\nexport const kept = [to];\n")]
      openFor (← q.answer 3 ["ask", "v.key"]) "v.ts:2 takes a member whose name is computed: k"
      openFor (← q.answer 3 ["ask", "v.cast"]) "whose type says nothing"
      openFor (← q.answer 3 ["ask", "v.each"]) "whose type says nothing"
      openFor (← q.answer 3 ["ask", "v.to", "--back"]) "v.ts:2 takes a member whose name is computed: k"
      discard <| q.answer 0 ["ask", "v.read"]
      -- A value of which nobody knows the type, and that nobody calls here, is no hole.
      q.append "v.ts" "export function pass(x: unknown) { return [x] }\n"
      discard <| q.answer 0 ["ask", "v.pass"]
    p.case "what nobody can know about such a function" do
      let q ← c.project "unknown" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("v.ts", "export interface I { m(): void; n(): void }
export const s = {} as { i: I };
export function kept() {}
export function set(x: any, all: (() => void)[]) { all.push(kept); s.i = { m: () => x.kept(), n: () => { for (const f of all) f(); } }; }
export function callM() { s.i.m(); }
export function callN() { s.i.n(); }\n")]
      openFor (← q.answer 3 ["ask", "v.callM"]) "v.ts:4 calls kept of a value whose type is any"
      -- A list says what it has.
      reaches (← q.answer 0 ["ask", "v.callN"]) "code:v.kept"
      reaches (← q.answer 3 ["ask", "v.kept", "--back"]) "code:v.callN"

    -- `testdata/protobuf-ts` has what protobuf-ts 2.11.1 makes of one `.proto` file, as source (k.v1) and as declarations (k.v2), and what
    -- 1.0.13 makes of it (k.v0). The packages are small copies with the names only, so nothing is downloaded.
    let q ← c.copy "protobuf" (c.cli / "CliTest/testdata/protobuf-ts") fun q => do
      IO.FS.rename (q.dir / "packages") (q.dir / "node_modules")
      q.write "mitos.toml" "use = [\"grpc\"]\n\n[[link]]\nrel = \"serves\"\nfrom = \"server.Keys.Get\"\nto = \"k.v1.Keys/GetAPIKey\"\n"
      q.write "go.mod" "module x\n\ngo 1.24\n"
      q.write "server/server.go" "package server\n\ntype Keys struct{}\n\nfunc (Keys) Get() { load() }\n\nfunc load() {}\n"
    let app := "src/app.ts"
    let sends (op : String) : List String := ["uses", s!"operation:{op}"]
    let whoSends (op : String) : CheckM (List String) := do
      return (← (← items (← q.answer 0 (sends op)) "uses").mapM (text · "name")).eraseDups.mergeSort
    q.case "who calls an operation through a client of protobuf-ts" do
      for (op, client, users) in [
        -- By the class, and by a type that is made from its interface.
        ("k.v1.Keys/GetAPIKey", "keys/keys.client.KeysClient.getAPIKey", ["app.Page.open", "app.byClass"]),
        -- Server streaming, client streaming and both.
        ("k.v1.Keys/list_all_keys", "keys/keys.client.KeysClient.listAllKeys", ["app.byInterface"]),
        ("k.v1.Keys/Upload2_part", "keys/keys.client.KeysClient.upload2Part", ["app.upload"]),
        ("k.v1.Keys/Sync", "keys/keys.client.KeysClient.sync", ["app.Page.sync", "app.later"]),
        -- Names that the generator changes.
        ("k.v1.Keys/toString", "keys/keys.client.KeysClient.toString$", ["app.renamed"]),
        ("k.v1.Keys/Methods", "keys/keys.client.KeysClient.methods$", ["app.renamed"]),
        ("k.v1.Keys/delete", "keys/keys.client.KeysClient.delete", ["app.taken"]),
        ("k.v0.Keys/delete", "first/keys.KeysClient.delete", ["app.byVersionOne"]),
        ("k.v2.Keys/GetAPIKey", "made/keys.client.KeysClient.getAPIKey", ["app.byDeclaration"])] do
        expectEq op (← whoSends op) (s!"gen/{client}" :: users.map ("src/" ++ ·))
      step (← q.answer 0 ["ask", "server.load", "--back"]) "src/app.Page.open" "src/app.ts:23"
      reaches (← q.answer 0 ["ask", "app.Page.open"]) "operation:k.v1.Keys/GetAPIKey"
      -- The class is asked for as before. The double implements a type that is made from the interface.
      let j ← q.answer 0 ["uses", "gen/keys/keys.client.KeysClient.getAPIKey"]
      expectEq "who uses the method" (← (← items j "uses").mapM (text · "name")).eraseDups.mergeSort ["src/app.Page.open", "src/app.byClass", "src/app.setsDouble"]
      let j ← q.answer 0 ["uses", "gen/keys/keys.client.KeysClient.getAPIKey", "--signature"]
      -- The three generated classes have methods of one shape, so each fits the interfaces of the others.
      expectEq "with its signature" (← (← items j "uses").mapM (text · "name")).eraseDups.mergeSort ["src/app.Page.open", "src/app.byClass", "src/app.byDeclaration", "src/app.setsDouble"]
      expect "the double has the same signature" ((← (← items j "same_signature").mapM (text · "name")).contains "src/app.Double.getAPIKey") j.compress
    q.case "what a client of protobuf-ts can send without showing it" do
      let ask := sends "k.v1.Keys/Sync"
      for (says, code, why) in [
        ("a transport", "export function raw(m: any) { return transport.unary(m, {}, {}); }", "sends with unary of protobuf-ts, and it is not known for which operation"),
        ("the description of a service", "import { Keys as K } from \"../gen/keys/keys\";\nexport function all(f: (s: object) => void) { f(K); }", "hands on the description of k.v1.Keys"),
        ("the list of a client", "export function list(c: KeysClient) { return c.methods; }", "hands on the description of KeysClient"),
        ("a method whose name is computed", "export function any(c: IKeysClient, m: string) { return (c as any)[m]({}); }", "takes a member whose name is computed: m"),
        ("an interceptor", "import type { RpcInterceptor } from \"@protobuf-ts/runtime-rpc\";\nexport const other: RpcInterceptor = {};", "uses @protobuf-ts/runtime-rpc, and this client of gRPC is not read"),
        ("the whole package", "import * as rpc from \"@protobuf-ts/runtime-rpc\";\nexport const s = rpc.stackIntercept;", "uses @protobuf-ts/runtime-rpc, and this client of gRPC is not read")] do
        let old ← q.read app
        q.append app (code ++ "\n")
        group says do openFor (← q.answer 3 ask) why
        q.write app old
      -- Another service is not in the hands of who has this one.
      q.append app "import { Keys as K } from \"../gen/keys/keys\";\nexport const kept = [K, K.typeName];\n"
      discard <| q.answer 0 (sends "k.v2.Keys/Sync")
    q.case "a generated client that is not understood" do
      q.edit "gen/keys/keys.client.ts" "methods = Keys.methods;" "methods = [...Keys.methods];"
      expectEq "by the comments" (← whoSends "k.v1.Keys/Upload2_part") ["gen/keys/keys.client.KeysClient.upload2Part", "src/app.upload"]
      q.write "gen/keys/keys.client.ts" ((← q.read "gen/keys/keys.client.ts").replace "@generated from protobuf rpc" "from")
      openFor (← q.answer 3 (sends "k.v0.Keys/Sync")) "sends an operation whose name is not found"
      openFor (← q.answer 3 ["ask", "app.upload"]) "sends an operation whose name is not found"
    q.case "without the packages of protobuf-ts" do
      IO.FS.removeDirAll (q.dir / "node_modules")
      openFor (← q.answer 3 (sends "k.v1.Keys/Sync")) "uses @protobuf-ts/runtime-rpc, and this client of gRPC is not read"

    -- `sends` and `serves` of code that nobody knows count only where a client can be.
    p.case "a word that is no library" do
      let q ← c.project "word" [("mitos.toml", "use = [\"grpc\"]\n\n[[link]]\nrel = \"sends\"\nfrom = \"src/a.f\"\nto = \"p.S/M\"\nat = \"src/a.ts:3\"\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [] }, \"include\": [\"src\"] }\n"),
        ("src/a.ts", "import { m } from \"./gone\";\nexport const kinds = [\"GRPCRoute\"];\nexport function f(): void { m(); }\n"),
        ("docs/report.html", "<p>google.golang.org/grpc: a <script> tag was not escaped</p>\n")]
      let sends := ["ask", "p.S/M", "--back"]
      let r ← q.run sends; r.whole; r.says ["a.f"]
      q.write "docs/report.html" "<p>google.golang.org/grpc</p><script>send()</script>\n"
      let r ← q.run sends; r.opens "a page with a script"; r.says ["gone"]
      q.write "docs/report.html" "<p>nothing</p>\n"; q.write "package.json" "{ \"dependencies\": { \"nice-grpc\": \"2\" } }\n"
      let r ← q.run sends; r.opens "a package"; r.says ["gone"]

    -- Go has a folder `util` too. Nothing in TypeScript leads there, and each name of TypeScript stays open.
    p.case "a folder with Go and TypeScript" do
      let q ← c.project "both" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.24\n"),
        ("util/u.go", "package util\n\nfunc F() { G() }\n\nfunc G() {}\n"), ("web/embed.go", "package web\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" }, \"include\": [\"web\", \"util\"] }\n"),
        ("util/b.ts", "export function g(): void {}\nexport const kept = [g];\n"),
        ("web/top.ts", "export function t(): void {}\nexport const top = [t];\n"), ("web/src/low.ts", "export function l(): void {}\nexport const low = [l];\nexport function plain(): void {}\n"),
        ("web/a.ts", "import \"gone-package\";\nimport { inspect } from \"util\";\ninspect(1);\nexport function f(x: any, k: string): void { x[k](); }\n")]
      let back (n : String) := q.run ["ask", n, "--back"]
      let r ← back "util.G"; r.whole "Go"; r.says ["util.F"]
      for n in ["util/b.g", "web/top.t", "web/src/low.l", "util.inspect"] do
        let r ← back n; r.opens n; r.says ["web/a.ts:4"]
      -- What stands at the top of a module and is no value anywhere is no member of any object.
      (← back "web/src/low.plain").whole "a function that nobody has as a value"

    -- Each of these keys is one word, also next to a key with two of them.
    p.case "a key that is no identifier" do
      let q ← c.project "keys" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"types\": [] } }\n"),
        ("a.ts", "export class Store { get() { return 1; } put() { return 2; } rest() { return 4; } }\n" ++
          "export function one(x: any) { return x[\"KEY\"](); }\nexport function two(y: any, k: \"get\" | \"put\") { return y[k](); }\n")]
      for key in ["get put", "get or put"] do
        q.edit "a.ts" "KEY" key
        for n in ["Store.get", "Store.put"] do openFor (← q.answer 3 ["ask", n, "--back"]) "a.ts:3 takes k of a value whose type is any"
        discard <| q.answer 0 ["ask", "Store.rest", "--back"]
        q.edit "a.ts" key "KEY"

    p.case "no Node" do
      let bin := c.tmp / "bin"
      IO.FS.createDirAll bin
      for t in ["sh", "git", "env"] do
        discard <| must c.tmp "ln" #["-s", (← must c.tmp "which" #[t]).trimAscii.copy, (bin / t).toString]
      let r ← exec p.dir "env" (#[s!"PATH={bin}", p.mitos.toString] ++ opens.toArray)
      r.code? 1; r.says ["the reader ts failed: this needs `node`, and no program with that name was found"]; r.silent "nothing is named"
      -- A few files of JavaScript do not make a program in Go need Node, unless one of them can have a client.
      let q ← c.project "stray" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.24\n"), ("a.go", "package a\n\nfunc F() { G() }\n\nfunc G() {}\n"),
        ("static/app.js", "function show() {}\nshow();\n")]
      discard <| must bin "ln" #["-s", (← must c.tmp "which" #["go"]).trimAscii.copy, "go"]
      let ask (n : String) := exec q.dir "env" #[s!"PATH={bin}", q.mitos.toString, "ask", n, "--back"]
      let r ← ask "x.G"; r.whole; r.says ["basis: Go"]
      let r ← exec q.dir "env" #[s!"PATH={bin}", q.mitos.toString, "doctor"]; r.code? 0 "doctor"
      r.says ["`node` does not run here", "No other answer depends on it", "All of the Go code could be read"]
      let r ← ask "app.show"; r.code? 1; r.says ["it is not known if anything is named app.show", "this needs `node`"]
      -- One that sends an HTTP request opens the questions about HTTP, and no other.
      let row (op : String) := s!"[[link]]\nrel = \"serves\"\nfrom = \"x.F\"\nto = \"{op}\"\n"
      q.write "mitos.toml" ("use = [\"grpc\"]\n" ++ row "GET /users" ++ row "k.Keys/Get")
      let r ← ask "GET /users"; r.whole "no client"
      q.write "static/app.js" "function show() { fetch('/users') }\nshow();\n"
      let r ← ask "GET /users"; r.opens "a client of HTTP"; r.says ["the reader ts failed: this needs `node`"]
      let r ← ask "k.Keys/Get"; r.whole "gRPC has nothing to do with it"
      let r ← ask "x.G"; r.opens "what an HTTP operation leads to"
      q.write "static/app.js" "function show() {}\nshow();\n"
      q.write "docs/a.html" "<p>GRPC and grpc</p>\n"
      let r ← ask "x.G"; r.code? 0 "a page without a script"
      q.write "docs/a.html" "<p>grpc</p>\n<SCRIPT src=\"a.js\"></SCRIPT>\n"
      let r ← ask "x.G"; r.opens "a page with a script"
      q.write "docs/a.html" ""
      q.write "package.json" "{ \"dependencies\": { \"@connectrpc/connect\": \"2\" } }\n"
      let r ← ask "x.G"; r.opens; r.says ["this needs `node`"]

end CliTest.Suite
