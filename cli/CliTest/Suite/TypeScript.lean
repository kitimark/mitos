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
      step (← p.answer 0 ["ask", "Orders/Cancel"]) "web/src/server.cancel" "web/src/server.ts:3"
      p.edit "web/src/server.ts" "{ return r; }" "{ r.service(Orders, o); }"
      openFor (← p.answer 3 ["ask", "Orders/Get"]) "web/src/server.ts:6 serves operations that are not known"
    p.case "a client behind an interface" do
      p.write "web/src/api.ts" "import { ordersClient } from \"./client\";
export interface Api { get(r: { id: string }): Promise<{ title: string }> }
const api: Api = ordersClient(null!);
export const load = () => api.get({ id: \"1\" });\n"
      reaches (← p.answer 0 ["ask", "api.load"]) "operation:shop.orders.v1.Orders/Get"
      -- A class that gets the client sends what it calls. Who only hands the client on sends nothing.
      p.write "web/src/repo.ts" "import type { Transport } from \"@connectrpc/connect\";
import { ordersClient } from \"./client\";
interface Both { get(r: { id: string }): Promise<unknown>; cancel(r: { id: string }): Promise<unknown> }
class Repo { constructor(private api: Both) {} one() { return this.api.get({ id: \"1\" }); } }
export const made = (t: Transport) => new Repo(ordersClient(t));\n"
      let j ← p.answer 0 ["ask", "Repo.one"]; step j "web/src/repo.made.get" "web/src/repo.ts:4"; reaches j "operation:shop.orders.v1.Orders/Get"
      noReach (← p.answer 0 ["ask", "repo.made"]) "operation:"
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
      -- The value is `title`, and only code outside gives that. The object itself is found by what it is.
      reaches (← p.answer 0 heading) "code:web/src/page.OrderPage.open"
      -- It can only be something with this name.
      expectEq "another name is not touched" (← items (← key (← p.answer 0 ["ask", "clientFor", "--back"]) "missing") "opens").length 0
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
      let why (line name : String) := s!"web/src/keys.ts:{line} calls {name} of a value that nobody knows"
      let j ← p.answer 3 ["ask", "ListAPIKeys", "--back"]
      openFor j (why "3" "listApiKeys"); openFor j (why "5" "listApiKeys")
      openFor j "web/src/keys.ts:7 takes listApiKeys of a value that nobody knows"
      openFor (← p.answer 3 ["ask", "k.Keys/get_user", "--back"]) (why "4" "getUser")
      openFor (← p.answer 3 ["ask", "k.Keys/toString", "--back"]) (why "6" "toString$")
      openFor (← p.answer 3 ["ask", "keys.listKeys"]) (why "3" "listApiKeys")
      let r ← p.run ["ask", "keys.listKeys", "--to", "ListAPIKeys"]
      r.silent "? no,"; r.silent "? no\n"
      -- Another operation is not meant.
      discard <| p.answer 0 ["ask", "Orders/Get", "--back"]
    p.case "a page that spells an operation in another way" do
      p.append "mitos.toml" "[[link]]\nrel = \"serves\"\nfrom = \"server/store.Find\"\nto = \"k.Keys/ListAPIKeys\"\n"
      p.write "web/keys.vue" "<script>client.listApiKeys({})</script>\n"
      openFor (← p.answer 3 ["ask", "ListAPIKeys", "--back"]) "web/keys.vue:1 calls listApiKeys of a value that nobody knows"
    p.case "an import that is not there" do
      p.edit page "\nexport class" "import { heading } from \"./gone\";\n\nexport class"
      p.edit page returned "return heading(title);"
      openFor (← p.answer 3 heading) "web/src/page.ts:3 imports ./gone, which is not found"
    p.case "a client that is not read" do
      p.edit page "\nexport class" "import { createChannel } from \"nice-grpc\";\n\nexport class"
      openFor (← p.answer 3 opens) "web/src/page.ts:3 imports nice-grpc, which is not found"
    p.case "a page with a script" do
      p.write "web/old.vue" "<script>
import { createClient } from \"@connectrpc/connect\";
import { Orders } from \"./gen/orders/v1/orders_pb.js\";
import { ordersClient } from './src/client'; ordersClient();
export const drop = (transport, id) => createClient(Orders, transport).cancel({ id });
</script>\n"
      reaches (← p.answer 0 ["ask", "client.ordersClient", "--back"]) "code:web/old"
      reaches (← p.answer 0 ["ask", "Orders/Cancel", "--back"]) "code:web/old.drop"
      discard <| p.answer 0 ["ask", "Orders/Get", "--back"]
    p.case "a client and a server in JavaScript" do
      p.write "web/old.js" "const { createClient } = require('@connectrpc/connect');
const { Orders } = require('./gen/orders/v1/orders_pb');
exports.drop = (transport, id) => createClient(Orders, transport).cancel({ id });
exports.routes = (/** @type {import('@connectrpc/connect').ConnectRouter} */ r) => r.service(Orders, { get });
function get() { return {}; }\n"
      step (← p.answer 0 ["ask", "Orders/Cancel", "--back"]) "web/old.drop" "web/old.js:3"
      step (← p.answer 0 ["ask", "Orders/Get"]) "web/old.get" "web/old.js:4"
      -- Without the type, only the name of the member tells.
      p.edit "web/old.js" "/** @type {import('@connectrpc/connect').ConnectRouter} */ " ""
      openFor (← p.answer 3 ["ask", "Orders/Get"]) "web/old.js:4 calls service of a value that nobody knows, and that can register a service"
    p.case "a value without a type can be a router" do
      p.write "web/any.js" "exports.a = r => r.get('/a', list);
exports.b = r => r.use(check);
exports.c = r => r.route({ url: '/c', handler: third });
exports.d = s => s.on('request', all);
exports.e = m => m.get('/e');
function list() {}
function check() {}
function third() {}
function all() {}\n"
      for (n, line, word, what) in [("list", 1, "get", "a route"), ("check", 2, "use", "a route"), ("third", 3, "route", "a route"), ("all", 4, "on", "a server")] do
        openFor (← p.answer 3 ["ask", s!"web/any.{n}", "--back"]) s!"web/any.js:{line} calls {word} of a value that nobody knows, and that can register {what}"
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
      reaches (← p.answer 0 ["ask", "value.listed", "--back"]) "code:web/src/value.loop"
      -- Nothing here calls it, so who does can give it any function. That is a sentence of the answer, and not a list of each function here.
      let j ← p.answer 0 ["ask", "value.loose"]
      expect "who calls it can give it something" ((← items (← key j "missing") "unless").length > 0) j.compress
      discard <| p.answer 0 ["ask", "OrderPage.heading", "--back"]
    p.case "the calls that an extension asks for" do
      p.write "web/src/track.ts" "export function send(topic: string, by: unknown, more?: unknown) {}\n"
      p.edit page "\nexport class" "import * as track from \"./track\";\nconst topic = \"seen\";\nexport function look() { track.send(topic, look, 1 + 1); }\n\nexport class"
      let rs := Cli.readers.filter (·.name == "ts")
      let found ← Cli.readCore rs p.dir.toString (← Cli.files p.dir.toString) ["track.send"] false false
      let calls := (found.flatMap (·.2.calls)).map (·.compress)
      -- The same form as from Go. The last argument is known only when the program runs.
      expectEq "one call, with what its arguments are" calls [(← IO.ofExcept (Lean.Json.parse ("{\"unit\":\"web/src/page.ts\",\"call\":true,\"from\":\"web/src/page.look\"," ++
        "\"to\":\"web/src/track.send\",\"path\":\"web/src/page.ts\",\"line\":5,\"args\":[{\"text\":\"seen\"},{\"name\":\"web/src/page.look\"},{}]}"))).compress]
    p.case "doctor and setup" do
      p.write "web/old.js" "export function old() {}\n"
      p.edit page returned "return eval(title);"
      let r ← p.run ["doctor"]; r.code? 0
      r.says ["3 files of TypeScript and 1 file of JavaScript, ", "This TypeScript and JavaScript code could not be read", "web/src/page.ts:18 runs a text with eval"]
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
      let users (n : String) (more : List String := []) (code : UInt32 := 0) : CheckM (List String) := do return (← (← items (← q.answer code (["uses", n] ++ more)) "uses").mapM (text · "name")).eraseDups.mergeSort
      -- `{ getApp: () => 3 }` where an `IClient` is asked for is a place.
      expectEq "who uses it" (← users "Client.getApp") ["client.realCaller", "story.Story", "story.run"]
      expectEq "who uses a function that is put next to one without a name" (← users "ui.Button") ["ui.Other", "ui.Page", "ui.show"]
      expectEq "and what needs its signature" (← users "ui.Button" ["--signature"]) ["story.run", "ui.Other", "ui.Page", "ui.show"]
      let r ← q.run ["uses", "Client.getApp", "--signature"]
      -- The line of `story.Story` has the function without a name that it puts there.
      r.says ["missing: none", "    story.Story  story.ts:3 ", "client.Client.getApp (client.ts:2), what must I edit with a new signature: 3 users"]; r.silent "ui."
    -- A use belongs to the nearest function with a name, and the one around it still shows what is inside of it.
    p.case "a function inside of a function" do
      let q ← c.project "nested" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"target\": \"es2022\", \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("a.ts", "function leaf() { return 1 }
export function make() {
  function inner() { return leaf() + other() }
  function other() { return 2 }
  const help = (x: number) => x + leaf()
  function deep() {
    return [1].map(x => {
      function low() { return leaf() }
      return low() + help(x)
    })
  }
  class K { m() { return leaf() } }
  return { inner, deep, k: new K().m() }
}
export const o = [1].map(x => leaf() + make().deep().length)
export const { a, b } = ((f: () => number) => ({ a: f(), b: 2 }))(() => leaf())
export const list = [1].concat([2].map(() => leaf()))
export function rec() { [1].forEach(() => rec()); function q() { rec() } q() }\n")]
      let names (ws : List String) : CheckM (List String) := do return (← (← items (← q.answer 0 ws) "uses").mapM (text · "name")).eraseDups.mergeSort
      let direct (n : String) := names ["ask", n, "--direct"]
      expectEq "what an inner one uses" (← direct "a.make.inner@3:3") ["a.leaf", "a.make.other@4:3"]
      expectEq "what is in a function without a name is used by the one around it" (← direct "a.make.deep@6:3") ["a.leaf", "a.make.help@5:16", "a.make.low@8:7"]
      expectEq "the one without a name can be asked for" (← direct "a.make.func@7:20") ["a.leaf", "a.make.help@5:16", "a.make.low@8:7"]
      expectEq "the method of a class inside of a function" (← direct "a.make.K@12:3.m") ["a.leaf"]
      let all ← direct "a.make"
      for n in ["a.leaf", "a.make.other@4:3", "a.make.help@5:16", "a.make.low@8:7"] do expect s!"the outer one has {n}" (all.contains n) s!"{all}"
      expectEq "a value with a function in it" (← direct "a.o") ["a.leaf", "a.make"]
      expectEq "who uses it" (← names ["uses", "a.leaf"]) ["a.a", "a.b", "a.list", "a.make.K@12:3.m", "a.make.help@5:16", "a.make.inner@3:3", "a.make.low@8:7", "a.o"]
      expectEq "who uses an inner one" (← names ["uses", "a.make.other@4:3"]) ["a.make.inner@3:3"]
      expectEq "a function in a variable has the name of the variable" (← names ["uses", "help"]) ["a.make.deep@6:3"]
      let r ← q.run ["uses", "a.rec"]; r.says ["who uses it: nobody", "It also uses itself: a.ts: 18"]
    -- Here the whole test file is around the function. The code that it tests does not lead to what the file uses.
    p.case "a function without a name at the top of a file" do
      let q ← c.project "top" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("a.ts", "export interface Api { less(): boolean }\nexport function run(api: Api) { return api.less() }\n"),
        ("reg.ts", "export function secret() { return 1 }\nexport const start = secret()\n"),
        ("a.spec.ts", "import { run } from \"./a\";\nimport { start } from \"./reg\";\nrun({ less: () => true })\nif (start) run({ less() { return false } })\n")]
      (← q.run ["ask", "a.run", "--to", "reg.secret"]).says ["? no"]
      -- A walk from code that is no test leaves tests out, as in Go, and says so. One that starts in a test has them.
      let j ← q.answer 0 ["ask", "a.run"]; noReach j "a.spec"; noReach j "reg.start"
      let given ← texts j "given"; expect "it says that tests are left out" (given == ["TypeScript's type checker (without tests)"]) s!"{given}"
      let j ← q.answer 0 ["ask", "a.spec"]; reaches j "code:a.run"; reaches j "code:a.spec.func@3:13"; reaches j "code:a.spec.less@4:18"
      let given ← texts j "given"; expect "and that they are there" (given == ["TypeScript's type checker (with tests)"]) s!"{given}"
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
      reaches (← q.answer 0 ["ask", "v.run"]) "code:v.a"
      reaches (← q.answer 0 ["ask", "v.one"]) "code:v.a"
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
      -- `goesOn` hands it on in a list, and `runAll` calls what is in there.
      let j ← IO.ofExcept (Lean.Json.parse (← q.run ["uses", "b.e", "--signature", "--json"]).out)
      expect "the function that calls it in the end has to change too" ((← (← items j "uses").mapM (text · "name")).contains "b.runAll") j.compress
      -- Functions that are handed over like this are still found.
      for (f, n) in [("runAll", "a"), ("runTwo", "b"), ("runAny", "c"), ("runAll", "d")] do
        reaches (← IO.ofExcept (Lean.Json.parse (← q.run ["ask", s!"b.{f}", "--json"]).out)) s!"code:b.{n}"
    p.case "a call that the language makes" do
      let q ← c.project "language" [("mitos.toml", "use = [\"grpc\"]\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"target\": \"es2022\", \"lib\": [\"esnext\"], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("v.ts", "export function data() { const o = { next: 'a', toString: undefined }; return [o].length }
export function plain() { for (const x of [1, 2]) void `${x}` }\n")]
      -- A list of numbers has nothing of the repository, and a field is no method.
      for n in ["plain", "data"] do (← q.run ["ask", s!"v.{n}"]).says ["missing: none", "what does it reach: nothing"]
      -- Of `unknown` nobody knows it.
      q.append "v.ts" "export function any(x: unknown) { return `${x}` }\n"
      openFor (← q.answer 0 ["ask", "v.any"]) "v.ts:3 calls a function that code outside of the project gives"
    p.case "a function that gets somewhere in another way" do
      let tsconfig := "{ \"compilerOptions\": { \"strict\": true, \"noImplicitAny\": false, \"skipLibCheck\": true, \"types\": [], \"target\": \"es2022\", \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"jsx\": \"preserve\" } }\n"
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
      reaches (← q.answer 0 ["ask", "v.call"]) "code:v.to"
      -- What only runs under a computed name or behind `unknown` can be each function that somebody outside can give it.
      let q ← c.project "open" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", tsconfig),
        ("v.ts", "export interface Named { name: string }
export function key(o: Named, k: string) { return o[k]() }
export function read(o: Named, k: string) { return o[k] }
export function cast(o: { [k: string]: unknown }) { return (o.f as () => void)() }
export function each(all: Set<unknown>) { all.forEach((x) => (x as () => void)()) }
export function to() {}\nexport const kept = [to];\n")]
      openFor (← q.answer 0 ["ask", "v.key"]) "v.ts:2 calls a function that code outside of the project gives"
      openFor (← q.answer 0 ["ask", "v.cast"]) "v.ts:4 calls a function that code outside of the project gives"
      openFor (← q.answer 0 ["ask", "v.each"]) "v.ts:5 calls a function that code outside of the project gives"
      openFor (← q.answer 0 ["ask", "v.to", "--back"]) "v.ts:2 calls a function that code outside of the project gives"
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
      openFor (← q.answer 0 ["ask", "v.callM"]) "v.ts:4 calls a function that code outside of the project gives"
      -- A list says what it has.
      reaches (← q.answer 0 ["ask", "v.callN"]) "code:v.kept"
      reaches (← q.answer 0 ["ask", "v.kept", "--back"]) "code:v.callN"

    p.case "what fetch gives" do
      let f ← c.project "fetched" [("mitos.toml", "use = [\"http\"]\n"), ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"target\": \"es2022\", \"lib\": [\"es2022\", \"dom\"] } }\n"),
        ("page.ts", "export async function show(id: string) { return (await fetch(`/api/users/${id}`)).json(); }
export async function plain() { const r = await fetch(\"/a\"); if (!r.ok) throw new Error(r.statusText); return r.text(); }
export async function names() { const r = await fetch(\"/b\"); const d = await r.json(); return d.items.filter((x: any) => keep(x)).map((x: any) => x.name); }
function keep(x: any) { return !!x; }
export function load() {}
export function parsed(t: string) { const d = JSON.parse(t); return d.list[0].name; }
export function given(x: any) { return x.get(\"a\")(); }\n")]
      for name in ["show", "plain", "parsed"] do f.case name do let r ← f.run ["ask", s!"page.{name}"]; r.code? 0; r.says ["missing: none\n"]
      -- A list without a type is a list all the same.
      f.case "names" do reaches (← f.answer 0 ["ask", "page.names"]) "code:page.keep"
      -- A page that asks opens no answer about another function. Only what `given` gets from outside can lead there.
      let r ← f.run ["ask", "page.load", "--back"]; r.code? 0; r.says ["missing: none in the code that was read"]; r.silent "json"
      -- What somebody outside gives can run what it has.
      let r ← f.run ["ask", "page.given"]; r.says ["unless code outside of the project gives a function"]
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
      -- Who has a client has its type, and the comment of each member says which operation it is. So nothing is open.
      -- Generated code is no user. It stands in a list of its own, and comes first here.
      let j ← q.answer 0 (sends op)
      return (← (← items j "through").mapM (text · "name")).eraseDups.mergeSort ++ (← (← items j "uses").mapM (text · "name")).eraseDups.mergeSort
    q.case "who calls an operation through a client of protobuf-ts" do
      for (op, client, users) in [
        -- By the class, and by a type that is made from its interface.
        ("k.v1.Keys/GetAPIKey", "keys/keys.client.KeysClient.getAPIKey", ["app.Page.open", "app.byClass"]),
        -- Server streaming, client streaming and both.
        ("k.v1.Keys/list_all_keys", "keys/keys.client.KeysClient.listAllKeys", ["app.byInterface"]),
        ("k.v1.Keys/Upload2_part", "keys/keys.client.KeysClient.upload2Part", ["app.upload"]),
        ("k.v1.Keys/Sync", "keys/keys.client.KeysClient.sync", ["app.Page.sync", "app.later.func@27:48"]),
        -- Names that the generator changes.
        ("k.v1.Keys/toString", "keys/keys.client.KeysClient.toString$", ["app.renamed"]),
        ("k.v1.Keys/Methods", "keys/keys.client.KeysClient.methods$", ["app.renamed"]),
        ("k.v1.Keys/delete", "keys/keys.client.KeysClient.delete", ["app.taken"]),
        ("k.v0.Keys/delete", "first/keys.KeysClient.delete", ["app.byVersionOne"]),
        -- Only declared, so the class has no code that sends. Who calls it does, by the comment of the member.
        ("k.v2.Keys/GetAPIKey", "", ["app.byDeclaration"])] do
        expectEq op (← whoSends op) ((if client == "" then [] else [s!"gen/{client.replace ".KeysClient." ".IKeysClient."}", s!"gen/{client}"]) ++ users.map ("src/" ++ ·))
      step (← q.answer 0 ["ask", "server.load", "--back"]) "src/app.Page.open" "src/app.ts:23"
      reaches (← q.answer 0 ["ask", "app.Page.open"]) "operation:k.v1.Keys/GetAPIKey"
      -- The class is asked for as before. The double implements a type that is made from the interface.
      let j ← q.answer 3 ["uses", "gen/keys/keys.client.KeysClient.getAPIKey"]
      expectEq "who uses the method" (← (← items j "uses").mapM (text · "name")).eraseDups.mergeSort ["src/app.Page.open", "src/app.byClass", "src/app.setsDouble"]
      let j ← q.answer 3 ["uses", "gen/keys/keys.client.KeysClient.getAPIKey", "--signature"]
      -- `byDeclaration` takes the client of another version. Its method has the same shape, and no code gives this one there.
      expectEq "with its signature" (← (← items j "uses").mapM (text · "name")).eraseDups.mergeSort ["src/app.Page.open", "src/app.byClass", "src/app.setsDouble"]
      expect "the double has the same signature" ((← (← items j "same_signature").mapM (text · "name")).contains "src/app.Double.getAPIKey") j.compress
    q.case "what a client of protobuf-ts can send without showing it" do
      let ask := sends "k.v1.Keys/Sync"
      let old ← q.read app
      q.append app "export function raw(m: any) { return transport.unary(m, {}, {}); }\n"
      group "a transport" do openFor (← q.answer 3 ask) "sends, and it is not known for which operation"
      -- A computed name can be each member of the client, also behind a cast.
      q.write app (old ++ "export function any(c: IKeysClient, m: string) { return (c as any)[m]({}); }\n")
      group "a method whose name is computed" do expect "it can be each one" ((← whoSends "k.v1.Keys/Sync").contains "src/app.any") "src/app.any"
      -- Who only hands a description to code outside sends nothing here. What that code does with it is its own.
      for (says, code) in [
        ("the description of a service", "import { Keys as K } from \"../gen/keys/keys\";\nexport function all(f: (s: object) => void) { f(K); }"),
        ("the list of a client", "export function list(c: KeysClient) { return c.methods; }"),
        ("an interceptor", "import type { RpcInterceptor } from \"@protobuf-ts/runtime-rpc\";\nexport const other: RpcInterceptor = {};"),
        ("the whole package", "import * as rpc from \"@protobuf-ts/runtime-rpc\";\nexport const s = rpc.stackIntercept;")] do
        q.write app (old ++ code ++ "\n")
        group says do discard <| q.answer 0 ask
      q.write app old
    q.case "a generated client that is not understood" do
      q.edit "gen/keys/keys.client.ts" "methods = Keys.methods;" "methods = [...Keys.methods];"
      expectEq "by the comments" (← whoSends "k.v1.Keys/Upload2_part") ["gen/keys/keys.client.IKeysClient.upload2Part", "gen/keys/keys.client.KeysClient.upload2Part", "src/app.upload"]
      q.write "gen/keys/keys.client.ts" ((← q.read "gen/keys/keys.client.ts").replace "@generated from protobuf rpc" "from")
      -- Without the comments the list of the class still says which operations there are, and each method can be each of them.
      (← q.run ["ask", "gen/keys/keys.client.KeysClient.upload2Part", "--to", "operation:k.v1.Keys/Upload2_part"]).says ["? yes"]
    q.case "without the packages of protobuf-ts" do
      IO.FS.removeDirAll (q.dir / "node_modules")
      let j ← q.answer 3 (sends "k.v1.Keys/Sync"); openFor j "imports @protobuf-ts/runtime, which is not found. There is no node_modules, so install the packages first"
      expect "who calls it, by the comments" ((← (← items j "uses").mapM (text · "name")).contains "src/app.Page.sync") j.compress

    -- `sends` and `serves` of code that nobody knows count only where a client can be.
    p.case "a word that is no library" do
      let q ← c.project "word" [("mitos.toml", "use = [\"grpc\"]\n\n[[link]]\nrel = \"sends\"\nfrom = \"src/a.f\"\nto = \"p.S/M\"\nat = \"src/a.ts:3\"\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [] }, \"include\": [\"src\"] }\n"),
        ("src/a.ts", "import { m } from \"./gone\";\nexport const kinds = [\"GRPCRoute\"];\nexport function f(): void { m(); }\n"),
        ("docs/report.html", "<p>google.golang.org/grpc: a <script> tag was not escaped</p>\n")]
      let sends := ["ask", "p.S/M", "--back"]
      -- The page opens nothing. The file that is not there does, since it can have any code.
      let r ← q.run sends; r.opens "a file that is not there"; r.says ["a.f", "src/a.ts:1 imports ./gone, which is not found"]; r.silent "report.html"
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
        ("web/top.ts", "export function t(): void {}\n"), ("web/src/low.ts", "export function l(): void {}\n"),
        ("web/a.ts", "import \"gone-package\";\nimport { inspect } from \"util\";\ninspect(1);\nexport function f(x: any, k: string): void { x[k](); }\n")]
      let back (n : String) := q.run ["ask", n, "--back"]
      let r ← back "util.G"; r.whole "Go"; r.says ["util.F"]
      for n in ["util/b.g", "util.inspect"] do
        let r ← back n; r.opens n; r.says ["web/a.ts:4"]
      -- Nothing but code outside can have these, so the answer says what it rests on.
      for n in ["web/top.t", "web/src/low.l"] do
        let r ← back n; r.code? 0 n; r.says ["unless code outside of the project gives a function something else than what is given here, as at web/a.ts:4"]

    -- Each file has a function that nobody here calls. Code that is not here gets to the first ones through an export, and to the last ones in no way.
    p.case "what code outside gets to through an export" do
      let forms : List (String × String) := [
        ("fn", "export function f() { hit() }"),
        ("arrow", "export const f = () => hit()"),
        ("obj", "export const o = { m() { hit() } }"),
        ("obj_nested", "export const o = { a: { b: { m: () => hit() } } }"),
        ("cls", "export class C { m() { hit() } }"),
        ("cls_static", "export class C { static m() { hit() } }"),
        ("cls_field", "export class C { m = () => hit() }"),
        ("getter", "export class C { get m() { hit(); return 1 } }"),
        ("ret_inst", "class K { m() { hit() } }\nexport function make() { return new K() }"),
        ("ret_clos", "export function make() { return () => hit() }"),
        ("ret_obj", "export function make() { const o = { m() { hit() } }; return o }"),
        ("const_inst", "class K { m() { hit() } }\nexport const k = new K()"),
        ("list", "class K { m() { hit() } }\nexport const l = [new K()]"),
        ("map", "class K { m() { hit() } }\nexport const l = new Map([['a', new K()]])"),
        ("set_later", "class K { m() { hit() } }\nexport const l: any = {}\nl.x = new K()"),
        ("push_later", "class K { m() { hit() } }\nexport const l: any[] = []\nl.push(new K())"),
        ("field_inst", "class K { m() { hit() } }\nclass B { k = new K() }\nexport const b = new B()"),
        ("helper", "class K { m() { hit() } }\nfunction mk() { return new K() }\nexport const k = mk()"),
        ("helper2", "class K { m() { hit() } }\nconst id = <T>(x: T) => x\nexport const k = id(id(new K()))"),
        ("default_expr", "export default () => hit()"),
        ("default_obj", "export default { m() { hit() } }"),
        ("default_id", "function f() { hit() }\nexport default f"),
        ("as", "function f() { hit() }\nexport { f as g }"),
        ("async_", "class K { m() { hit() } }\nexport async function make() { return new K() }"),
        ("promise", "class K { m() { hit() } }\nexport const p = Promise.resolve(new K())"),
        ("ns", "export namespace N { export function f() { hit() } }"),
        ("assign", "export const o = {}\nObject.assign(o, { m: () => hit() })"),
        ("proto", "export class C {}\n;(C.prototype as any).m = () => hit()"),
        ("base", "class B { m() { hit() } }\nexport class C extends B {}"),
        ("mixin", "const mix = (B: any) => class extends B { m() { hit() } }\nexport const C = mix(Object)"),
        ("gen", "class K { m() { hit() } }\nexport function* g() { yield new K() }"),
        ("iter", "class L { *[Symbol.iterator]() { hit(); yield 1 } }\nexport const l = new L()"),
        ("param", "class K { m() { hit() } }\nexport function f(cb: (k: any) => void) { cb(new K()) }"),
        ("param_obj", "class K { m() { hit() } }\nexport function f(o: any) { o.k = new K() }"),
        ("let_later", "export let f: any\nexport function init() { f = () => hit() }"),
        ("destr", "const o = { m: () => hit() }\nexport const { m } = o"),
        ("spread", "const a = { m: () => hit() }\nexport const o = { ...a }"),
        ("cond", "class K { m() { hit() } }\nexport const k = Math.random() > 2 ? null : new K()"),
        ("ret_cls", "class K { m() { hit() } }\nexport const get = () => K"),
        ("static_inst", "class K { m() { hit() } }\nexport class C { static k = new K() }"),
        ("thrown", "class K { m() { hit() } }\nexport function f() { throw new K() }"),
        ("closure_state", "class K { m() { hit() } }\nconst all: K[] = [new K()]\nexport const first = () => all[0]"),
        ("new_fn_field", "function F(this: any) { this.m = () => hit() }\nexport const o = new (F as any)()"),
        ("tagged", "export const t = (s: any) => hit()"),
        ("enum_like", "export const E = Object.freeze({ a: () => hit() })"),
        ("get_obj", "export const o = { get m() { hit(); return 1 } }"),
        ("private_pub", "export class C { #p() { hit() }\n m() { this.#p() } }"),
        ("bind", "function f() { hit() }\nexport const g = f.bind(null)"),
        ("proxy_get", "export const p = new Proxy({}, { get() { hit(); return 1 } })"),
        ("proxy_ret", "export function make() { return new Proxy(() => 1, { apply() { hit() } }) }"),
        ("define_get", "export const o = Object.defineProperty({}, 'a', { get() { hit(); return 1 } })"),
        ("set_proto", "export const o = {}\nObject.setPrototypeOf(o, { m: () => hit() })")]
      let apart : List (String × String) := [
        ("dead_fn", "function f() { hit() }\nexport const x = 1"),
        ("dead_cls", "class K { m() { hit() } }\nexport const x = 1"),
        ("dead_inst", "class K { m() { hit() } }\nconst k = new K()\nexport const x = 1"),
        ("dead_method", "class T { then() { hit() } }\nfunction g() { return new T() }\ng()\nexport {}")]
      let make (name : String) (all : List (String × String)) := c.project name ([("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"target\": \"esnext\", \"lib\": [\"esnext\"], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n")] ++
        all.map fun (n, text) => (n ++ ".ts", "function hit() {}\n" ++ text ++ "\n"))
      let q ← make "exports" forms
      for (n, _) in forms do
        let r ← q.run ["ask", s!"{n}.hit", "--back"]; expect s!"{n}: it says that code outside can call it" (CliTest.has r.out "unless" || CliTest.has r.out "missing: can be") r.out
      -- In the same project with others a line for another file could stand there too.
      let q ← make "exports-none" apart
      for (n, _) in apart do (← q.run ["ask", s!"{n}.hit", "--back"]).says ["missing: none\n"]

    -- Files that nothing connects are solved apart, and only large ones, so each of these has enough steps.
    p.case "two programs in one repository" do
      let much := String.join ((List.range 1200).map fun i => s!"export const k{i} = same({i}, [{i}]);\n")
      let same := "function same(n: number, l: number[]) { return l.concat(n); }\n"
      let q ← c.project "two" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
        ("one/a.ts", "import { go } from \"./b\";\nexport function start() { go(hit); }\nfunction hit() {}\n" ++ same ++ much), ("one/b.ts", "export function go(f: () => void) { f(); }\n"),
        ("two/a.ts", "import { go } from \"./b\";\nexport function start() { go(hit); }\nfunction hit() {}\n" ++ same ++ much), ("two/b.ts", "export function go(f: () => void) { f(); }\n"),
        ("gives.ts", "(globalThis as any).hook = () => given();\nexport function given() {}\n" ++ same ++ much), ("takes.ts", "declare const hook: () => void;\nexport function take() { hook(); }\n")]
      let j ← q.answer 0 ["ask", "one/b.go"]; reaches j "code:one/a.hit"; noReach j "two/a.hit"
      let j ← q.answer 0 ["ask", "two/a.hit", "--back"]; reaches j "code:two/b.go"; reaches j "code:two/a.start"; noReach j "one/"
      -- A part of the global object connects two files.
      reaches (← q.run ["ask", "takes.take", "--json"] >>= fun r => IO.ofExcept (Lean.Json.parse r.out)) "code:gives.given"

    -- Each of these keys is one word, also next to a key with two of them.
    p.case "a key that is no identifier" do
      let q ← c.project "keys" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"types\": [] } }\n"),
        ("a.ts", "export class Store { get() { return 1; } put() { return 2; } rest() { return 4; } }\n" ++
          "export function one(x: any) { return x[\"KEY\"](); }\nexport function two(y: any, k: \"get\" | \"put\") { return y[k](); }\n")]
      for key in ["get put", "get or put"] do
        q.edit "a.ts" "KEY" key
        for n in ["Store.get", "Store.put"] do reaches (← q.answer 0 ["ask", n, "--back"]) "code:a.two"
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
