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
      (← p.run opens).says ["COMPLETE", "operation shop.orders.v1.Orders/Get  web/src/page.ts:8", "=> server/orders.Server.Get"]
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
      r.silent "NO"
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
      -- What nobody follows opens the answer at both ends, and no others.
      openFor (← p.answer 3 ["ask", "value.loop"]) "web/src/value.ts:15 calls f, which was taken out of a list"
      openFor (← p.answer 3 ["ask", "value.listed", "--back"]) "web/src/value.ts:15 calls f, which was taken out of a list"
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
    -- `sends` and `serves` of code that nobody knows count only where a client can be.
    p.case "a word that is no library" do
      let q ← c.project "word" [("mitos.toml", "use = [\"grpc\"]\n\n[[link]]\nrel = \"sends\"\nfrom = \"src/a.f\"\nto = \"p.S/M\"\nat = \"src/a.ts:3\"\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [] }, \"include\": [\"src\"] }\n"),
        ("src/a.ts", "import { m } from \"./gone\";\nexport const kinds = [\"GRPCRoute\"];\nexport function f(): void { m(); }\n"),
        ("docs/report.html", "<p>google.golang.org/grpc: a <script> tag was not escaped</p>\n")]
      let sends := ["ask", "p.S/M", "--back"]
      let r ← q.run sends; r.code? 0; r.says ["COMPLETE", "a.f"]
      q.write "docs/report.html" "<p>google.golang.org/grpc</p><script>send()</script>\n"
      let r ← q.run sends; r.code? 3 "a page with a script"; r.says ["OPEN", "gone"]
      q.write "docs/report.html" "<p>nothing</p>\n"; q.write "package.json" "{ \"dependencies\": { \"nice-grpc\": \"2\" } }\n"
      let r ← q.run sends; r.code? 3 "a package"; r.says ["OPEN", "gone"]

    -- Go has a folder `util` too. Nothing in TypeScript leads there, and each name of TypeScript stays open.
    p.case "a folder with Go and TypeScript" do
      let q ← c.project "both" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.24\n"),
        ("util/u.go", "package util\n\nfunc F() { G() }\n\nfunc G() {}\n"), ("web/embed.go", "package web\n"),
        ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" }, \"include\": [\"web\", \"util\"] }\n"),
        ("util/b.ts", "export function g(): void {}\nexport const kept = [g];\n"),
        ("web/top.ts", "export function t(): void {}\n"), ("web/src/low.ts", "export function l(): void {}\n"),
        ("web/a.ts", "import \"gone-package\";\nimport { inspect } from \"util\";\ninspect(1);\nexport function f(x: any, k: string): void { x[k](); }\n")]
      let back (n : String) := q.run ["ask", n, "--back"]
      let r ← back "util.G"; r.code? 0 "Go"; r.says ["COMPLETE", "util.F"]
      for n in ["util/b.g", "web/top.t", "web/src/low.l", "util.inspect"] do
        let r ← back n; r.code? 3 n; r.says ["OPEN", "web/a.ts:4"]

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
      let r ← ask "x.G"; r.code? 0; r.says ["COMPLETE, given Go"]
      let r ← exec q.dir "env" #[s!"PATH={bin}", q.mitos.toString, "doctor"]; r.code? 0 "doctor"
      r.says ["`node` does not run here", "No other answer depends on it", "All of the Go code could be read"]
      let r ← ask "app.show"; r.code? 1; r.says ["it is not known if anything is named app.show", "this needs `node`"]
      q.write "docs/a.html" "<p>GRPC and grpc</p>\n"
      let r ← ask "x.G"; r.code? 0 "a page without a script"
      q.write "docs/a.html" "<p>grpc</p>\n<SCRIPT src=\"a.js\"></SCRIPT>\n"
      let r ← ask "x.G"; r.code? 3 "a page with a script"
      q.write "docs/a.html" ""
      q.write "package.json" "{ \"dependencies\": { \"@connectrpc/connect\": \"2\" } }\n"
      let r ← ask "x.G"; r.code? 3; r.says ["OPEN", "this needs `node`"]

end CliTest.Suite
