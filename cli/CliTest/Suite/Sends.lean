module

public import CliTest.Suite.Grpc

public section

/-! Which HTTP operation a function of TypeScript sends. The forms of code are cases of `eval/coverage/cases/ts/http-*`. -/

namespace CliTest.Suite
open Lean (Json)

private def webFiles : List (String × String) := [("package.json", "{\"type\": \"module\"}\n"), ("mitos.toml", "use = [\"grpc\"]\n"),
  ("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"nodenext\", \"noEmit\": true}}\n"),
  ("api.ts", "export function get(url: string, init?: RequestInit) { return fetch(\"/api\" + url, init); }
export const user = (id: string) => get(`/users/${id}`);
export const drop = () => get(\"/users\", { method: \"DELETE\" });
export const own = (name: string) => fetch(name);\n")]

def sends : Suite where
  name := "Sends"
  run c := do
    let h ← c.project "hono" [("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"skipLibCheck\": true, \"module\": \"nodenext\", \"target\": \"es2022\"}, \"include\": [\"*.ts\"]}\n"), ("package.json", "{\"name\": \"shop\", \"type\": \"module\"}\n"),
      (".gitignore", "node_modules/\n"), ("node_modules/hono/package.json", "{\"name\": \"hono\", \"type\": \"module\", \"version\": \"4.0.0\", \"types\": \"index.d.ts\"}\n"),
      ("node_modules/hono/index.d.ts", "type Next = () => Promise<void>;\ntype H = (c: any, next: Next) => unknown;\nexport declare class Hono {\n  get(path: string, ...h: H[]): this;\n  on(m: string[], p: string[], ...h: H[]): this;\n" ++
        "  use(path: string, ...h: H[]): this; use(h: H): this;\n  route(path: string, app: Hono): this;\n  basePath(path: string): Hono;\n}\n"),
      ("serve.ts", "import { Hono } from \"hono\";\nfunction a() {}\nfunction b() {}\nfunction d() {}\nfunction all(_c: unknown, next: () => Promise<void>) { return next(); }\nfunction admin() {}\n" ++
        "const app = new Hono();\napp.use(all);\napp.use(\"/admin/*\", admin);\nconst sub = new Hono();\nsub.get(\"/\", a).get(\"/:id\", b);\napp.route(\"/p\", sub);\n" ++
        "const based = new Hono().basePath(\"/v1\");\nbased.on([\"PUT\"], [\"/x\", \"/y\"], d);\napp.route(\"/api\", based);\nexport default app;\n")]
    -- `Ir/Rows/programs/web-js` has the real library and runs it.
    h.case "the routes of hono" do
      for (op, own) in [("GET /p", "a"), ("GET /p/{}", "b"), ("PUT /api/v1/x", "d"), ("PUT /api/v1/y", "d")] do
        let j ← h.answer 0 ["ask", op]; reaches j s!"code:serve.{own}"; reaches j "code:serve.all"; noReach j "code:serve.admin"
        for f in ["a", "b", "d"] do if f != own then noReach j s!"code:serve.{f}\""
      reaches (← h.answer 0 ["ask", "* /admin/{**}"]) "code:serve.admin"
      let r ← h.run ["ask", "PUT /v1/x"]; r.code? 1
    let p ← c.project "web" webFiles
    p.case "the caller that makes the address known sends it" do
      let j ← p.answer 0 ["ask", "api.user"]
      reaches j "operation:GET /api/users/{}"; noReach j "DELETE"
    p.case "a question about the function between them has what each caller sends" do
      let j ← p.answer 0 ["ask", "api.get"]
      reaches j "operation:GET /api/users/{}"; reaches j "operation:DELETE /api/users"
    p.case "a default export is called through its file" do
      p.write "gone.ts" "export default function del(url: string) { return fetch(url, { method: \"DELETE\" }); }\n"
      p.write "late.ts" "export const late = () => import(\"./gone.js\").then((m) => m.default(\"/late\"));\n"
      reaches (← p.answer 0 ["ask", "late.late"]) "operation:DELETE /late"
    p.case "an address that is not known is a place, and only for the methods that it can have" do
      openFor (← p.answer 3 ["ask", "GET /api/users/{}", "--back"]) "api.ts:4 sends an HTTP request whose operation is not known"
      reaches (← p.answer 0 ["ask", "DELETE /api/users", "--back"]) "code:api.drop"
    p.case "a page calls a function that sends for its callers" do
      let users := ["ask", "DELETE /api/users", "--back"]
      discard <| p.answer 0 users
      p.write "list.vue" "<script>import { get } from './api'; export default { mounted() { get('/items') } }</script>\n"
      noReach (← p.answer 0 users) "code:list.default.mounted"
      let items ← p.answer 3 ["ask", "GET /api/items", "--back"]
      reaches items "code:list.default.mounted"; openFor items "api.ts:4 sends an HTTP request whose operation is not known"
    p.case "a server that is not read" do
      p.append "mitos.toml" "[[link]]\nrel = \"serves\"\nfrom = \"api.own\"\nto = \"k.Keys/Get\"\n"
      p.write "server.ts" "import Koa from \"koa\";\nexport const app = new Koa();\n"
      openFor (← p.answer 3 ["ask", "DELETE /api/users"]) "server.ts:2 has koa, and what it serves is not read"
      discard <| p.answer 0 ["ask", "k.Keys/Get", "--back"]
      p.write "server.ts" "import http from \"node:http\";\nexport const agent = new http.Agent();\n"
      discard <| p.answer 0 ["ask", "DELETE /api/users"]
    p.case "a hole of HTTP opens no answer about gRPC" do
      p.append "mitos.toml" "[[link]]\nrel = \"sends\"\nfrom = \"api.drop\"\nto = \"k.Keys/Get\"\n"
      expectEq "no reason is about HTTP" ((← texts (← p.answer 0 ["ask", "k.Keys/Get", "--back"]) "open_because").filter fun w => has w "HTTP") []
      openFor (← p.answer 3 ["ask", "api.own"]) "whose operation is not known"
    p.case "a method of a client whose name is computed" do
      p.write "node_modules/axios/index.d.ts" "export interface Axios { getUri(): string; get(url: string): Promise<any>; post(url: string): Promise<any> }\ndeclare const axios: Axios;\nexport default axios;\n"
      p.write "node_modules/axios/package.json" "{\"name\": \"axios\", \"type\": \"module\", \"types\": \"index.d.ts\"}\n"
      p.write "verb.ts" "import axios from \"axios\";\nexport const verb = (m: \"get\" | \"post\") => axios[m](\"/x\");\n"
      openFor (← p.answer 3 ["ask", "verb.verb"]) "verb.ts:2 sends an HTTP request whose operation is not known"
    -- A project without gRPC. What runs has no name in the code, or is in a file that is not here.
    let q ← c.project "none" [("package.json", "{\"type\": \"module\"}\n"), ("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"nodenext\", \"noEmit\": true}}\n"),
      ("api.ts", "export function load() { return fetch(\"/a\"); }\n"), ("page.ts", "export function Page() { return 1; }\n")]
    let both (what why : String) (files : List (String × String)) : CheckM Unit := q.case what do
      for (f, text) in files do q.write f text
      openFor (← q.answer 3 ["ask", "GET /a", "--back"]) why
      openFor (← q.answer 3 ["ask", "page.Page"]) why
      for (f, _) in files do q.remove f
    q.case "nothing is missing" do
      discard <| q.answer 0 ["ask", "GET /a", "--back"]; discard <| q.answer 0 ["ask", "page.Page"]
    q.case "what is only sent if a text is empty is a hole to that operation, and to no other one" do
      q.write "named.ts" "export const named = (name: string) => fetch(name ? `/named/${name}` : \"/all\");\nexport const never = (k: \"a\" | \"b\") => fetch(k ? `/never/${k}` : \"/none\");\n"
      reaches (← q.answer 0 ["ask", "GET /named/{}", "--back"]) "code:named.named"
      q.write "all.ts" "export const all = () => fetch(\"/all\");\nexport const none = () => fetch(\"/none\");\n"
      let all ← q.answer 0 ["ask", "GET /all", "--back"]
      reaches all "code:all.all"; reaches all "code:named.named"
      let j ← q.answer 0 ["ask", "GET /none", "--back"]
      reaches j "code:all.none"
      q.remove "named.ts"; q.remove "all.ts"
    q.case "a package that is not installed is a hole where it gets an address, and nowhere else" do
      q.write "package.json" "{\"type\": \"module\", \"dependencies\": {\"gone\": \"1\"}}\n"
      q.write "page.ts" "import { run } from \"gone\";\nexport function Page() { return run(\"a\"); }\n"
      discard <| q.answer 0 ["ask", "GET /a", "--back"]
      q.write "page.ts" "import { run } from \"gone\";\nconst base = \"/\";\nexport function Page(id: number) { return run(`${base}b/${id}`); }\n"
      openFor (← q.answer 3 ["ask", "GET /a", "--back"]) "page.ts:3 sends an HTTP request whose operation is not known"
      q.write "page.ts" "export function Page() { return 1; }\n"
      q.write "package.json" "{\"type\": \"module\"}\n"
    q.case "a key of an any" do
      q.write "page.ts" "export function Page(x: any, key: string) { return x[key](); }\n"
      q.write "table.ts" "import { load } from \"./api.js\";\nexport const table = { load };\n"
      -- Only code outside can call `Page`, and the sentence for that says so.
      for args in [["ask", "GET /a", "--back"], ["ask", "page.Page"]] do
        expect "code outside can give it a function" (!(← items (← key (← q.answer 0 args) "missing") "unless").isEmpty) s!"{args}"
      q.remove "table.ts"; q.remove "page.ts"
    q.case "a key of an any that is a module" do
      q.write "page.ts" "export function Page(x: any, key: string) { return x[key](); }\n"
      q.write "start.ts" "import * as api from \"./api.js\";\nimport { Page } from \"./page.js\";\nPage(api, \"load\");\n"
      reaches (← q.answer 0 ["ask", "GET /a", "--back"]) "code:page.Page"
      reaches (← q.answer 0 ["ask", "page.Page"]) "operation:GET /a"
      q.remove "start.ts"; q.remove "page.ts"
    let gone := "page.ts:1 imports ./gen.js, which is not found"
    both "a file that is not here" gone [("page.ts", "import { run } from \"./gen.js\";\nexport function Page() { return run(); }\n")]
    both "all of such a file" gone [("page.ts", "import * as gen from \"./gen.js\";\nexport function Page() { return gen.run(); }\n")]
    both "its default" gone [("page.ts", "import run from \"./gen.js\";\nexport function Page() { return run(); }\n")]
    both "one that is loaded later" gone [("page.ts", "export async function Page() { return (await import(\"./gen.js\")).run(); }\n")]
    both "one behind another file" "via.ts:1 imports ./gen.js, which is not found" [("via.ts", "export * from \"./gen.js\";\n"), ("page.ts", "import { run } from \"./via.js\";\nexport function Page() { return run(); }\n")]
    p.case "a page, and code that does not compile" do
      let users := ["ask", "GET /api/users/{}", "--back"]
      p.edit "api.ts" "export const own = (name: string) => fetch(name);\n" ""
      discard <| p.answer 0 users
      p.write "page.vue" "<script>export default { mounted() { fetch('/api/users/1') } }</script>\n"
      reaches (← p.answer 0 ["ask", "GET /api/users/1", "--back"]) "code:page.default.mounted"
      p.remove "page.vue"
      p.write "bad.ts" "export function broken( { fetch('/api/users/1') }\n"
      openFor (← p.answer 3 users) "bad.ts:1 does not compile: ',' expected."
    -- Nothing else here sends, so the whole project is one page and a library that gets the address.
    let alone ← c.project "alone" [("package.json", "{\"type\": \"module\"}\n"), ("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"nodenext\", \"noEmit\": true}}\n"),
      ("node_modules/sends/index.d.ts", "export declare function load(u: string): Promise<Response>;\n"), ("node_modules/sends/index.js", "export const load = u => fetch(u)\n"),
      ("node_modules/sends/package.json", "{\"name\": \"sends\", \"type\": \"module\", \"types\": \"index.d.ts\", \"main\": \"index.js\"}\n"),
      ("page.ts", "import { load } from \"sends\";\nconst o = { at: { u: \"/api/a\" } };\nexport function page() { const { at } = o; return load(`${at.u}`); }\n")]
    alone.case "only a library gets the address" do
      openFor (← alone.answer 3 ["ask", "page.page"]) "page.ts:3 sends an HTTP request whose operation is not known"
    -- Both readers have a group of the functions that are used as a value, each with its own names.
    let both ← c.project "both" [("mitos.toml", "use = [\"http\"]\n"), ("go.mod", "module a\n\ngo 1.24\n"), ("package.json", "{\"type\": \"module\"}\n"),
      ("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"nodenext\", \"noEmit\": true}}\n"), ("page.ts", "export const page = () => fetch(\"/x\");\n"),
      ("a.go", "package main\n\nimport (\n\t\"net/http\"\n\t\"reflect\"\n)\n\ntype box struct{ F func() }\n\nfunc put(b *box, v any) { reflect.ValueOf(b).Elem().Field(0).Set(reflect.ValueOf(v)) }\n\nfunc target() {}\n\n" ++
        "func serve(http.ResponseWriter, *http.Request) { b := &box{}; put(b, target); b.F() }\n\nfunc main() { http.HandleFunc(\"GET /x\", serve) }\n")]
    both.case "a language beside it hides no open place" do
      let why := "a.go:10 calls (reflect.Value).Set, which can put anything anywhere"
      openFor (← both.answer 3 ["ask", "a.target", "--back"]) why
      openFor (← both.answer 3 ["ask", "a.serve"]) why
      both.remove "page.ts"
      openFor (← both.answer 3 ["ask", "a.target", "--back"]) why

end CliTest.Suite
