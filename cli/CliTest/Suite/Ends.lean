module

public import CliTest.Kit
public import Cli.Report

public section

/-!
# Where an answer ends

`mitos ask` follows no request of Go over HTTP, so an answer that comes to a client says so in its second line. And a long answer says what it leaves out.
-/

namespace CliTest.Suite

def ends : Suite where
  name := "Ends"
  run c := do
    let config := "use = [\"grpc\"]\n"
    let p ← c.project "http" [("mitos.toml", config), ("go.mod", "module x\n\ngo 1.24\n"),
      ("srv/a.go", "package srv\n\nimport \"net/http\"\n\nfunc Load() { get(\"/api/v1/rules\") }\n\nfunc get(p string) { http.DefaultClient.Get(\"http://x\" + p) }\n\nfunc Only() { http.NewRequest(\"GET\", \"x\", nil) }\n"),
      ("srv/b.go", "package srv\n\nimport \"net/http\"\n\nfunc Page() { rules(); other() }\nfunc rules() { http.Get(\"http://x/rules\") }\nfunc other() { http.Get(\"http://x/other\") }\n"),
      ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"types\": [], \"lib\": [\"es2022\", \"dom\"] } }\n"),
      ("web/a.ts", "function get(url: string) { return fetch(\"/api\" + url); }\nexport const page = () => get(\"/rules\");\nexport const other = () => fetch(String(Date.now()));\n")]
    let first := "ends at HTTP, which is not followed. "
    p.case "Go" do
      (← p.run ["ask", "srv.Load"]).says [s!"{first}One name sends a request: srv.get  srv/a.go:7   func get(p string)", "missing: none"]
      (← p.run ["ask", "srv.Only"]).silent first
    p.case "two of them" do
      let r ← p.run ["ask", "srv.Page"]
      r.says [s!"{first}2 names send a request: srv.", "… and 1 more (--all)"]
      expect "it is the second line" ((((r.out.splitOn "\n").drop 1).headD "").startsWith first) r.show
      let j ← p.answer 0 ["ask", "srv.Page"]
      expectEq "each place" ((← (← items j "ends_at_http").mapM (text · "at")).mergeSort (· ≤ ·)) ["srv/b.go:6", "srv/b.go:7"]
      (← p.run ["ask", "srv.rules", "--back"]).silent first
    -- The reader for TypeScript knows the operation, also behind a function that sends for its callers, or says that it does not.
    p.case "TypeScript" do
      let r ← p.run ["ask", "web/a.page"]
      r.says ["operation GET /api/rules", "missing: none"]; r.silent first
      let r ← p.run ["ask", "web/a.other"]
      r.says ["web/a.ts:3 sends an HTTP request whose operation is not known"]; r.silent first
    p.case "Node with its types" do
      p.write "node_modules/@types/node/index.d.ts" "declare module \"node:http\" { export function get(url: string): void; }\ndeclare module \"node:https\" { export function request(url: string): void; }\n"
      p.write "tsconfig.json" "{ \"compilerOptions\": { \"strict\": true, \"types\": [\"node\"] } }\n"
      p.write "web/n.ts" "import http from \"node:http\";\nimport { request } from \"node:https\";\nexport function one() { http.get(\"x\"); }\nexport function two() { request(\"x\"); }\n"
      (← p.run ["ask", "web/n.two"]).says ["web/n.ts:4 sends an HTTP request with https.request, and this client is not read"]
      p.edit "web/n.ts" "import http from" "import * as http from"
      (← p.run ["ask", "web/n.one"]).says ["web/n.ts:3 sends an HTTP request with http.get, and this client is not read"]
    p.case "a proxy in Go" do
      p.append "srv/a.go" "\nfunc Proxy(u *url.URL) http.Handler { return httputil.NewSingleHostReverseProxy(u) }\n"
      p.edit "srv/a.go" "import \"net/http\"" "import (\n\t\"net/http\"\n\t\"net/http/httputil\"\n\t\"net/url\"\n)"
      (← p.run ["ask", "srv.Proxy"]).says [s!"{first}One name sends a request: srv.Proxy"]
    -- Whoever knows the operation of a request gives a link from the same place, and then the walk goes on there.
    p.case "a request that is followed" do
      p.write "mitos.toml" (config ++ "\n[[link]]\nrel = \"sends\"\nfrom = \"srv.other\"\nto = \"x.S/Other\"\nat = \"srv/b.go:7\"\n")
      let r ← p.run ["ask", "srv.Page"]
      r.says [s!"{first}One name sends a request: srv.rules  srv/b.go:6"]; r.silent "srv.other  srv/b.go:7   func"
    group "a long answer" do
      let ls := (List.range 100).map fun i => s!"line {i}"
      expectEq "with room" (Cli.fit 10000 ls) ls
      expectEq "without" (Cli.fit 20 ls) ["line 0", "line 1", "… and 98 more lines (--all)"]
      expectEq "with --all" (Cli.readable true 1 (ls ++ ["".pushn 'x' 50000])).length 101
      expect "one line" ((Cli.readable false 1 ["".pushn 'x' 50000]).all (·.length < 700)) ""

end CliTest.Suite
