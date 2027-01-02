module

public import CliTest.Suite.Grpc
public import Cli.Report

public section

/-!
# Where an answer ends

An answer names each request in its part `over HTTP`, and whether somebody serves it. And a long answer says what it leaves out.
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
    p.case "Go" do
      (← p.run ["ask", "srv.Load"]).says ["missing: none", "over HTTP: 1 operation more", "operation GET /{prefix}/api/v1/rules  srv/a.go:5", "DEAD END, no code that was read serves it:"]
      (← p.run ["ask", "srv.Only"]).says ["operation GET /{prefix}/x  srv/a.go:9"]
    p.case "a handler that sends a request, and a redirect" do
      p.append "srv/b.go" "\nfunc Serve(w http.ResponseWriter, r *http.Request) { rules(); http.Redirect(w, r, \"/x\", 302) }\nfunc Main() { http.HandleFunc(\"GET /page\", Serve); http.ListenAndServe(\":1\", nil) }\n"
      let r ← p.run ["ask", "GET /page"]; r.says ["operation GET /{prefix}/rules  srv/b.go:6", "DEAD END, no code that was read serves it:"]
      let j ← p.answer 0 ["ask", "GET /page"]; reaches j "operation:GET /{prefix}/rules"; reaches j "operation:GET /x"
    p.case "two of them" do
      (← p.run ["ask", "srv.Page"]).says ["missing: none", "over HTTP: 2 operations more", "operation GET /{prefix}/other  srv/b.go:7", "operation GET /{prefix}/rules  srv/b.go:6"]
      (← p.run ["ask", "srv.rules", "--back"]).silent "over HTTP"
    -- The reader for TypeScript knows the operation, also behind a function that sends for its callers, or says that it does not.
    p.case "TypeScript" do
      let r ← p.run ["ask", "web/a.page"]
      r.says ["operation GET /api/rules", "missing: none"]
      let r ← p.run ["ask", "web/a.other"]
      r.says ["web/a.ts:3 sends an HTTP request whose operation is not known"]
    p.case "Node with its types" do
      p.write "node_modules/@types/node/index.d.ts" "declare module \"node:http\" { export function get(url: string): void; }\ndeclare module \"node:https\" { export function request(url: string): void; }\n"
      p.write "tsconfig.json" "{ \"compilerOptions\": { \"strict\": true, \"types\": [\"node\"] } }\n"
      p.write "web/n.ts" "import http from \"node:http\";\nimport { request } from \"node:https\";\nexport function one() { http.get(\"x\"); }\nexport function two() { request(\"x\"); }\n"
      (← p.run ["ask", "web/n.two"]).says ["operation GET /{prefix}/x  web/n.ts:4"]
      p.edit "web/n.ts" "import http from" "import * as http from"
      (← p.run ["ask", "web/n.one"]).says ["operation GET /{prefix}/x  web/n.ts:3"]
    p.case "a proxy in Go" do
      p.append "srv/a.go" "\nfunc Proxy(u *url.URL) http.Handler { return httputil.NewSingleHostReverseProxy(u) }\n"
      p.edit "srv/a.go" "import \"net/http\"" "import (\n\t\"net/http\"\n\t\"net/http/httputil\"\n\t\"net/url\"\n)"
      -- The proxy is code of Go itself, and it sends what comes to it. Which operation that is depends on who asks, so the answer is open.
      p.append "srv/a.go" "\nfunc Front(u *url.URL) { http.ListenAndServe(\":2\", Proxy(u)) }\n"
      let j ← p.answer 3 ["ask", "srv.Front"]; reaches j "code:(*net/http/httputil.ReverseProxy).ServeHTTP"
      openFor j "srv/a.go:15 sends an HTTP request with net/http/httputil.NewSingleHostReverseProxy, and which operation that is, is not known"
    -- Whoever knows the operation of a request gives a link from the same place, and then the walk goes on there.
    p.case "a request that is followed" do
      p.write "mitos.toml" (config ++ "\n[[link]]\nrel = \"sends\"\nfrom = \"srv.other\"\nto = \"x.S/Other\"\nat = \"srv/b.go:7\"\n")
      let r ← p.run ["ask", "srv.Page"]
      r.says ["operation x.S/Other  srv/b.go:7", "operation GET /{prefix}/rules  srv/b.go:6"]
    group "a long answer" do
      let ls := (List.range 100).map fun i => s!"line {i}"
      expectEq "with room" (Cli.fit 10000 ls) ls
      expectEq "without" (Cli.fit 20 ls) ["line 0", "line 1", s!"… and 98 more lines ({Cli.cutHint})"]
      -- An agent asks for `--all` by habit, and one answer had 1,370,000 characters. So that has the same limit, and says where the rest is.
      let all := Cli.readable true 1 (ls ++ ["".pushn 'x' 50000])
      expect "with --all" (all.length == 101 && all.all (·.length < 2100) && has (all.getLastD "") "(--json)") (all.getLastD "")
      let long := Cli.readable true 1 ((List.range 1000).map fun i => s!"line {i}")
      let note := s!"… and 801 more lines ({Cli.cutHint})"
      expectEq "with --all, and too long" (long.length, long.take 3, long.getLastD "") (201, ["line 0", note, "line 1"], note)
      expect "one line" ((Cli.readable false 1 ["".pushn 'x' 50000]).all (·.length < 700)) ""
    -- What the text leaves out with `--all` is counted exactly, and `--json` has the names.
    p.case "a long answer of the program" do
      let names := (List.range 400).map fun i => s!"F{i}x"
      p.write "srv/many.go" ("package srv\n\nfunc Many() {\n" ++ String.join (names.map (s!"\t{·}()\n")) ++ "}\n" ++ String.join (names.map (s!"func {·}() \{}\n")))
      let out := (← p.run ["ask", "srv.Many", "--all"]).out
      let lines := out.splitOn "\n"
      let there := names.filter fun n => has out s!"srv.{n} "
      let some note := lines[1]? | throw (.userError out)
      expect "the second line says it" (note.startsWith "… and " && (lines.filter (· == note)).length == 2 && there.length < 400) note
      let j ← p.answer 0 ["ask", "srv.Many"]
      let all ← (← items j "groups").flatMapM fun g => return (← items g "names").filterMap (·.getStr?.toOption)
      expectEq "--json has each name" (names.filter fun n => !all.contains s!"srv.{n}") []
      expect "the number is exact" (has note s!"and {400 - there.length} more lines") note

end CliTest.Suite
