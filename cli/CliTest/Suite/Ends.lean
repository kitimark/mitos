module

public import CliTest.Kit
public import Cli.Report

public section

/-!
# Where an answer ends

`mitos ask` follows no request over HTTP, so an answer that comes to a client says so in its second line. And a long answer says what it leaves out.
-/

namespace CliTest.Suite

def ends : Suite where
  name := "Ends"
  run c := do
    let config := "use = [\"grpc\"]\n"
    let p ← c.project "http" [("mitos.toml", config), ("go.mod", "module x\n\ngo 1.24\n"),
      ("srv/a.go", "package srv\n\nimport \"net/http\"\n\nfunc Load() { get(\"/api/v1/rules\") }\n\nfunc get(p string) { http.DefaultClient.Get(\"http://x\" + p) }\n\nfunc Only() { http.NewRequest(\"GET\", \"x\", nil) }\n"),
      ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"types\": [], \"lib\": [\"es2022\", \"dom\"] } }\n"),
      ("web/a.ts", "export function page() { rules(); other(); }\nfunction rules() { return fetch(\"/api/v1/rules\"); }\nfunction other() { fetch(\"/api/v1/other\"); }\n")]
    let first := "ends at HTTP, which is not followed. "
    p.case "Go" do
      (← p.run ["ask", "srv.Load"]).says [s!"{first}One name sends a request: srv.get  srv/a.go:7   func get(p string)", "missing: none"]
      (← p.run ["ask", "srv.Only"]).silent first
    p.case "TypeScript" do
      let r ← p.run ["ask", "web/a.page"]
      r.says [s!"{first}2 names send a request: web/a.", "… and 1 more (--all)"]
      expect "it is the second line" ((((r.out.splitOn "\n").drop 1).headD "").startsWith first) r.show
      let j ← p.answer 0 ["ask", "web/a.page"]
      expectEq "each place" ((← (← items j "ends_at_http").mapM (text · "at")).mergeSort (· ≤ ·)) ["web/a.ts:2", "web/a.ts:3"]
      (← p.run ["ask", "web/a.rules", "--back"]).silent first
    -- Whoever knows the operation of a request gives a link from the same place, and then the walk goes on there.
    p.case "a request that is followed" do
      p.write "mitos.toml" (config ++ "\n[[link]]\nrel = \"sends\"\nfrom = \"web/a.other\"\nto = \"x.S/Other\"\nat = \"web/a.ts:3\"\n")
      let r ← p.run ["ask", "web/a.page"]
      r.says [s!"{first}One name sends a request: web/a.rules  web/a.ts:2"]; r.silent "web/a.other  web/a.ts:3   function"
    group "a long answer" do
      let ls := (List.range 100).map fun i => s!"line {i}"
      expectEq "with room" (Cli.fit 10000 ls) ls
      expectEq "without" (Cli.fit 20 ls) ["line 0", "line 1", "… and 98 more lines (--all)"]
      expectEq "with --all" (Cli.readable true 1 (ls ++ ["".pushn 'x' 50000])).length 101
      expect "one line" ((Cli.readable false 1 ["".pushn 'x' 50000]).all (·.length < 700)) ""

end CliTest.Suite
