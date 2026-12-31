module

public import CliTest.Suite.Grpc

public section

/-! Which HTTP operation a function of TypeScript sends. The forms of code are cases of `eval/coverage/cases/ts/http-*`. -/

namespace CliTest.Suite
open Lean (Json)

private def files : List (String × String) := [("package.json", "{\"type\": \"module\"}\n"), ("mitos.toml", "use = [\"grpc\"]\n"),
  ("tsconfig.json", "{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"nodenext\", \"noEmit\": true}}\n"),
  ("api.ts", "export function get(url: string, init?: RequestInit) { return fetch(\"/api\" + url, init); }
export const user = (id: string) => get(`/users/${id}`);
export const drop = () => get(\"/users\", { method: \"DELETE\" });
export const own = (name: string) => fetch(name);\n")]

def http : Suite where
  name := "Http"
  run c := do
    group "the name of an operation fits what the parser of Node makes of the address" do
      for seed in ["1", "2", "3"] do
        let r ← exec c.cli "node" #["CliTest/testdata/route.ts", seed, "20000"]
        r.code? 0; r.says ["wrong 0"]; r.silent "named 0,"
    let p ← c.project "web" files
    p.case "the caller that makes the address known sends it" do
      let j ← p.answer 0 ["ask", "api.user"]
      reaches j "operation:GET /api/users/{}"; noReach j "DELETE"
    p.case "a question about the function between them has what each caller sends" do
      let j ← p.answer 0 ["ask", "api.get"]
      reaches j "operation:GET /api/users/{}"; reaches j "operation:DELETE /api/users"
    p.case "an address that is not known is a place, and only for the methods that it can have" do
      openFor (← p.answer 3 ["ask", "GET /api/users/{}", "--back"]) "api.ts:4 sends an HTTP request whose operation is not known"
      reaches (← p.answer 0 ["ask", "DELETE /api/users", "--back"]) "code:api.drop"

end CliTest.Suite
