module

public import CliTest.Kit
public import CliTest.Suite.Grpc
public import Cli.Ask
public import Cli.Wired

public section

/-! HTTP from a client to the route that takes it. The links are written here as the readers print them, so no reader is asked. -/

namespace CliTest.Suite
open Cli

/-- The ledger of these lines, each of one unit `web` or `server`. -/
private def ledgerOf (lines : List String) : IO Wired := do
  let rels := ["uses", "can-be", "takes", "sends", "serves", "forwards"]
  let read := ["web", "server"].flatMap fun u => rels.map fun r => s!"\{\"unit\": \"{u}\", \"rel\": \"{r}\", \"read\": true}"
  let found ← IO.ofExcept (Found.parse "go" rels ("\n".intercalate (lines ++ read) ++ "\n"))
  let config ← Config.load "mitos.toml" "use = [\"http\"]\n"
  return ({ config, read := [⟨rels, found⟩], wrote := [], files := [] } : Gathered).assemble

private def link (unit rel from_ to_ : String) : String := s!"\{\"unit\": \"{unit}\", \"rel\": \"{rel}\", \"from\": \"{from_}\", \"to\": \"{to_}\", \"at\": \"{unit}.x:1\"}"
private def hole (unit rel from_ why : String) (to_ : String := "") : String :=
  s!"\{\"unit\": \"{unit}\", \"rel\": \"{rel}\", \"from\": \"{from_}\", \"hole\": \"{why}\"{if to_ == "" then "" else s!", \"to\": \"{to_}\""}}"

/-- What a question reaches, each with how sure it is, and whether nothing can be missing. -/
private def walked (w : Wired) (name : String) (back : Bool := false) : IO (List String × Bool) := do
  let [s] := w.find name | throw (.userError s!"{name} is not one thing")
  let a := (← w.walk s back).judged w fun _ => true
  return ((a.reached.map fun s => s!"{s.name} {(a.best s).1.word}").mergeSort, a.answer.complete)

def meets_ : Suite where
  name := "Meets"
  run c := do
    let sends := link "web" "sends"
    let serves := link "server" "serves"
    let page := [sends "web.list" "GET /rules", sends "web.one" "GET /rules/{}", sends "web.fresh" "GET /rules/new", sends "web.other" "POST /rules"]
    let server := [serves "srv.rules" "GET /rules", serves "srv.rule" "GET /rules/{}", serves "srv.fresh" "GET /rules/new"]
    let w ← ledgerOf (page ++ server)
    let is (name : String) (w : Wired) (asked : String) (want : List String × Bool) (back : Bool := false) : CheckM Unit := do expectEq name (← walked w asked back) want
    is "the same name" w "web.list" (["GET /rules written", "srv.rules written"], true)
    is "a part that only the run knows" w "web.one" (["GET /rules/new fits", "GET /rules/{} written", "srv.fresh fits", "srv.rule written"], true)
    is "the wider route only fits" w "web.fresh" (["GET /rules/new written", "GET /rules/{} fits", "srv.fresh written", "srv.rule fits"], true)
    is "another method" w "web.other" (["POST /rules written"], true)
    is "who comes to a route" w "srv.rule" (["GET /rules/new fits", "GET /rules/{} written", "web.fresh fits", "web.one written"], true) (back := true)
    group "one route that takes all of it" do
      let w ← ledgerOf [sends "web.one" "GET /rules/5", serves "srv.rule" "GET /rules/{}", serves "srv.all" "* /{**}"]
      is "the narrowest is meant" w "web.one" (["* /{**} fits", "GET /rules/5 written", "GET /rules/{} written", "srv.all fits", "srv.rule written"], true)
    group "a client never comes from one route to the next" do
      -- `GET /{}/a` can be `GET /b/{}`, and that is also what another client sends. It can be `GET /{}/c`, where the first one never comes.
      let w ← ledgerOf [sends "web.first" "GET /{}/a", sends "web.second" "GET /b/{}", serves "srv.b" "GET /b/{}", serves "srv.c" "GET /{}/c"]
      is "forward" w "web.first" (["GET /b/{} fits", "GET /{}/a written", "srv.b fits"], true)
      is "backward" w "srv.c" (["GET /b/{} fits", "GET /{}/c written", "web.second fits"], true) (back := true)
    group "a prefix that only the run knows" do
      let w ← ledgerOf [sends "web.one" "GET /{prefix}/api/rules", serves "srv.rules" "GET /api/rules", serves "srv.apps" "GET /api/apps"]
      is "it can be there" w "web.one" (["GET /api/rules fits", "GET /{prefix}/api/rules written", "srv.rules fits"], true)
      let w ← ledgerOf [sends "web.one" "GET /{prefix}/{}", serves "srv.rules" "GET /api/rules"]
      is "without a written part it can be each route" w "web.one" (["GET /{prefix}/{} written"], false)
    group "a gateway" do
      let w ← ledgerOf [sends "web.one" "GET /apps/5", link "server" "forwards" "GET /apps/{}" "app.Apps/Get", serves "srv.Get" "app.Apps/Get"]
      is "forward" w "web.one" (["GET /apps/5 written", "GET /apps/{} written", "app.Apps/Get written", "srv.Get written"], true)
      is "backward" w "srv.Get" (["GET /apps/5 written", "GET /apps/{} written", "app.Apps/Get written", "web.one written"], true) (back := true)
    group "what a reader could not follow" do
      let gone := [sends "web.gone" "GET /gone", sends "web.api" "GET /api/x"]
      let open_ (name : String) (more : List String) (opens closed : List (String × Bool)) : CheckM Unit := group name do
        let w ← ledgerOf (page ++ server ++ gone ++ more)
        for (asked, back) in opens do expect s!"{asked} is open" (!(← walked w asked back).2)
        for (asked, back) in closed do expect s!"{asked} is not" (← walked w asked back).2
      open_ "a route" [hole "server" "serves" "srv.main" "srv.go:9 serves a computed route"] [("web.gone", false), ("web.list", false)] [("srv.rules", true)]
      open_ "a call" [hole "web" "sends" "web.main" "web.ts:9 sends a computed path"] [("srv.rules", true)] [("web.gone", false), ("web.list", false)]
      open_ "a route of which the start is known" [hole "server" "serves" "srv.main" "srv.go:9 serves a computed route" "GET /api/{**}"] [("web.api", false)] [("web.gone", false), ("web.list", false), ("srv.rules", true)]
      open_ "a call of which the start is known" [hole "web" "sends" "web.main" "web.ts:9 sends a computed path" "GET /rules/{**}"] [("srv.rule", true)] [("web.gone", false), ("web.list", false)]
      -- With the methods as folders a hole is only about HTTP, and no answer about gRPC gets open.
      let some_ (rel why : String) := ["{\"group\": \"HTTP\", \"under\": [\"GET \", \"POST \"]}", s!"\{\"unit\": \"web\", \"rel\": \"{rel}\", \"from\": \"x.main\", \"hole\": \"{why}\", \"among\": \"HTTP\"}"]
      let rpc := [sends "web.rpc" "app.Apps/Get", serves "srv.Get" "app.Apps/Get"]
      open_ "a route of any path" (rpc ++ some_ "serves" "a computed route") [("web.gone", false)] [("web.rpc", false), ("srv.rules", true)]
      open_ "a call of any path" (rpc ++ some_ "sends" "a computed call") [("srv.rules", true)] [("srv.Get", true), ("web.gone", false)]
      open_ "a route that cannot be read" [serves "srv.odd" "GET /v{}/x"] [("web.api", false), ("srv.odd", true)] []
    group "the command" do
      let row (rel a b at_ : String) := s!"[[link]]\nrel = \"{rel}\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"{at_}\"\n"
      let p ← c.project "meets" [("web/page.txt", "one\ngone\n"), ("srv/main.txt", "route\n"), ("mitos.toml", "use = [\"http\"]\n" ++ row "sends" "web/page.one" "GET /rules/5" "web/page.txt:1" ++
        row "sends" "web/page.gone" "GET /gone" "web/page.txt:2" ++ row "serves" "srv.rule" "GET /rules/{}" "srv/main.txt:1")]
      let r ← p.run ["ask", "page.one", "--to", "srv.rule"]; r.code? 0
      r.says ["? yes, in 3 steps", "wrong: none, the code writes each of the 3 steps", "  GET /rules/5  web/page.txt:1\n      one\n  GET /rules/{}  web/page.txt:1\n      one\n  srv.rule  srv/main.txt:1\n      route"]
      let r ← p.run ["ask", "page.one"]; r.code? 0; r.says ["missing: none", "operation GET /rules/{}", "=> srv.rule  srv/main.txt:1", "or an HTTP library that mitos does not know"]
      r.silent "DEAD END"; r.silent "a database or HTTP"
      let r ← p.run ["ask", "page.gone"]; r.code? 0; r.says ["DEAD END, nothing here follows:\n  ! operation GET /gone"]
      let r ← p.run ["ask", "page.gone", "--to", "srv.rule"]; r.code? 0; r.says ["? no, unless the code hands it on as data, through a queue, a log, a database or an HTTP library that mitos does not know\n"]
      -- As people type it: without the method, with the name of a parameter, and a path that no code writes.
      for n in ["GET /rules/{id}", "get /rules/:id", "/rules/{}", "/rules/:id/", "GET /rules/77?x=1"] do
        let r ← p.run ["ask", n, "--back"]; r.code? 0 n; r.says ["operation GET /rules/{}, what reaches it: "]
      let r ← p.run ["ask", "/rules/5", "--back"]; r.code? 0; r.says ["operation GET /rules/5, what reaches it: "]
      let r ← p.run ["ask", "PUT /rules/5"]; r.code? 1; r.says ["nothing is named PUT /rules/5"]
      let r ← p.run ["uses", "GET /rules/{}"]; r.code? 0; r.says ["GET /rules/{}, who uses it: 1 user", "GET /rules/5  web/page.txt:1   one"]

end CliTest.Suite
