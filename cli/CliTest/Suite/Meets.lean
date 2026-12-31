module

public import CliTest.Kit
public import CliTest.Suite.Grpc
public import Cli.Ask
public import Cli.Wired
public import Cli.Lead
public import Cli.Rules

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
      is "the narrowest is meant" w "web.one" (["* /{**} wide", "GET /rules/5 written", "GET /rules/{} written", "srv.all wide", "srv.rule written"], true)
    group "a page for all that is left" do
      let w ← ledgerOf [sends "web.one" "GET /rules/5", sends "web.two" "GET /x", serves "srv.rule" "GET /rules/{}", serves "srv.all" "* /{**}"]
      is "nobody means it if another route is there" w "web.one" (["* /{**} wide", "GET /rules/5 written", "GET /rules/{} written", "srv.all wide", "srv.rule written"], true)
      is "and else it is the one" w "web.two" (["* /{**} written", "GET /x written", "srv.all written"], true)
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
    group "what is known without HTTP stays known" do
      let http (rel from_ : String) := s!"\{\"unit\": \"web\", \"rel\": \"{rel}\", \"from\": \"{from_}\", \"hole\": \"not known\", \"among\": \"HTTP\"}"
      let methods := "{\"group\": \"HTTP\", \"under\": [\"GET \", \"POST \"]}"
      let code := [sends "web.one" "GET /rules", serves "srv.rules" "GET /rules", link "web" "uses" "web.page" "web.one", link "server" "uses" "srv.main" "srv.rules", methods]
      let but (name : String) (more : List String) (whole : Bool) (full : Bool) : CheckM Unit := do
        let w ← ledgerOf (code ++ more)
        let [s] := w.find "srv.rules" | throw (.userError "srv.rules")
        let near ← w.butHttp.walk s true
        expectEq name (near.answer.complete, (← w.walk s true).answer.complete) (whole, full)
        expectEq s!"{name}: only code" (near.reached.map (·.name)) ["srv.main"]
      but "nothing is open" [] true true
      but "who uses the page is not known" [hole "web" "uses" "x" "not known" "web.page"] true false
      but "a call and a route are not known" [http "sends" "web.other", http "serves" "srv.rules"] true false
      but "who calls the handler is not known" [hole "web" "uses" "x" "not known" "web.page", hole "server" "uses" "y" "not known" "srv.main"] false false
      -- With one method that is no method the group can have other names too.
      but "a group with more than HTTP" ["{\"group\": \"more\", \"under\": [\"GET \", \"app\"]}", (http "serves" "srv.rules").replace "HTTP" "more"] false false
    -- A request in the code of which no reader says what it is.
    group "a client in Go" do
      let code := [link "server" "uses" "shop.ping" "net/http.Get", serves "srv.rules" "GET /rules", link "server" "uses" "srv.main" "srv.rules"]
      let opens (name : String) (w : Wired) (asked : String) (still full : Bool) : CheckM Unit := do
        let [s] := w.find asked | throw (.userError asked)
        expectEq name ((← w.butHttp.walk s true).answer.complete, (← w.walk s true).answer.complete) (still, full)
      let w ← ledgerOf code
      opens "the route has a client that nobody knows" w "GET /rules" true false
      opens "so has its handler, and without HTTP nothing is missing" w "srv.rules" true false
      opens "other code has not" w "srv.main" true true
      let ([s], [t]) := (w.find "shop.ping", w.find "srv.rules") | throw (.userError "shop.ping")
      expect "it can lead to the handler" ((← w.lead "a" "b" [s] [t] false).result matches .unknown ..) ""
      opens "who names the operation at the same place closes it" (← ledgerOf (code ++ [link "server" "sends" "shop.ping" "GET /else"])) "srv.rules" true true
      let r := ({ says := "", start := "shop.ping", never := ["srv.rules"] } : Rule)
      expect "a rule says so" ((← w.judge r).text 5 |> (has · "over HTTP it is not known")) ((← w.judge r).text 5)
    group "a place in a page is named" do
      let w ← ledgerOf [sends "web.one" "GET /rules", hole "web" "sends" "web.one" "web.ts:9 sends a computed path" "GET /{**}", serves "srv.rules" "GET /rules"]
      let lines (name : String) (back : Bool) : IO (List String) := do
        let [s] := w.find name | throw (.userError name)
        return (← w.walk s back).overHttp (← w.butHttp.walk s back) {} false
      expect "forward" ((← lines "web.one" false).contains "  ? web.ts:9 sends a computed path") s!"{← lines "web.one" false}"
      expect "backward it is a count" (!(← lines "srv.rules" true).any (has · "web.ts:9")) s!"{← lines "srv.rules" true}"
    group "a prefix that has to be the name of a folder" do
      let w ← ledgerOf [sends "web.one" "GET /{prefix}/api/rules", serves "srv.rules" "GET /api/rules", serves "srv.api" "GET /api/{**}", serves "srv.files" "GET /assets/{**}", serves "srv.dex" "* /api/dex/{**}"]
      is "it is no good guess" w "web.one" (["* /api/dex/{**} wide", "GET /api/rules fits", "GET /api/{**} fits", "GET /assets/{**} wide", "GET /{prefix}/api/rules written", "srv.api fits", "srv.dex wide", "srv.files wide", "srv.rules fits"], true)
    group "the command" do
      let row (rel a b at_ : String) := s!"[[link]]\nrel = \"{rel}\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"{at_}\"\n"
      let p ← c.project "meets" [("web/page.txt", "one\ngone\n"), ("srv/main.txt", "route\n"), ("mitos.toml", "use = [\"http\"]\n" ++ row "sends" "web/page.one" "GET /rules/5" "web/page.txt:1" ++
        row "sends" "web/page.gone" "GET /gone" "web/page.txt:2" ++ row "serves" "srv.rule" "GET /rules/{}" "srv/main.txt:1")]
      let r ← p.run ["ask", "page.one", "--to", "srv.rule"]; r.code? 0
      r.says ["? yes, in 3 steps", "wrong: none, the code writes each of the 3 steps", "  GET /rules/5  web/page.txt:1\n      one\n  GET /rules/{}  web/page.txt:1\n      one\n  srv.rule  srv/main.txt:1\n      route"]
      -- Two pages send the same.
      p.append "mitos.toml" (row "sends" "web/page.two" "GET /rules/5" "web/page.txt:2")
      for back in [[], ["--back"]] do
        let (a, b) := if back.isEmpty then ("page.two", "srv.rule") else ("srv.rule", "page.two")
        let r ← p.run (["ask", a, "--to", b] ++ back); r.code? 0; r.says ["  GET /rules/{}  ", "  GET /rules/5  "]; r.silent "web/page.txt:1"
      let r ← p.run ["ask", "page.one"]; r.code? 0; r.says ["missing: none", "operation GET /rules/{}", "=> srv.rule  srv/main.txt:1", "or HTTP that mitos does not know"]
      r.silent "DEAD END"; r.silent "a database or HTTP;"
      let r ← p.run ["ask", "page.gone"]; r.code? 0; r.says ["what does it reach: nothing without HTTP\n", "over HTTP: 1 operation more (--all)\n  operation GET /gone  web/page.txt:2\nDEAD END, no code that was read serves it:\n  ! operation GET /gone"]
      -- A function that the page calls sends it.
      p.append "mitos.toml" (row "uses" "web/page.all" "web/page.one" "web/page.txt:1")
      let r ← p.run ["ask", "page.all"]; r.code? 0; r.says ["over HTTP: 2 operations, 1 name more (--all)\n  operation GET /rules/5  web/page.txt:1\n    operation GET /rules/{}  web/page.txt:1\n      => srv.rule"]
      let r ← p.run ["ask", "page.gone", "--to", "srv.rule"]; r.code? 0; r.says ["? no, unless the code hands it on as data, through a queue, a log, a database or HTTP that mitos does not know\n"]
      -- As people type it: without the method, with the name of a parameter, and a path that no code writes.
      for n in ["GET /rules/{id}", "get /rules/:id", "/rules/{}", "/rules/:id/", "GET /rules/77?x=1"] do
        let r ← p.run ["ask", n, "--back"]; r.code? 0 n; r.says ["operation GET /rules/{}, what reaches it: "]
      let r ← p.run ["ask", "/rules/5", "--back"]; r.code? 0; r.says ["operation GET /rules/5, what reaches it: "]
      p.append "mitos.toml" (row "serves" "srv.each" "* /a" "srv/main.txt:1" ++ row "serves" "srv.get" "GET /a" "srv/main.txt:1")
      let r ← p.run ["ask", "* /a"]; r.code? 0 "a star for each method"; r.says ["srv.each"]; r.silent "srv.get"
      let r ← p.run ["ask", "* /a", "--back"]; r.code? 0; r.says ["operation * /a, what reaches it: nothing"]; r.silent "DEAD END"
      let r ← p.run ["ask", "PUT /rules/5"]; r.code? 1; r.says ["nothing is named PUT /rules/5"]
      -- A script can send what it writes. An answer about the calls does not depend on it.
      p.write "tool/ping.sh" "curl localhost:1/rules/5\n"; p.write "tool/about.html" "<a href=\"/else\">all the rules</a>\n"
      discard <| p.git #["add", "tool"]
      for q in ["ask", "uses"] do
        let r ← p.run ([q, "GET /rules/{}"] ++ if q == "ask" then ["--back"] else []); r.code? 0; r.says ["missing: can be", "tool/ping.sh has the word rules, and no reader says anything of it: shell"]; r.silent "about.html"
      let r ← p.run ["ask", "srv.rule", "--back"]; r.code? 0; r.says ["missing: none", "Links can be missing there"]
      let r ← p.run ["ask", "page.one", "--back"]; r.code? 0; r.says ["missing: none"]; r.silent "over HTTP"
      -- A file that nobody read is a doubt of the first part, whatever goes over HTTP.
      p.write "tool/run.py" "rule()\n"
      discard <| p.git #["add", "tool"]
      let r ← p.run ["ask", "srv.rule", "--back", "--in", "tool"]; r.code? 0; r.says ["missing: can be", "tool/run.py has the word rule"]
      let r ← p.run ["uses", "GET /rules/{}"]; r.code? 0; r.says ["GET /rules/{}, who uses it: 1 user", "GET /rules/5  web/page.txt:1 (and 2)   one"]

end CliTest.Suite
