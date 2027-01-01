module

public import CliTest.Kit
public import CliTest.Suite.Grpc
public import Cli.Ask
public import Cli.Wired
public import Cli.Lead
public import Cli.Rules
public import Cli.Chains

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
    -- A page that writes the path of a route is what a person looks for, and a thousand other names stand around it.
    group "the calls with the same path come first" do
      let w ← ledgerOf [sends "web.list" "GET /{prefix}/api/rules", sends "web.one" "GET /api/rules/5", sends "web.any" "GET /api/{}", sends "web.fresh" "GET /api/rules/new", link "web" "uses" "web.page" "web.one",
        serves "srv.list" "GET /api/rules", serves "srv.rule" "GET /api/rules/{}", serves "srv.fresh" "GET /api/rules/new", serves "srv.files" "GET /{**}"]
      let chains (name : String) (back : Bool) : IO (List String) := do
        let [s] := w.find name | throw (.userError name)
        return (w.chains (← w.walk s back) (← w.walk s back)).map (·.line)
      expectEq "with a prefix" (← chains "GET /api/rules" true) ["web.list  web.x:1  GET /api/rules => srv.list"]
      expectEq "a value for {}, and not the one that a narrower route takes" (← chains "srv.rule" true) ["web.one  web.x:1  GET /api/rules/5 = GET /api/rules/{} => srv.rule"]
      expectEq "from the page" (← chains "web.page" false) ["web.one  web.x:1  GET /api/rules/5 = GET /api/rules/{} => srv.rule"]
      expectEq "a part that only the run knows is a guess" (← chains "web.any" false) []
      expectEq "and so is a route for all" (← chains "GET /{**}" true) []
      -- Behind a gateway the server comes before the interface and before the function that only answers that there is none.
      let g ← ledgerOf [sends "web.g" "GET /g/5", link "server" "forwards" "GET /g/{}" "p.S/Get", link "server" "serves" "p.SServer.Get" "p.S/Get", link "server" "can-be" "p.SServer.Get" "p.UnimplementedSServer.Get", link "server" "can-be" "p.SServer.Get" "srv.Server.Get"]
      let [s] := g.find "web.g" | throw (.userError "web.g")
      expectEq "through a gateway" ((g.chains (← g.walk s false) (← g.walk s false)).map (·.handlers)) [["srv.Server.Get", "p.SServer.Get"]]
      -- Whatever the operations are, each chain has a request of the client that the route takes, and it is a link of the ledger.
      let parts := ["a", "b", "{}"]
      let paths := parts.flatMap fun x => s!"/{x}" :: parts.map fun y => s!"/{x}/{y}"
      let all := paths.map ("GET " ++ ·) ++ paths.map ("* " ++ ·) ++ ["GET /{**}", "GET /a/{**}"]
      let ls := (paths.map ("GET " ++ ·)).map fun n => (⟨"sends", "web.f", n, "web.x:1"⟩ : Mitos.Link)
      let wrong := (Cli.calls ls all all).filter fun (l, r) => !(Cli.meetings (Cli.sent ls) (Cli.served (all.map fun n => ⟨"serves", "srv.f", n, "x:1"⟩))).any (fun m => m.src == l.dst && m.dst == r) && l.dst != r
      expect "no chain without a link" (wrong.isEmpty && (Cli.calls ls all all).length > 10) s!"{wrong.map fun (l, r) => (l.dst, r)}"
    group "one line for a route, and for who calls it one for each" do
      let c (sender at_ route : String) : Cli.Chain := { sender, at_, client := route, route, handlers := ["srv.f"] }
      let cs := [c "web/a.one" "a:1" "GET /a", c "web/a.one" "a:1" "GET /a", c "web/a.two" "a:2" "GET /a", c "web/a.one" "a:3" "GET /b"]
      expectEq "forward" ((Cli.chainLines cs false false).drop 1) ["  a.one  a:1  GET /a => srv.f  (also a.two  a:2)", "  a.one  a:3  GET /b => srv.f"]
      expectEq "backward" ((Cli.chainLines (cs.take 3) false true).drop 1) ["  a.one  a:1  GET /a => srv.f", "  a.two  a:2  GET /a => srv.f"]
      -- A place is said for each, also where there are many.
      let many := (List.range 9).map fun i => c s!"web/a.f{i}" s!"a:{i}" "GET /a"
      expect "many" (has ((Cli.chainLines many false false).getD 1 "") "a.f3  a:3 and 5 more)" && (many.all fun m => has ((Cli.chainLines many true false).getD 1 "") m.at_)) ""
    group "a name is never cut for a doubt" do
      let names := (List.range 60).map fun i => s!"web.p{i}"
      let w ← ledgerOf ([serves "srv.rules" "GET /rules"] ++ names.map (sends · "GET /rules") ++ (List.range 900).map fun i => hole "web" "sends" s!"web.q{i}" s!"web.ts:{i} sends a computed path" "GET /{**}")
      let [s] := w.find "GET /rules" | throw (.userError "GET /rules")
      let text := ((← w.walk s true).report w.config {} true).text true
      expectEq "each has a line" (names.filter fun n => !has text s!"{n}  ") []
      expect "and the doubts are counted first and listed last" (has text "  ? 900 like \"sends a computed path\"" && has text "Each place where a link can be missing:" && has text "more lines (") (text.take 900).copy
    -- The method that writes the path is not what a person calls a page. So its callers are there, and behind a stored function theirs.
    group "who calls the method with the path" do
      let at_ (unit rel a b place : String) := (link unit rel a b).replace s!"{unit}.x:1" place
      let w ← ledgerOf [serves "srv.rule" "GET /rule", serves "srv.other" "GET /other", sends "web.Api.rule" "GET /rule", sends "web.Api.other" "GET /other",
        at_ "web" "uses" "web.queries.rule" "web.Api.rule" "q:1", at_ "web" "uses" "web.Page" "web.queries.rule" "page:7", at_ "web" "uses" "web.Direct" "web.Api.rule" "direct:3",
        at_ "web" "uses" "web.Far" "web.Page" "far:1", at_ "web" "uses" "web.Page" "web.Stored" "page:9", at_ "web" "can-be" "web.Stored" "web.Api.other" "stored:2"]
      let ask (name : String) (back : Bool) : IO (List String) := do
        let [s] := w.find name | throw (.userError name)
        let a := (← w.walk s back).judged w fun _ => true
        return (Cli.chainLines (w.chains a a) false back).drop 1
      expectEq "backward" (← ask "srv.rule" true) ["  web.Api.rule  web.x:1  GET /rule => srv.rule", "      called by web.queries.rule  q:1, web.Direct  direct:3", "      and these by web.Page  page:7"]
      expectEq "a step that only fits says so" (← ask "srv.other" true) ["  web.Api.other  web.x:1  GET /other => srv.other", "      called by web.Stored  stored:2 [fits]"]
      expectEq "forward what is surely called is there, without who calls it, and a count of the rest" (← ask "web.Page" false) ["  web.Api.rule  web.x:1  GET /rule => srv.rule",
        "  and 1 more, reached only through an interface, a stored function or another request (--json, or ask about the object that the code names)"]
      expectEq "if nothing is sure, the rest is there" (← ask "web.Stored" false) ["  web.Api.other  web.x:1  GET /other => srv.other"]
      let many := (List.range 9).map fun i => ({ name := s!"web.C{i}", at_ := s!"c:{i}", grade := .written } : Cli.Caller)
      expectEq "at most five, and a count" (Cli.callersLine false "called by" many) ["      called by web.C0  c:0, web.C1  c:1, web.C2  c:2, web.C3  c:3, web.C4  c:4 and 4 more"]
      expectEq "tests are a count" (Cli.callersLine false "called by" (many.take 1 ++ (many.drop 5).map ({ · with test := true }))) ["      called by web.C0  c:0 and 4 in tests"]
      expectEq "also alone" (Cli.callersLine false "called by" ((many.take 2).map ({ · with test := true }))) ["      called by 2 in tests"]
      let t ← ledgerOf [serves "srv.rule" "GET /rule", sends "web.Api.rule" "GET /rule", at_ "web" "uses" "web.Page" "web.Api.rule" "web/page.ts:7", at_ "web" "uses" "web.a" "web.Api.rule" "web/a.test.ts:7",
        at_ "web" "uses" "web.b" "web.Api.rule" "web/b.spec.ts:7", at_ "web" "uses" "web.c" "web.Api.rule" "web/__tests__/c.ts:7"]
      let [s] := t.find "srv.rule" | throw (.userError "srv.rule")
      let a := (← t.walk s true).judged t fun _ => true
      expectEq "a file says that it is a test" ((Cli.chainLines (t.chains a a) false true).drop 2) ["      called by web.Page  web/page.ts:7 and 3 in tests"]
    group "a place in a page is named" do
      let w ← ledgerOf [sends "web.one" "GET /rules", hole "web" "sends" "web.one" "web.ts:9 sends a computed path" "GET /{**}", serves "srv.rules" "GET /rules"]
      let lines (name : String) (back : Bool) : IO (List String) := do
        let [s] := w.find name | throw (.userError name)
        return (← w.walk s back).overHttp (← w.butHttp.walk s back) {} false
      expect "forward" ((← lines "web.one" false).contains "  ? web.ts:9 sends a computed path") s!"{← lines "web.one" false}"
      expect "backward too" ((← lines "srv.rules" true).contains "  ? web.ts:9 sends a computed path") s!"{← lines "srv.rules" true}"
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
      let r ← p.run ["ask", "page.one"]; r.code? 0; r.says ["reach: nothing without HTTP\nsame path: 1 call", "  page.one  web/page.txt:1  GET /rules/5 = GET /rules/{} => srv.rule\nmissing: none", "or HTTP that mitos does not know"]
      r.silent "DEAD END"; r.silent "a database or HTTP;"
      let r ← p.run ["ask", "page.gone"]; r.code? 0; r.says ["what does it reach: nothing without HTTP\n", "over HTTP: 1 operation more (--all)\n  operation GET /gone  web/page.txt:2\nDEAD END, no code that was read serves it:\n  ! operation GET /gone"]
      -- A function that the page calls sends it.
      p.append "mitos.toml" (row "uses" "web/page.all" "web/page.one" "web/page.txt:1")
      let r ← p.run ["ask", "page.all"]; r.code? 0; r.says ["  page.one  web/page.txt:1  GET /rules/5 = GET /rules/{} => srv.rule", "over HTTP: 2 operations, 1 name more (--all)"]
      let r ← p.run ["ask", "page.all", "--all"]; r.code? 0; r.says ["GET /rules/{} => srv.rule", "    operation GET /rules/5  web/page.txt:1\n      operation GET /rules/{}  web/page.txt:1\n        => srv.rule"]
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
        let r ← p.run ([q, "GET /rules/{}"] ++ if q == "ask" then ["--back"] else []); r.code? 0; r.says ["missing: can be", "and no reader says anything of it: shell (mitos has no reader for it)", "tool/ping.sh"]; r.silent "about.html"
      let r ← p.run ["ask", "srv.rule", "--back"]; r.code? 0; r.says ["missing: none in the code; over HTTP can be, for 2 reasons (below)\n", "Links can be missing there, for 2 reasons"]
      let r ← p.run ["ask", "page.one", "--back"]; r.code? 0; r.says ["missing: none"]; r.silent "over HTTP"
      -- A file that nobody read is a doubt of the first part, whatever goes over HTTP.
      p.write "tool/run.py" "rule()\n"
      discard <| p.git #["add", "tool"]
      let r ← p.run ["ask", "srv.rule", "--back", "--in", "tool"]; r.code? 0; r.says ["missing: can be", "tool/run.py has the word rule"]
      let r ← p.run ["uses", "GET /rules/{}"]; r.code? 0; r.says ["GET /rules/{}, who uses it: 1 user", "GET /rules/5  web/page.txt:1 (and 2)   one"]

end CliTest.Suite
