module

public import CliTest.Suite.Grpc

public section

/-!
Which HTTP operation a handler serves, in Go (`Ir/Rows/GoNet.lean`).

`testdata/routes` is a program that registers routes, and that answers a request which stands in its arguments: each handler writes its own name. So the router
of Go says who serves a request, and `mitos` has to say the same of the operation.
-/

namespace CliTest.Suite
open Lean (Json)

namespace Routes

/-- What an operation is linked to by a relation, in an answer about it. -/
private def ends (rel : String) (j : Json) (op : String) : IO (List String) := do
  let hops ← (← items j "hops").mapM fun h => return (← text (← key h "from") "name", ← text h "rel", ← text (← key h "to") "name")
  return (hops.filterMap fun (a, r, b) => if r == rel && a == op then some b else none).eraseDups

private def servers := ends "serves"

/-- Requests, each with the operation that it is for: the path in a program has parameters, and the one of a request has not. The program of the project
says who answers a request, and `links` who does so by an answer of `mitos` about the operation. -/
private def compare (p : Project) (links : Json → String → IO (List String)) (ask : String → List String) (requests : List (String × String)) (also : List (String × String) := []) : CheckM Unit := do
  let said := (← must p.dir "go" (#["run", "."] ++ (requests.map (·.1)).toArray)).splitOn "\n"
  for (request, op) in requests do
    let some who := said.findSome? fun l => (l.dropPrefix? (request ++ "\t")).map (·.copy) | throw (.userError s!"nobody answered {request}: {said}")
    let r ← p.run (ask op ++ ["--json", "--all"])
    let .ok j := Json.parse r.out | throw (.userError r.show)
    -- `newHandler` gives the function that answers, which has its name from there: `newHandler.func1`.
    let makers := (who.dropSuffix? ".func1").toList.map (·.copy)
    -- `also` is listed today and does not answer.
    expectEq s!"{op} for {request}" ((← links j op).filter (!makers.contains ·)).mergeSort (who :: (also.filter (·.1 == op)).map (·.2)).mergeSort

/-- A `HEAD` has no text, so it is not here. -/
private def ofOthers : List (String × String) := [
  ("GET /chi/health", "GET /chi/health"), ("GET /chi/users/", "GET /chi/users"), ("POST /chi/users/", "POST /chi/users"),
  ("GET /chi/users/7/", "GET /chi/users/{}"), ("PUT /chi/users/7/name", "PUT /chi/users/{}/name"), ("GET /chi/files/a/b", "GET /chi/files/{**}"),
  ("GET /chi/admin/deep/7", "GET /chi/admin/deep/{}"), ("DELETE /chi/admin/any", "* /chi/admin/any"), ("GET /chi/std/x", "* /chi/std/x"),
  ("GET /gorilla/health", "* /gorilla/health"), ("GET /gorilla/users", "GET /gorilla/users"), ("POST /gorilla/users", "POST /gorilla/users"),
  ("GET /gorilla/v2/users/ann", "GET /gorilla/v2/users/{}"), ("GET /gorilla/v2/files/a/b", "* /gorilla/v2/files/{**}"),
  ("GET /gorilla/static/a/b", "* /gorilla/static/{**}"), ("GET /gin/health", "GET /gin/health"), ("GET /gin/v1/users", "GET /gin/v1/users"),
  ("GET /gin/v1/users/7", "GET /gin/v1/users/{}"), ("PATCH /gin/v1/users/7", "PATCH /gin/v1/users/{}"),
  ("PUT /gin/v1/users/7/all", "* /gin/v1/users/{}/all"), ("GET /gin/v1/files/a/b", "GET /gin/v1/files/{**}"),
  ("GET /echo/health", "GET /echo/health"), ("GET /echo/v1/users", "GET /echo/v1/users"), ("GET /echo/v1/users/7", "GET /echo/v1/users/{}"),
  ("POST /echo/v1/users", "POST /echo/v1/users"), ("PUT /echo/v1/users/7", "PUT /echo/v1/users/{}"),
  ("PATCH /echo/v1/users/7", "PATCH /echo/v1/users/{}"), ("GET /echo/files/a/b", "* /echo/files/{**}"), ("GET /route/health", "GET /route/health"),
  ("GET /route/v1/label/x/values", "GET /route/v1/label/{}/values"), ("DELETE /route/v1/label/x", "DELETE /route/v1/label/{}"),
  ("GET /route/v1/files/a/b", "GET /route/v1/files/{**}")]

/-- Routes whose path and handler stand at the call. -/
private def direct : List (String × String) := [
  ("GET /items", "GET /items"), ("GET /v1/items/7", "GET /v1/items/{}"), ("GET /files/a/b", "* /files/{**}"), ("GET /page", "* /page"), ("GET /first", "* /first"), ("GET /second", "* /second")]

/-- Those of a helper, a table, a map and an interface. -/
private def ofValues : List (String × String) :=
  ["/here", "/v1/one", "/v1/two", "/v2/one", "/index/one", "/index/two", "/map/one", "/map/two", "/part/a", "/part/b", "/late/one", "/late/two"].map fun p => ("GET " ++ p, "* " ++ p)

private def ofGo : List (String × String) := [
  ("GET /web/home", "* /web/home"), ("GET /web/about", "* /web/about"), ("GET /exact/", "* /exact/"), ("GET /page", "* /page"), ("PUT /made", "* /made"),
  ("GET /table/a", "* /table/a"), ("GET /table/b", "* /table/b"), ("GET /inner/x", "* /inner/x"),
  ("GET /static/a/b", "* /static/{**}"), ("GET /static/", "* /static/{**}"),
  ("GET /api/v1/items", "GET /api/v1/items"), ("POST /api/v1/items", "POST /api/v1/items"), ("GET /api/v1/items/7", "GET /api/v1/items/{}"),
  ("DELETE /api/v1/items/7", "DELETE /api/v1/items/{}"), ("GET /api/v1/items/7/files/a/b", "GET /api/v1/items/{}/files/{**}"),
  ("GET /api/v1/stats", "* /api/v1/stats"), ("GET /api/v1/health", "* /api/v1/health")]

/-- What `testdata/corners` answers: truths, switches, chains, sorted lists, groups, and routes of gorilla that other statements change. -/
private def ofCorners : List String := [
  "GET /one/a/b/x", "GET /one/x", "GET /two/r/user", "GET /two/r/admin", "GET /two/t/a/on", "GET /two/t/b/not", "GET /two/t/c/on", "GET /two/ro",
  "PUT /two/ro", "PUT /two/rw", "GET /two/rw", "GET /two/k/a", "GET /two/k/b", "GET /two/k/c", "GET /two/k/d", "GET /three/x", "GET /three/y",
  "GET /three/z", "GET /three/zz", "GET /four/s/a", "GET /four/s/b", "GET /four/s/c/first", "GET /four/s/d/first", "GET /four/s/e/low", "GET /four/s/f/low",
  "GET /four/s/e", "GET /four/s/f", "GET /five/g/a", "OPTIONS /five/g/any", "OPTIONS /five/q", "POST /five/g/f", "GET /five/g/f", "POST /five/g/h",
  "GET /five/g/h", "GET /five/other/x", "GET /six/c/a", "POST /six/c/a"]

/-- What `testdata/snippets` answers. Each is a way in which a path and a handler were once taken from two places. -/
private def ofSnippets : List String := [
  "GET /std/t1/a", "GET /std/t1/b", "GET /std/t1/c", "GET /std/t1/d", "GET /std/t2/a", "GET /std/t2/b", "GET /std/t2/p1", "GET /std/t2/one", "GET /std/t2/x",
  "GET /std/t2/y", "GET /std/t3/a", "GET /std/t3/b", "GET /std/t3/c", "GET /std/t3/d", "GET /std/t6/z", "GET /std/t6b/z", "GET /std/t7/a", "GET /std/t7q/b",
  "GET /std/t8/x", "GET /std/t8/y", "GET /std/t9/z", "GET /std/t9b/z", "GET /std/m1/a", "GET /std/m1/b", "GET /std/pct%2Fa/x", "GET /chi/c5/z",
  "POST /chi/c5/z", "GET /chi/c7/a", "GET /chi/c8/b", "GET /chi/c9/a", "GET /chi/c9/none", "GET /gin/v/x", "POST /gin/v/x", "GET /gin/v/a", "GET /gin/w/a",
  "GET /gin/w/b", "GET /gin/none", "GET /mux/r/a", "GET /mux/r/b", "PUT /mux/r/b", "GET /mux/none", "GET /echo/e/a", "GET /echo/e/none"]

end Routes

open Routes in
def routes : Suite where
  name := "Routes"
  run c := do
    let ask (name : String) (more : List String := []) : List String := ["ask", name, "--use", "grpc"] ++ more
    let d ← c.copy "direct" (c.cli / "CliTest/testdata/direct")
    d.case "a path and a handler that stand at the call" do
      compare d servers ask direct
      openFor (← d.answer 3 (ask "shop.other" ["--back"])) "main.go:23 serves a path that is computed"
    let v ← c.copy "values" (c.cli / "CliTest/testdata/values")
    v.case "a path and a handler that come from somewhere else" do
      -- Two calls of one helper, each with a table of its own, and a map: keys and values are at one place, and each goes with each.
      compare v servers ask ofValues [("* /v1/one", "shop.three"), ("* /v2/one", "shop.one"), ("* /map/one", "shop.two"), ("* /map/two", "shop.one")]
    let k ← c.copy "makers" (c.cli / "CliTest/testdata/makers")
    k.case "a function that gives the handler" do
      -- The code at the route calls `planHandler(s)`, and that is the name that people ask about.
      for (op, who) in [("plan", ["planHandler", "planHandler.func1"]), ("wrapped", ["planHandler", "planHandler.func1"]), ("name", ["byName", "store.serve"]),
          ("page", ["newPage", "page.ServeHTTP"]), ("exact", ["newExact", "page.ServeHTTP"]), ("made", ["inner", "inner.func1", "store.made"]), ("list", ["store.list"]),
          ("first", ["first.handler", "newPage", "page.ServeHTTP"]), ("second", ["planHandler", "planHandler.func1", "second.handler"])] do
        let r ← k.run (ask s!"GET /api/{op}" ["--json", "--all"])
        let .ok j := Json.parse r.out | throw (.userError r.show)
        expectEq s!"who serves /api/{op}" ((← servers j s!"GET /api/{op}").toArray.qsort (· < ·)).toList (who.map ("shop." ++ ·))
      for name in ["shop.planHandler", "shop.store.Rules"] do
        let r ← k.run (ask name ["--back", "--json", "--all"])
        let .ok j := Json.parse r.out | throw (.userError r.show)
        reaches j "operation:GET /api/plan"; reaches j "operation:GET /api/wrapped"; reaches j "operation:GET /api/second"
      -- `main` hands each request to its own router. That is followed as code, so it is a way and no open place.
      let j ← k.answer 0 (ask "shop.newPage" ["--back"])
      reaches j "code:shop.main"; reaches j "operation:GET /api/page"; noReach j "operation:GET /api/plan"
      reaches (← k.answer 0 (ask "shop.check" ["--back"])) "code:shop.main"
    let p ← c.copy "shop" (c.cli / "CliTest/testdata/routes")
    p.case "the router of Go says the same" do compare p servers ask ofGo
    p.case "a number in a path" do
      -- `fmt.Sprintf("/v%d/%s", 2, "b")`: no value of a number is kept, so this path is not known, but for its end.
      openFor (← p.answer 3 (ask "GET /v2/b")) "server.go:65 serves a path that is computed"
    p.case "a route that the router around it never reaches" do
      expect "Go does not serve it" (has (← must p.dir "go" #["run", ".", "GET /other"]) "404")
      -- No operation has its path. It is code behind the routers all the same: of what comes to `/inner/` and of what goes through `auth`, a walk does not know the path.
      let j ← p.answer 3 (ask "shop.hidden" ["--back"])
      openFor j "server.go:80 sends an HTTP request whose operation is not known"
      expectEq "only the places of routers" ((← reached j).filter (has · "operation:")).mergeSort ["operation:* /api/v1/{**}", "operation:* /inner/{**}"]
    p.case "from the code back to the operation" do
      -- `main` sends requests to its own server, and which ones is not known.
      let j ← p.answer 3 (ask "api.API.get" ["--back"])
      openFor j "server.go:80 sends an HTTP request whose operation is not known"
      reaches j "operation:GET /api/v1/items/{}"; reaches j "code:shop.main"
      -- `auth` stands around the outer router and around this one. Each gets only its own requests: no name of the one has the path of the other, and none has a `{prefix}`.
      expectEq "its route, and the place of its router" ((← reached j).filter (has · "operation:")).mergeSort ["operation:* /api/v1/{**}", "operation:GET /api/v1/items/{}"]
    p.case "a computed path is a hole with its place" do
      openFor (← p.answer 3 (ask "shop.b" ["--back"])) "server.go:67 serves a path that is computed"
      -- Its last part is known, and this operation has another one. Only what runs around the handler is not.
      let r ← p.run (ask "* /table/a"); r.says ["missing: none\n"]
    p.case "a package that does not compile" do
      p.write "api/late.go" "package api\n\nvar late int = \"\"\n"
      openFor (← p.answer 3 (ask "* /table/a")) "does not compile"
    p.case "a package that puts the router of another one below a path, and that does not compile" do
      p.edit "server.go" "\t\"net/http\"\n" ""
      openFor (← p.answer 3 (ask "api.API.list" ["--back"])) "does not compile"
    let odd ← c.copy "odd" (c.cli / "CliTest/testdata/odd")
    odd.case "a route that is easy to take for another one is right or a hole" do
      let paths := ["literal", "filled", "replaced", "second", "set", "bare", "pre/x", "sa/1", "sb/2", "e/a:b", "e/a%2Fb", "old/rw", "kept/st", "after", "key", "self",
        "first", "unset", "pre/bare", "1", "sa/2", "sb/1", "rw", "st", "slash/sl", "before"]
      let said := (← must odd.dir "go" (#["run", "."] ++ (paths.map ("GET /" ++ ·)).toArray)).splitOn "\n"
      -- What is listed today and does not answer. The exact rule has no order of statements, so what is set twice has both values, and what is read in a loop goes with each of its
      -- neighbours. This is no wrong "no", and it is here so that the check fails if one comes or goes. Each line says what has two values, or what nobody follows.
      let also := [("literal", "odd.h2"), ("filled", "odd.h1"),                          -- the handlers of one map, which a function fills
        ("replaced", "odd.h2"), ("second", "odd.h1"), ("first", "odd.h1"), ("first", "odd.h2"),   -- the rows of a list, one of them replaced
        ("unset", "odd.h1"),                                                             -- a text that is set through its address
        ("pre/bare", "odd.h1"), ("1", "odd.h1"), ("sa/2", "odd.h2"), ("sb/1", "odd.h1"), -- a field of two servers of one type, or one that is set later
        ("before", "odd.h2"),                                                            -- a variable that a closure sets
        ("slash/sl", "odd.h1"),                                                          -- a path that what stands around the router changes
        ("self", "odd.h1")]                                                              -- what answers itself also hands on to the router
      let handlers ← ["odd.h1", "odd.h2"].mapM fun h => return (h, (← odd.run (ask h ["--back", "--all"])).out)
      for path in paths do
        let some who := said.findSome? fun l => (l.dropPrefix? s!"GET /{path}\t").map (·.copy) | throw (.userError s!"no answer for {path}: {said}")
        for (h, out) in handlers do
          let linked := (out.splitOn "\n").any fun l => has (l ++ " ") s!"operation * /{path} "
          let wider := path.startsWith "old/" && has out "operation * /old/{**} "
          -- Who answers is said, and nobody else is but for `also`. This asks for more than before, when most of these paths were only wanted to be not known: Go says who answers, an open
          -- place is not enough, and each handler that does not answer fails the check.
          if h == who then expect s!"/{path}: Go says {h}" (linked || wider) out
          else expect s!"/{path} and {h}: Go says {who}" (linked == also.contains (path, h)) out
      reaches (← odd.answer 3 (ask "* /self")) "code:odd.h2"
    let q ← c.copy "others" (c.cli / "CliTest/testdata/routers")
    q.case "chi, gorilla, gin, echo and the router of Prometheus say the same" do compare q servers ask ofOthers
    q.case "one function around many routers" do
      for name in ["shop.deep", "shop.health", "shop.one", "shop.files"] do noReach (← q.answer 0 (ask name ["--back"])) "{prefix}"
    q.case "what a router runs around each handler" do
      -- It is a step on the way, and the handler alone serves the operation.
      let j ← q.answer 0 (ask "GET /chi/health"); reaches j "code:shop.log.func1"; expectEq "who serves" (← servers j "GET /chi/health") ["shop.health"]
    q.case "a router that is not known where the path is registered" do
      q.write "late.go" "package main\n\nimport (\n\t\"net/http\"\n\n\t\"github.com/go-chi/chi/v5\"\n)\n\nfunc late(http.ResponseWriter, *http.Request) {}\n\nfunc Late(r chi.Router) { r.Get(\"/late\", late) }\n"
      -- Only code outside of the project can give the router, so this is no open place: the operation says that something stands in front, and the answer that somebody else calls it.
      let j ← q.answer 0 (ask "shop.late" ["--back"]); reaches j "operation:GET /{prefix}/late"
      expect "who else can call it" ((← texts j "unless").contains "late.go:11 nothing that was read calls this") s!"{← texts j "unless"}"
    let mods := c.cli / "CliTest/testdata/routers"
    let e ← c.project "inside" [("go.mod", ← IO.FS.readFile (mods / "go.mod")), ("go.sum", ← IO.FS.readFile (mods / "go.sum")),
      ("main.go", ← IO.FS.readFile (c.cli / "CliTest/testdata/inside/main.go"))]
    let t ← c.copy "made" (c.cli / "CliTest/testdata/made")
    t.case "a request that a test makes is a doubt only if a router gets it that nobody reads" do
      let j ← t.answer 0 (ask "p.own"); reaches j "code:p.one"
      let why (at' : String) := s!"{at'} makes a request with httptest.NewRequest, and what serves it is not known"
      openFor (← t.answer 3 (ask "p.strange")) (why "p/p.go:22")
      -- Behind a helper, and with another context.
      openFor (← t.answer 3 (ask "q.behind")) (why "q/q.go:17")
    e.case "a router inside a struct, and a route that is registered by an interface on it" do compare e servers ask [("GET /in/a", "* /in/a"), ("GET /c/b", "GET /c/b")]
    let reader := (c.cli / ".lake/build/bin/mitos-rows").toString
    let shapes := (c.tmp / "shapes").toString
    discard <| must (c.cli / "CliTest/testdata/shapes") "go" #["build", "-o", shapes, "shapes.go"]
    let project (name code : String) : CheckM Project := do
      c.project name [("go.mod", ← IO.FS.readFile (mods / "go.mod")), ("go.sum", ← IO.FS.readFile (mods / "go.sum")), ("main.go", code)]
    let given ← project "snippets" (← IO.FS.readFile (c.cli / "CliTest/testdata/snippets/main.go"))
    given.case "a path never gets the handler of another one" do
      let r ← exec given.dir shapes (#["check", given.dir.toString, reader] ++ ofSnippets); r.code? 0; r.says ["62 right, 0 behind a hole, 25 too wide, 0 silent"]
    let corners ← project "corners" (← IO.FS.readFile (c.cli / "CliTest/testdata/corners/main.go"))
    corners.case "a known value decides, and what is not followed is a hole" do
      let r ← exec corners.dir shapes (#["check", corners.dir.toString, reader] ++ ofCorners); r.code? 0; r.says ["35 right, 1 behind a hole, 53 too wide, 0 silent"]
    let around ← project "around" (← IO.FS.readFile (c.cli / "CliTest/testdata/around/main.go"))
    around.case "one function that stands around the handlers of many routes" do
      let paths := (List.range 13).map fun i => s!"/{i + 1}"
      let said := (← must around.dir "go" (#["run", "."] ++ paths.toArray)).splitOn "\n"
      for (path, i) in paths.zipIdx 1 do
        let some ran := said.findSome? fun l => (l.dropPrefix? (path ++ " ")).map (·.copy.splitOn " ") | throw (.userError s!"nobody answered {path}: {said}")
        let j ← around.answer 0 (ask (if i < 12 then s!"* {path}" else s!"GET {path}"))
        -- All that really ran.
        for f in ran do reaches j s!"code:shop.{f}"
        -- No handler of another route, where each call on the way says which one it hands on to. `inner` does it in a closure, `mw` has it in a field, and `keep` in a variable of all.
        unless [2, 3, 4, 5, 9, 10].contains i do for k in List.range' 1 13 do if k != i then noReach j s!"code:shop.h{if k < 10 then "0" else ""}{k}"
      let r ← around.run (ask "shop.deny" ["--back", "--all"]); r.says ["operation * /1 ", "operation GET /12 "]; r.silent "operation * /7 "
    -- The repository of a router, which has its own code and its own pages.
    let own ← c.project "chi" [("go.mod", "module github.com/go-chi/chi/v5\n\ngo 1.24\n"), ("mux.go", "package chi\n\nimport \"net/http\"\n\ntype Mux struct{ all map[string]http.HandlerFunc }\n\nfunc NewRouter() *Mux { return &Mux{all: map[string]http.HandlerFunc{}} }\n" ++
      "func (m *Mux) Get(path string, h http.HandlerFunc)  { m.add(path, h) }\nfunc (m *Mux) add(path string, h http.HandlerFunc) { m.all[path] = h; checked() }\nfunc checked()                                      {}\n"),
      ("pages/pages.go", "package pages\n\nimport (\n\t\"net/http\"\n\n\t\"github.com/go-chi/chi/v5\"\n)\n\nfunc a(http.ResponseWriter, *http.Request) {}\nfunc b(http.ResponseWriter, *http.Request) {}\n\nfunc Pages() { r := chi.NewRouter(); r.Get(\"/a\", a); r.Get(\"/b\", b) }\n")]
    own.case "the package of a router itself" do
      let ops := ((← own.run (ask "pages.a" ["--back", "--all"])).out.splitOn "\n").filter (has · "operation GET")
      expect "only its own path" (ops.length == 1 && ops.all fun l => l.trimAscii.copy.startsWith "operation GET /" && has l "/a ") (toString ops)
      -- What the row says stands next to the code, and not in its place.
      reaches (← own.answer 0 (ask "pages.Pages")) "code:v5.checked"
    -- Longer runs are by hand, with other seeds (`testdata/shapes/shapes.go`).
    -- What is silent fails. What is listed too much is a number that has to stay, since the exact rule has no order of statements and no pairs: a variable that is set twice, the
    -- rows of a list that a loop reads, and a helper that two callers share have all their values together.
    for (seed, wide) in [("1", "1 behind a hole, 249 too wide"), ("2", "4 behind a hole, 289 too wide")] do
      let p ← project s!"shapes{seed}" (← must c.tmp shapes #["write", seed, "50"])
      p.case s!"programs that a seed makes, {seed}" do
        let r ← exec p.dir shapes #["check", p.dir.toString, reader]; r.code? 0; r.says [wide ++ ", 0 silent or not known"]
    let g ← c.copy "gateway" (c.cli / "CliTest/testdata/gateway")
    g.write "mitos.toml" "use = [\"grpc\"]\n\n[[wire]]\nfrom = \"operation\"\nfollow = \"forwards\"\nto = \"operation\"\n"
    g.commit
    g.case "a gateway of gRPC calls the same operations" do
      -- The handler that was generated sends the operation. What the server really got is among them, and not one of a neighbour.
      let requests := [("GET /v1/health/a", "GET /v1/health/{}", "grpc.health.v1.Health/List"), ("GET /v1/shelves/3/health", "GET /v1/shelves/{}/health", "grpc.health.v1.Health/List"),
        ("POST /v1/health:all", "POST /v1/health:all", "twin.v1.Items/Get"),
        -- Two services that have the same method.
        ("GET /v1/items/3", "GET /v1/items/{}", "twin.v1.Orders/Get"), ("GET /v1/orders/3", "GET /v1/orders/{}", "twin.v1.Items/Get")]
      let said := (← must g.dir "go" (#["run", "."] ++ (requests.map (·.1)).toArray)).splitOn "\n"
      for (request, op, other) in requests do
        let some who := said.findSome? fun l => (l.dropPrefix? (request ++ "\t")).map (·.copy) | throw (.userError s!"nobody answered {request}: {said}")
        let j ← g.answer 0 ["ask", op]
        reaches j s!"operation:{who}"; noReach j s!"operation:{other}"
      compare g servers (["ask", ·]) [("GET /v1/version/x", "GET /v1/version/{}")]
      -- The function that nothing calls registers nothing.
      reaches (← g.answer 0 ["ask", "GET /v1/health/{}"]) "code:shop.health.Check"
    g.case "a path of a gateway that is computed" do
      g.edit "gen/health.pb.gw.go" "[]string{\"v1\", \"health\"}, \"all\"" "words, \"\""
      g.append "gen/health.pb.gw.go" "\nvar words = []string{\"v1\", \"health\"}\n"
      -- A list in a variable is followed.
      reaches (← g.answer 0 ["ask", "POST /v1/health"]) "operation:grpc.health.v1.Health/List"
      g.edit "gen/health.pb.gw.go" "{\"v1\", \"health\"}\n" "{\"v1\", string(word)}\n\nvar word = []byte(\"health\")\n"
      openFor (← g.answer 3 ["ask", "grpc.health.v1.Health/List", "--back"]) "gen/health.pb.gw.go:85 serves a path that is computed"

end CliTest.Suite
