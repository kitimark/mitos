module

public import CliTest.Suite.Grpc

public section

/-!
Which HTTP operation a handler serves, in Go (`readers/go/routes.go`).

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
private def compare (p : Project) (links : Json → String → IO (List String)) (ask : String → List String) (requests : List (String × String)) : CheckM Unit := do
  let said := (← must p.dir "go" (#["run", "."] ++ (requests.map (·.1)).toArray)).splitOn "\n"
  for (request, op) in requests do
    let some who := said.findSome? fun l => (l.dropPrefix? (request ++ "\t")).map (·.copy) | throw (.userError s!"nobody answered {request}: {said}")
    let r ← p.run (ask op ++ ["--json"])
    let .ok j := Json.parse r.out | throw (.userError r.show)
    expectEq s!"{op} for {request}" (← links j op) [who]

/-- Routes whose path and handler stand at the call. -/
private def direct : List (String × String) := [
  ("GET /items", "GET /items"), ("GET /v1/items/7", "GET /v1/items/{}"), ("GET /files/a/b", "* /files/{**}"), ("GET /page", "* /page"), ("GET /first", "* /first"), ("GET /second", "* /second")]

/-- Those of a helper, a table, a map and an interface. -/
private def ofValues : List (String × String) :=
  ["/here", "/v1/one", "/v1/two", "/v2/one", "/index/one", "/index/two", "/map/one", "/map/two", "/part/a", "/part/b", "/late/one", "/late/two"].map fun p => ("GET " ++ p, "* " ++ p)

private def ofGo : List (String × String) := [
  ("GET /web/home", "* /web/home"), ("GET /web/about", "* /web/about"), ("GET /exact/", "* /exact"), ("GET /page", "* /page"), ("PUT /made", "* /made"),
  ("GET /table/a", "* /table/a"), ("GET /table/b", "* /table/b"), ("GET /inner/x", "* /inner/x"), ("GET /v2/b", "* /v2/b"),
  ("GET /static/a/b", "* /static/{**}"), ("GET /static/", "* /static"),
  ("GET /api/v1/items", "GET /api/v1/items"), ("POST /api/v1/items", "POST /api/v1/items"), ("GET /api/v1/items/7", "GET /api/v1/items/{}"),
  ("DELETE /api/v1/items/7", "DELETE /api/v1/items/{}"), ("GET /api/v1/items/7/files/a/b", "GET /api/v1/items/{}/files/{**}"),
  ("GET /api/v1/stats", "* /api/v1/stats"), ("GET /api/v1/health", "* /api/v1/health")]

end Routes

open Routes in
def routes : Suite where
  name := "Routes"
  run c := do
    let ask (name : String) (more : List String := []) : List String := ["ask", name, "--use", "grpc"] ++ more
    let d ← c.copy "direct" (c.cli / "CliTest/testdata/direct")
    d.case "a path and a handler that stand at the call" do
      compare d servers ask direct
      openFor (← d.answer 3 (ask "shop.other" ["--back"])) "main.go:23 serves a path in a router that is not known"
    let v ← c.copy "values" (c.cli / "CliTest/testdata/values")
    v.case "a path and a handler that come from somewhere else" do compare v servers ask ofValues
    let p ← c.copy "shop" (c.cli / "CliTest/testdata/routes")
    p.case "the router of Go says the same" do compare p servers ask ofGo
    p.case "a route that the router around it never reaches" do
      expect "Go does not serve it" (has (← must p.dir "go" #["run", ".", "GET /other"]) "404")
      noReach (← p.answer 0 (ask "shop.hidden" ["--back"])) "operation:"
    p.case "from the code back to the operation" do
      let j ← p.answer 0 (ask "api.API.get" ["--back"])
      reaches j "operation:GET /api/v1/items/{}"; reaches j "code:shop.main"
      expectEq "one operation" ((← reached j).filter (has · "operation:")).length 1
    p.case "a computed path is a hole with its place" do
      openFor (← p.answer 3 (ask "shop.b" ["--back"])) "server.go:67 serves a path that is computed"
      -- Its last part is known, and this operation has another one. Only what runs around the handler is not.
      let r ← p.run (ask "* /table/a"); r.says ["missing: none, unless a function that is put around a handler, such as one that checks a login, leads there"]
    p.case "a package that does not compile" do
      p.write "api/late.go" "package api\n\nvar late int = \"\"\n"
      openFor (← p.answer 3 (ask "* /table/a")) "does not compile"
    p.case "a package that puts the router of another one below a path, and that does not compile" do
      p.edit "server.go" "\t\"net/http\"\n" ""
      openFor (← p.answer 3 (ask "api.API.list" ["--back"])) "does not compile"
    p.case "the paths of `http.ServeMux`" do
      let dir := c.tmp / "paths"
      IO.FS.createDirAll dir
      IO.FS.writeFile (dir / "go.mod") "module paths\n\ngo 1.26\n"
      IO.FS.writeFile (dir / "routepath.go") (← IO.FS.readFile (c.cli / "readers/go/routepath.go"))
      IO.FS.writeFile (dir / "routepath_test.go") ((← p.read "paths.go.txt") ++ "\nfunc last(name string) string { return name }\n")
      let r ← exec dir "go" #["test", "-count=1", "."]; r.code? 0
    let odd ← c.copy "odd" (c.cli / "CliTest/testdata/odd")
    odd.case "a route that is easy to take for another one is right or a hole" do
      let paths := ["literal", "filled", "replaced", "second", "set", "bare", "pre/x", "sa/1", "sb/2", "e/a:b", "e/a%2Fb", "old/rw", "kept/st", "after", "key", "self",
        "first", "unset", "pre/bare", "1", "sa/2", "sb/1", "rw", "st", "slash/sl", "before"]
      let said := (← must odd.dir "go" (#["run", "."] ++ (paths.map ("GET /" ++ ·)).toArray)).splitOn "\n"
      let handlers ← ["odd.h1", "odd.h2"].mapM fun h => return (h, (← odd.run (ask h ["--back", "--all"])).out)
      for path in paths do
        let some who := said.findSome? fun l => (l.dropPrefix? s!"GET /{path}\t").map (·.copy) | throw (.userError s!"no answer for {path}: {said}")
        for (h, out) in handlers do
          let linked := (out.splitOn "\n").any fun l => has (l ++ " ") s!"operation * /{path} "
          if ["bare", "pre/x", "sa/1", "sb/2", "e/a:b", "key"].contains path then expect s!"/{path} and {h}: Go says {who}" (linked == (h == who)) out
          else expect s!"/{path} is not known, so it leads nowhere" (!linked) out
      for (h, lines) in [("odd.h1", [62, 67, 77, 80, 85, 88]), ("odd.h2", [56, 62, 94])] do
        let j ← odd.answer 3 (ask h ["--back"])
        for n in lines do openFor j s!"main.go:{n} serves a path that is computed"
      openFor (← odd.answer 3 (ask "odd.bySelf.ServeHTTP" ["--back"])) "looks at the path of a request by itself"
    let reader := (c.tmp / "routes-reader").toString
    discard <| must (c.cli / "readers/go") "go" #["build", "-o", reader, "."]
    let shapes := (c.tmp / "shapes").toString
    discard <| must (c.cli / "CliTest/testdata/shapes") "go" #["build", "-o", shapes, "shapes.go"]
    let project (name code : String) : CheckM Project := do
      c.project name [("go.mod", "module shop\n\ngo 1.26\n"), ("main.go", code)]
    -- Longer runs are by hand, with other seeds (`testdata/shapes/shapes.go`).
    for seed in ["1", "2"] do
      let p ← project s!"shapes{seed}" (← must c.tmp shapes #["write", seed, "50"])
      p.case s!"programs that a seed makes, {seed}" do
        let r ← exec p.dir shapes #["check", p.dir.toString, reader]; r.code? 0; r.says ["0 wrong or silent"]

end CliTest.Suite
