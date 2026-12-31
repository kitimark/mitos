module

public import CliTest.Suite.Grpc

public section

/-!
Which HTTP operation a handler serves, in Go (`readers/go/routes.go`).

`testdata/direct` is a program that registers routes, and that answers a request which stands in its arguments: each handler writes its own name. So the router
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

end CliTest.Suite
