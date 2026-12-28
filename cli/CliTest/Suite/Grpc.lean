module

public import CliTest.Kit

public section

/-! `mitos ask` over gRPC: a client in one Go module, its server in another, and the contract in a third. -/

namespace CliTest
open Lean (Json)

/-- The Go projects that the oracles of the repository use too. -/
def Context.shop (c : Context) : IO Project := c.copy "shop" (c.cli / ".." / "eval/oracle/trace/testdata/status/repos")

/-- What an answer reached, as `kind:name`. -/
def reached (j : Json) : IO (List String) := do (← items j "reached").mapM fun x => return s!"{← text x "kind"}:{← text x "name"}"

def reaches (j : Json) (want : String) : CheckM Unit := do
  let all ← reached j; expect s!"reaches {want}" (all.contains want) s!"{all}"

def noReach (j : Json) (part : String) : CheckM Unit := do
  let all ← reached j; expect s!"does not reach {part}" (!all.any (has · part)) s!"{all}"

/-- One step of the walk leads to `to` at this place. -/
def step (j : Json) (to place : String) : CheckM Unit := do
  let hops ← (← items j "hops").mapM fun h => return (← text (← key h "to") "name", ← text h "at")
  expect s!"a step to {to} at {place}" (hops.contains (to, place)) s!"{hops}"

namespace Suite

def grpc : Suite where
  name := "Grpc"
  run c := do
    let p ← c.shop
    p.case "forward" do
      let args := ["ask", "checkout.main", "--use", "grpc"]
      let j ← p.answer 0 args
      reaches j "operation:mitos.status.v1.Status/Check"
      step j "status/internal/handler.Status.Check" "status/internal/handler/status.go:13"
      -- `ready` also calls a `Check` that has nothing to do with gRPC. It is reached, and leads to no operation.
      reaches j "code:checkout/cmd/checkout.basket.Check"
      let senders ← (← items j "hops").filterMapM fun h => do
        if (← text h "rel") == "sends" then return some (← text (← key h "from") "name")
        return none
      -- Three modules read the contract, and each link of it is one step.
      let hops ← (← items j "hops").mapM fun h => return (← text (← key h "from") "name", ← text h "rel", ← text (← key h "to") "name")
      expectEq "no step is there twice" hops.length hops.eraseDups.length
      expectEq "only the client sends" senders.eraseDups ["contracts/gen/statusv1.statusClient.Check"]
      let r ← p.run args; r.code? 0
      r.says ["COMPLETE", "operation mitos.status.v1.Status/Check", "=> status/internal/handler.Status.Check  status/internal/handler/status.go:13"]
    p.case "backward" do
      let j ← p.answer 0 ["ask", "Status/Check", "--back", "--use", "grpc"]
      step j "checkout/cmd/checkout.ready" "checkout/cmd/checkout/main.go:26"; reaches j "code:checkout/cmd/checkout.main"
    p.case "whether one leads to the other" do
      let r ← p.run ["ask", "checkout.main", "--to", "Status/Check", "--use", "grpc"]; r.code? 0
      r.says ["YES: code checkout/cmd/checkout.main leads to operation mitos.status.v1.Status/Check in ", "checkout/cmd/checkout/main.go:26\n      "]
      let r ← p.run ["ask", "Status/Check", "--to", "checkout.main", "--use", "grpc"]; r.code? 0; r.says ["NO, given Go's type checker"]
    p.case "names" do
      let r ← p.run ["ask", "Check", "--use", "grpc"]; r.code? 1 "a name of many things"
      r.says ["code:checkout/cmd/checkout.basket.Check", "operation:mitos.status.v1.Status/Check"]
      let r ← p.run ["ask", "nope", "--use", "grpc"]; r.code? 1 "no such name"; r.says ["nothing is named nope"]
    p.case "wirings" do
      let r ← p.run ["ask", "main"]; r.code? 1 "none"; r.says ["nothing says how this project is wired"]
      let r ← p.run ["ask", "main", "--use", "soap"]; r.code? 1 "an unknown one"; r.says ["Mitos has grpc"]

end CliTest.Suite
