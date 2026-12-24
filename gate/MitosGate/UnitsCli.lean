module

public import MitosGate.Workflow.UnitCache.Read
public import MitosGate.Workflow.Units

@[expose] public section

/-!
`mitos-gate units report <base> <head>`: the units of two checkouts, by the table of this binary, and
which of them have the same key in both. CI builds the binary from the base commit. It reads files of
the head and runs none.

`mitos-gate units check <checkout>` fails when a suite has no row in the table, or a row is stale. `prove`
runs it on every pull request, because one that skips the lanes of `lake test` can add a mutant suite.
-/

namespace MitosGate.UnitsCli

open Workflow.UnitCache Workflow.Units

/-- A checkout with a node for every file, command and unit. -/
def graph (root : System.FilePath) : IO Checkout := do
  let c ← read root sources
  return { c with nodes := (nodes c.paths).foldl (fun m (name, x) => m.insert name x) c.nodes }

/-- The key of each of `us` that has one, by the unit's name. -/
def keys (c : Checkout) (us : List Entry) : IO (Std.HashMap String String) := do
  let tasks ← us.mapM fun u => return (u.name, ← IO.asTask (keyOf c.nodes (unitName u.name)))
  let mut found := {}
  for (name, task) in tasks do
    if let some k ← IO.ofExcept (← IO.wait task) then found := found.insert name k
  return found

def cli (args : List String) (usage : String) : IO UInt32 := do
  match args with
  | ["check", root] =>
    let found := problems ((← trackedFiles root).map (·.2))
    for p in found do IO.eprintln (ciLine p)
    if !found.isEmpty then
      IO.eprintln "The table of CI units is gate/MitosGate/Workflow/Units.lean (plan/ci-cache.md, Units)."
    return if found.isEmpty then 0 else 1
  | ["report", base, head] =>
    let head ← graph head
    let us := units head.paths
    let new ← keys head us
    let old ← keys (← graph base) us
    for l in report us (same (old[·]?) (new[·]?) us) (us.filter fun u => !new.contains u.name) do
      IO.println (ciLine l)
    return 0
  | _ => IO.eprintln usage; return 2

end MitosGate.UnitsCli
