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

`mitos-gate units plan` lists what each unit of the current checkout declares, for `MitosGate.UnitView`,
and `mitos-gate units run <unit> <command>..` runs a command with only that unit's files.
-/

namespace MitosGate.UnitsCli

open Workflow.UnitCache Workflow.Units

/-- A checkout with a node for every file, command and unit. -/
def graph (root : System.FilePath) : IO Checkout := do
  let c ← read root sources
  return { c with nodes := (nodes c.paths).foldl (fun m (name, x) => m.insert name x) c.nodes }

/-- Write the plan of each unit of the checkout at `root`. A lane has deleted the files it does not read.
Those count as files without imports here, and the view leaves them out. A unit with a stale declaration
gets no plan, so it cannot start (`UnitView.read`). -/
def writePlans (root : System.FilePath) : IO Unit := do
  let c ← graph root
  let nodes := (c.paths ++ c.paths.map textOf).foldl (·.insertIfNew · ⟨"missing", "", []⟩) c.nodes
  let write (unit : String) (items : List UnitView.Item) : IO Unit := do
    let file := UnitView.planFile root unit
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file (String.join (items.map (·.render ++ "\n")))
  if ← (UnitView.planDir root).pathExists then IO.FS.removeDirAll (UnitView.planDir root)
  for u in units c.paths do
    let some i := input nodes.size (nodes[·]?) (unitName u.name)
      | IO.eprintln (ciLine s!"no plan for {u.name}: it declares something that does not exist"); continue
    write u.name (plan c.paths i ++ if building.contains u.name then [.builds] else [])
  for u in always do write u [.whole]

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
  | ["plan"] => writePlans "."; return 0
  | "run" :: unit :: cmd :: args =>
    UnitView.within "." unit fun _ view => do
      let words := view ++ #[cmd] ++ args
      let child ← IO.Process.spawn { cmd := words[0]!, args := words.drop 1 }
      child.wait
  | _ => IO.eprintln usage; return 2

end MitosGate.UnitsCli
