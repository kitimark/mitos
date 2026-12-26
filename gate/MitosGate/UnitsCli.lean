module

public import MitosGate.Workflow.UnitCache.Read
public import MitosGate.Workflow.Units
public import MitosGate.Workflow.UnitShadow
public import MitosGate.Workflow.UnitSkip

@[expose] public section

/-!
`mitos-gate units report <base> <head>`: the units of two checkouts, by the table of this binary, and
which of them have the same key in both. CI builds the binary from the base commit. It reads files of
the head and runs none.

`mitos-gate units skip <ledger> <now> <base> <head>` lists the units that a run on `<head>` may skip by the
ledger (`MitosGate.Workflow.UnitSkip`), with the same binary.

`mitos-gate units check <checkout>` fails when a suite has no row in the table, or a row is stale. `prove`
runs it on every pull request, because one that skips the lanes of `lake test` can add a mutant suite.

`mitos-gate units plan` lists what each unit of the current checkout declares, for `MitosGate.UnitView`,
and `mitos-gate units run <unit> <command>..` runs a command with only that unit's files.

`mitos-gate units ledger <now> <old> <new> <missing> (<run> <checkout> <used>)..` makes one update of `main`'s
ledger. The current checkout is `main`, and each `<checkout>` holds the files that the CI run in the file `<run>`
tested. `<used>` is the ledger that the run skipped units by, or `-` when it skipped none. The file `<missing>` gets the units with a key and no receipt, one on each line.

`mitos-gate units shadow <ledger> <out> <run> <checkout> <used>` writes to `<out>` what a cache of every unit would
skip in the run by the ledger, and which failed jobs ran such a unit (`MitosGate.Workflow.UnitShadow`).
-/

namespace MitosGate.UnitsCli

open Workflow Workflow.UnitCache Workflow.Units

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

/-- The names and keys of the units of `c`, for the ledger. -/
def named (c : Checkout) (wanted : String → Bool := fun _ => true) : IO (List (String × String)) := do
  let us := (units c.paths).filter (wanted ·.name)
  let ks ← keys c us
  return us.filterMap fun u => (ks[u.name]?).map (u.name, ·)

/-- The ledger in a file, or nothing when it does not read. A file that is no UTF-8 does not read either. -/
def readLedger (file : System.FilePath) : IO (Option (List Ledger.Receipt)) := do
  return (String.fromUTF8? (← IO.FS.readBinFile file)).bind Ledger.read

def ledgerOf (file : System.FilePath) : IO (List Ledger.Receipt) := do
  let some ledger ← readLedger file | throw <| IO.userError s!"{file} does not read as a ledger"
  return ledger

/-- A CI run with the units of the files it tested, by name and key, and those of them that ran. -/
structure Tested where
  run : LaneResults.Run
  units : List (String × String)
  ran : List (String × String)

def tested : List String → IO (List Tested)
  | [] => return []
  | run :: root :: used :: rest => do
    let some r := LaneResults.Run.read (← IO.FS.readFile run)
      | throw <| IO.userError s!"{run} is not the text of a CI run"
    let us ← named (← graph root)
    let ran ← if used == "-" then pure us else pure (UnitSkip.ran (← ledgerOf used) us)
    return ⟨r, us, ran⟩ :: (← tested rest)
  | run :: _ => throw <| IO.userError s!"no checkout and ledger are given for {run}"

/-- The units that a run on `head` may skip. When the command `units` differs between the two checkouts, or has no
key, it skips none. Only a unit with a receipt needs a key. -/
def skips (now : Nat) (ledger : List Ledger.Receipt) (base head : Checkout) : IO (List String) := do
  let name := commandName "units"
  let old ← keyOf base.nodes name
  let new ← keyOf head.nodes name
  return UnitSkip.skips now (old.isSome && old == new) ledger
    (← named head fun n => UnitSkip.canSkip n && ledger.any (·.unit == n))

/-- What a cache of every unit would skip in the run by the ledger `old`, and which jobs that ran such a unit failed. -/
def shadow (old out : System.FilePath) (run : List String) : IO Unit := do
  let ledger ← ledgerOf old
  let lines := (← tested run).map fun t => UnitShadow.line t.run t.units (Ledger.held t.run.time ledger t.units) t.ran
  IO.FS.writeFile out (String.join (lines.map (· ++ "\n")))

/-- One update of the ledger. An old one that is missing or does not read counts as empty. -/
def updateLedger (now : Nat) (old new missing : System.FilePath) (runs : List String) : IO Unit := do
  let kept ← if ← old.pathExists then
      match ← readLedger old with
      | some l => pure l
      | none => IO.println "The old ledger does not read, so this one starts empty.\n"; pure []
    else pure []
  let main ← graph "."
  let us ← named main
  let runs ← tested runs
  let passes := runs.flatMap fun t => LaneResults.passes t.run t.ran
  let failed := runs.flatMap fun t => t.ran.filter fun u => LaneResults.failed t.run u.1
  let next := Ledger.settle now us failed kept passes
  IO.FS.writeFile new (Ledger.render next)
  -- A unit with no key can get no receipt, so no run is asked for it.
  IO.FS.writeFile missing (String.join ((Ledger.missing us next).map (· ++ "\n")))
  let entries := units main.paths
  let keyless := (entries.map (·.name)).filter fun n => !us.any (·.1 == n)
  for l in LaneResults.report entries keyless next (Ledger.refuted now failed (passes ++ kept)) do
    IO.println (ciLine l)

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
  | ["skip", ledger, now, base, head] =>
    let some now := Base.Text.parseNatStr now | IO.eprintln usage; return 2
    for n in ← skips now (← ledgerOf ledger) (← graph base) (← graph head) do IO.println (ciLine n)
    return 0
  | "ledger" :: now :: old :: new :: missing :: runs =>
    let some now := Base.Text.parseNatStr now | IO.eprintln usage; return 2
    updateLedger now old new missing runs
    return 0
  | ["shadow", ledger, out, run, checkout, used] => shadow ledger out [run, checkout, used]; return 0
  | ["plan"] => writePlans "."; return 0
  | "run" :: unit :: cmd :: args =>
    UnitView.within "." unit fun _ view => do
      let words := view ++ #[cmd] ++ args
      let child ← IO.Process.spawn { cmd := words[0]!, args := words.drop 1 }
      child.wait
  | _ => IO.eprintln usage; return 2

end MitosGate.UnitsCli
