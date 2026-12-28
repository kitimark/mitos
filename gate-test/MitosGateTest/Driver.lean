module

public import MitosGate.Parallel
public import MitosGate.SuitesRecord
public import MitosGateTest.Plan
public import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The `lake test` driver. `MitosGateTest.Main` runs it on the suites that `MitosGateTest.Discover`
loads, and `Suite.Driver` runs it on suites of its own. It starts the selected suites in the order
of their source paths, at most `--jobs` at once, each as soon as a worker is free
(`MitosGate.Parallel.runJobs`). It prints each suite's log in that order, as soon as the suite and
every suite before it have ended, and exits 0 only when every check of every selected suite passed.
With `--record-dir DIR` it also writes `DIR/record.tsv`, rendered by `SuitesRecord.renderRecord`,
and one `NNN.log` per suite, for `mitos-gate suites verify --prefix lean-tests` in CI's `prove` job.

What it prints and records is `collate`'s list: each selected suite once, in the order of their
paths, with the run its own task gave back (`collate_suites`, `collate_ok`, `collate_passed`,
`report_sorted`). `runJobs`' own theorems (`MitosGate.Parallel.program_spec`, `ok_spec`,
`assemble_sound`) say that the schedule starts each suite once and gives back each run at the
suite's own index.
-/

namespace MitosGateTest.Driver

open MitosGate MitosGate.SuitesRecord MitosGate.IndexMod
open System (FilePath)

/-- What one suite's run gives back: its checks, and when it started and ended (`IO.monoMsNow`). -/
structure Ran where
  results : Array CheckResult
  startMs : Nat
  endMs : Nat
  deriving Lean.ToJson, Lean.FromJson

/-- Run one suite. An exception it throws becomes a failed check, and a suite that records no
check fails. -/
def runSuite (ctx : Context) (s : Suite) : IO Ran := do
  let startMs ← IO.monoMsNow
  let act : CheckM Unit := do
    try ctx.withSlot (s.run ctx)
    catch e => expect "the suite runs to its end" false s!"uncaught exception: {e}"
  let ((), rs) ← act.run #[]
  let endMs ← IO.monoMsNow
  let rs := if rs.isEmpty then #[{ name := "the suite records a check", status := .fail, stampMs := endMs }] else rs
  return { results := rs, startMs, endMs }

def passed (rs : Array CheckResult) : Bool := rs.all (·.passed)

/-- The run of a suite whose task gave back no run: one failed check that says why. -/
def lost (why : String) (now : Nat) : Ran :=
  { results := #[{ name := "the suite runs", status := .fail, detail := why }], startMs := now,
    endMs := now }

/-- The run a suite's task gave back, or a failed one when the task threw or gave back nothing. -/
def ranOf (now : Nat) : Option (Except IO.Error Ran) → Ran
  | some (.ok r) => r
  | some (.error e) => lost (toString e) now
  | none => lost "the scheduler gave back no run for the suite" now

/-- Each suite with its run, in the order of `suites`: the run at the suite's own index of `rs`, or a
failed run (`ranOf`). Unlike `List.zip`, it drops no suite when `rs` is short. -/
def collate (suites : List Suite) (rs : Array (Except IO.Error Ran)) (now : Nat) :
    List (Suite × Ran) :=
  suites.mapIdx fun i s => (s, ranOf now rs[i]?)

theorem length_collate (suites : List Suite) (rs : Array (Except IO.Error Ran)) (now : Nat) :
    (collate suites rs now).length = suites.length := by
  simp [collate]

/-- Each suite is reported once, in the order of `suites`. -/
theorem collate_suites (suites : List Suite) (rs : Array (Except IO.Error Ran)) (now : Nat) :
    (collate suites rs now).map Prod.fst = suites := by
  apply List.ext_getElem (by simp [collate])
  intro i _ _
  simp [collate]

/-- A suite's report holds the run its own task gave back. -/
theorem collate_ok {suites : List Suite} {rs : Array (Except IO.Error Ran)} {now i : Nat} {r : Ran}
    (hi : i < (collate suites rs now).length) (h : rs[i]? = some (.ok r)) :
    ((collate suites rs now)[i]).2 = r := by
  simp [collate, h, ranOf]

/-- A suite reads as passed only when its own task gave back a run whose every check passed. -/
theorem collate_passed {suites : List Suite} {rs : Array (Except IO.Error Ran)} {now i : Nat}
    (hi : i < (collate suites rs now).length)
    (hp : passed ((collate suites rs now)[i]).2.results = true) :
    ∃ r, rs[i]? = some (.ok r) ∧ passed r.results = true := by
  simp only [collate, List.getElem_mapIdx] at hp
  cases h : rs[i]? with
  | none => simp [h, ranOf, lost, passed, CheckResult.passed] at hp
  | some e =>
    cases e with
    | error e => simp [h, ranOf, lost, passed, CheckResult.passed] at hp
    | ok r => exact ⟨r, rfl, by simpa [h, ranOf] using hp⟩

/-- Run `suites`, at most `jobs` at once, through `MitosGate.Parallel.runJobs`: they start in the
order of `suites`, each as soon as a worker is free, so a slow suite holds back no worker but its
own. `start` runs one suite. `onReady` gets each suite with its run in the order of `suites`, as soon as the suite and every
suite before it have ended. Returns each suite with its run, in that order (`collate`). -/
def runAll (ctx : Context) (suites : List Suite) (jobs : Nat)
    (onReady : Suite → Ran → IO Unit := fun _ _ => pure ()) (start := runSuite ctx) :
    IO (List (Suite × Ran)) := do
  let rs ← Parallel.runJobs jobs suites start (hooks := { onReady := fun i r => do
    if let some s := suites[i]? then onReady s (ranOf (← IO.monoMsNow) (some r)) })
  return collate suites rs (← IO.monoMsNow)

/-- The suite's log, which `--record-dir` saves. It holds no time, so a rerun of the same suite
writes the same text. -/
def logText (s : Suite) (rs : Array CheckResult) : String :=
  let lines := #[ciLine s!"== {s.path}"] ++ rs.map (·.render) ++
    #[s!"{(rs.filter (·.passed)).size} passed, {(rs.filter (!·.passed)).size} failed"]
  String.intercalate "\n" lines.toList ++ "\n"

/-- Each check with the milliseconds it took: from the previous check's record, or from the
suite's start for the first. A check's time therefore holds the work before it that no check
records. Informational only: no check reads it, and with `--jobs N` suites share the machine. -/
def timed (r : Ran) : Array (CheckResult × Nat) := Id.run do
  let mut prev := r.startMs
  let mut out := #[]
  for c in r.results do
    out := out.push (c, c.stampMs - prev)
    prev := max prev c.stampMs
  return out

/-- `logText` with each check's time, for the console. It is not saved. -/
def consoleText (s : Suite) (r : Ran) : String :=
  let lines := #[ciLine s!"== {s.path}"] ++
    (timed r).map (fun (c, ms) => s!"{c.render}  [{ms} ms]") ++
    #[s!"{(r.results.filter (·.passed)).size} passed, {(r.results.filter (!·.passed)).size} failed" ++
      s!" in {r.endMs - r.startMs} ms"]
  String.intercalate "\n" lines.toList ++ "\n"

/-- How many checks `slowestText` lists. -/
def slowestCount : Nat := 20

/-- The slowest suites and checks of the run, one line each. -/
def slowestText (ran : List (Suite × Ran)) : String :=
  let suites := ran.map fun (s, r) => (s.path, r.endMs - r.startMs)
  let checks := ran.flatMap fun (s, r) => (timed r).toList.map fun (c, ms) => (s!"{s.path}: {c.name}", ms)
  let top (xs : List (String × Nat)) :=
    ((xs.toArray.qsort fun a b => a.2 > b.2).toList.take slowestCount).map fun (n, ms) =>
      ciLine s!"  {ms} ms  {n}"
  String.intercalate "\n" (["mitos-test: slowest suites (ms; informational)"] ++ top suites ++
    ["mitos-test: slowest checks (ms; informational)"] ++ top checks) ++ "\n"

/-- Whether `a`'s path comes before `b`'s, or is the same. -/
def pathLE (a b : Suite) : Bool := decide (a.path ≤ b.path)

/-- The suites in the order of their paths, the order of `mitos-gate suites verify`'s inventory. -/
def sorted (suites : List Suite) : List Suite := suites.mergeSort pathLE

theorem sorted_perm (suites : List Suite) : (sorted suites).Perm suites :=
  List.mergeSort_perm suites pathLE

theorem sorted_pairwise (suites : List Suite) :
    (sorted suites).Pairwise fun a b => a.path ≤ b.path := by
  have h := List.pairwise_mergeSort (le := pathLE)
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b => by
      cases (Std.le_total : a.path ≤ b.path ∨ b.path ≤ a.path) with
      | inl h => simp [pathLE, h]
      | inr h => simp [pathLE, h])
    suites
  exact h.imp fun hab => of_decide_eq_true hab

/-- What the driver prints and records comes in the order of the suites' paths: `run` hands
`execute` the selection of `sorted`, and `collate` keeps its order. -/
theorem report_sorted (suites : List Suite) (pick : Suite → Bool) (sh : Shard)
    (rs : Array (Except IO.Error Ran)) (now : Nat) :
    ((collate (Plan.selectSuites (sorted suites) pick sh) rs now).map Prod.fst).Pairwise
      fun a b => a.path ≤ b.path := by
  rw [collate_suites]
  exact (sorted_pairwise suites).sublist ((byMod_sublist _ _ _).trans List.filter_sublist)

/-- A name given to `--suite` picks the suite whose module is that name, or whose module ends in
it. -/
def named (name : String) (s : Suite) : Bool :=
  s.module.toString == name || s.module.getString! == name

/-- What the driver runs on: the repository root, the suites with the environment they were loaded
from (`Context.program`), and the value of `GITHUB_RUN_ID`. -/
structure Config where
  root : FilePath
  suites : List Suite
  program : Option Lean.Environment := none
  runId : Option String
  /-- How to run one suite. -/
  start : Context → Suite → IO Ran := runSuite

def identity (root : FilePath) (runId : Option String) : IO CheckoutIdentity := do
  let runStr := runId.getD ""
  let commit ← Workspace.git root #["rev-parse", "HEAD"]
  let tree ← Workspace.git root #["rev-parse", "HEAD^{tree}"]
  if hrun : isPosDecimal runStr = true then
    if hc : isLowerHex 40 commit = true then
      if ht : isLowerHex 40 tree = true then
        return ⟨⟨runStr, hrun⟩, ⟨commit, hc⟩, ⟨tree, ht⟩⟩
      else throw <| IO.userError "the checkout has no supported commit/tree identity"
    else throw <| IO.userError "the checkout has no supported commit/tree identity"
  else throw <| IO.userError "GITHUB_RUN_ID is not a positive decimal run id"

def digestOf (root : FilePath) (s : Suite) : IO Sha256Hex := do
  let d ← MitosGate.sha256Hex (← IO.FS.readBinFile (root / s.path))
  if h : isLowerHex 64 d = true then return ⟨d, h⟩
  else throw <| IO.userError s!"invalid sha256 digest for {s.path}"

def row (s : Suite) (digest : Sha256Hex) (exitCode pos : Nat) : IO RecordedRow := do
  let log := logFileName pos
  if hp : isSafeField s.path = true then
    if hl : isSafeField log = true then return ⟨s.path, digest, exitCode, log, hp, hl⟩
    else throw <| IO.userError s!"unsafe log name {log}"
  else throw <| IO.userError s!"unsafe suite path {s.path}"

/-- Run the selection and, with a record directory, write its evidence. The directory must not
exist yet. The identity and the suites' digests are read before the run and again after it, and a
change refuses the record. -/
def execute (ctx : Context) (runId : Option String) (o : Plan.Options) (selected : List Suite)
    (start := runSuite ctx) : IO UInt32 := do
  let shard := o.shard.getD Plan.allShard
  let before ← match o.recordDir with
    | none => pure none
    | some dir =>
      if ← (FilePath.mk dir).pathExists then
        throw <| IO.userError s!"--record-dir {dir} exists; it must be a fresh directory"
      pure (some (← identity ctx.root runId, ← selected.mapM (digestOf ctx.root)))
  let ran ← runAll ctx selected (o.jobs.getD 1) (fun s r => IO.print (consoleText s r)) start
  IO.print (slowestText ran)
  let failed := ran.filter (!passed ·.2.results)
  if let (some dir, some (id, digests)) := (o.recordDir, before) then
    unless (← identity ctx.root runId) == id && (← selected.mapM (digestOf ctx.root)) == digests do
      throw <| IO.userError "the checkout or a suite changed during the run"
    IO.FS.createDir dir
    let mut rows := #[]
    let mut pos := 0
    for ((s, r), d) in ran.zip digests do
      IO.FS.writeFile (FilePath.mk dir / logFileName pos) (logText s r.results)
      rows := rows.push (← row s d (if passed r.results then 0 else 1) pos)
      pos := pos + 1
    let record : ShardRecord := { version := recordVersion, identity := id, shard, rows := rows.toList }
    IO.FS.writeFile (FilePath.mk dir / "record.tmp") (renderRecord record)
    IO.FS.rename (FilePath.mk dir / "record.tmp") (FilePath.mk dir / "record.tsv")
  IO.println s!"mitos-test: {selected.length} suites, {failed.length} failed"
  for (s, _) in failed do IO.println (ciLine s!"mitos-test: failed: {s.path}")
  return if failed.isEmpty then 0 else 1

/-- Parse `args` and run the selection: exit 2 on a usage error or an unknown `--suite` or `--skip`, 1 on an
empty selection or a failed suite, and 0 when every selected suite passed. -/
def run (cfg : Config) (args : List String) : IO UInt32 := do
  match Plan.parseArgs args with
  | .error e =>
    IO.eprintln (ciLine e)
    IO.eprintln Plan.usage
    return 2
  | .ok o =>
    let all := sorted cfg.suites
    if let some bad := o.suites.find? fun n => !all.any (named n) then
      IO.eprintln (ciLine s!"--suite {bad} names no suite")
      return 2
    if let some bad := o.skipped.find? fun p => !all.any (·.path == p) then
      IO.eprintln (ciLine s!"--skip {bad} is the path of no suite")
      return 2
    let pick (s : Suite) := (o.suites.isEmpty || o.suites.any (named · s)) && !o.skipped.contains s.path
    let selected := Plan.selectSuites all pick (o.shard.getD Plan.allShard)
    if o.list then
      for s in selected do IO.println s.path
      return 0
    if selected.isEmpty then
      IO.eprintln "mitos-test: the selection holds no suite"
      return 1
    let ctx : Context :=
      { root := cfg.root, discovered := cfg.suites.map (·.module), program := cfg.program,
        imports := ← Std.Mutex.new (), jobs := o.jobs.getD 1,
        slots := some (← Std.Semaphore.new (max 1 (o.jobs.getD 1))) }
    try execute ctx cfg.runId o selected (cfg.start ctx)
    catch e =>
      IO.eprintln (ciLine s!"mitos-test: {e}")
      return 1

end MitosGateTest.Driver
