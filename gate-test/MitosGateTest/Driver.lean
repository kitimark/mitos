module

public import MitosGate.ContentId
public import MitosGate.DecideList
public import MitosGate.SuitesRecord
public import MitosGateTest.Plan
public import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The `lake test` driver. `MitosGateTest.Main` runs it on `MitosGateTest.Registry.all`, and
`Suite.Driver` runs it on suites of its own. It runs the selected suites in the order of their
source paths, prints each suite's log when the suite ends, and exits 0 only when every check of
every selected suite passed. With `--record-dir DIR` it also writes `DIR/record.tsv`, rendered by
`SuitesRecord.renderRecord`, and one `NNN.log` per suite, for
`mitos-gate suites verify --prefix lean-tests` in CI's `prove` job.
-/

namespace MitosGateTest.Driver

open MitosGate MitosGate.SuitesRecord MitosGate.IndexMod
open System (FilePath)

/-- Run one suite. An exception it throws becomes a failed check, and a suite that records no
check fails. -/
def runSuite (ctx : Context) (s : Suite) : IO (Array CheckResult) := do
  let act : CheckM Unit := do
    try s.run ctx
    catch e => expect "the suite runs to its end" false s!"uncaught exception: {e}"
  let ((), rs) ← act.run #[]
  return if rs.isEmpty then #[{ name := "the suite records a check", status := .fail }] else rs

/-- Run `suites`, `jobs` at a time, and return each suite's results in order. -/
def runAll (ctx : Context) (suites : List Suite) (jobs : Nat) : IO (Array (Array CheckResult)) := do
  let mut out := #[]
  let mut rest := suites
  while !rest.isEmpty do
    let batch := rest.take jobs
    rest := rest.drop jobs
    let tasks ← batch.mapM fun s => IO.asTask (runSuite ctx s) .dedicated
    for t in tasks do
      match ← IO.wait t with
      | .ok rs => out := out.push rs
      | .error e => out := out.push #[{ name := "the suite runs", status := .fail, detail := toString e }]
  return out

def passed (rs : Array CheckResult) : Bool := rs.all (·.passed)

def logText (s : Suite) (rs : Array CheckResult) : String :=
  let lines := #[ciLine s!"== {s.path}"] ++ rs.map (·.render) ++
    #[s!"{(rs.filter (·.passed)).size} passed, {(rs.filter (!·.passed)).size} failed"]
  String.intercalate "\n" lines.toList ++ "\n"

/-- The suites in the order of their paths, the order of `mitos-gate suites verify`'s inventory. -/
def sorted (suites : List Suite) : List Suite :=
  (DecideList.sortStrings (suites.map (·.path))).filterMap fun p => suites.find? (·.path == p)

/-- A name given to `--suite` picks the suite whose module is that name, or whose module ends in
it. -/
def named (name : String) (s : Suite) : Bool :=
  s.module.toString == name || s.module.getString! == name

/-- What the driver runs on: the repository root, the registry, and the value of
`GITHUB_RUN_ID`. -/
structure Config where
  root : FilePath
  registry : List Suite
  runId : Option String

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
  let d ← ContentId.sha256Hex (← IO.FS.readBinFile (root / s.path))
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
def execute (ctx : Context) (runId : Option String) (o : Plan.Options) (selected : List Suite) :
    IO UInt32 := do
  let shard := o.shard.getD Plan.allShard
  let before ← match o.recordDir with
    | none => pure none
    | some dir =>
      if ← (FilePath.mk dir).pathExists then
        throw <| IO.userError s!"--record-dir {dir} exists; it must be a fresh directory"
      pure (some (← identity ctx.root runId, ← selected.mapM (digestOf ctx.root)))
  let results ← runAll ctx selected (o.jobs.getD 1)
  for (s, rs) in selected.zip results.toList do
    IO.print (logText s rs)
  let failed := (selected.zip results.toList).filter (!passed ·.2)
  if let (some dir, some (id, digests)) := (o.recordDir, before) then
    unless (← identity ctx.root runId) == id && (← selected.mapM (digestOf ctx.root)) == digests do
      throw <| IO.userError "the checkout or a suite changed during the run"
    IO.FS.createDir dir
    let mut rows := #[]
    let mut pos := 0
    for ((s, rs), d) in (selected.zip results.toList).zip digests do
      IO.FS.writeFile (FilePath.mk dir / logFileName pos) (logText s rs)
      rows := rows.push (← row s d (if passed rs then 0 else 1) pos)
      pos := pos + 1
    let record : ShardRecord := { version := recordVersion, identity := id, shard, rows := rows.toList }
    IO.FS.writeFile (FilePath.mk dir / "record.tmp") (renderRecord record)
    IO.FS.rename (FilePath.mk dir / "record.tmp") (FilePath.mk dir / "record.tsv")
  IO.println s!"mitos-test: {selected.length} suites, {failed.length} failed"
  for (s, _) in failed do IO.println (ciLine s!"mitos-test: failed: {s.path}")
  return if failed.isEmpty then 0 else 1

/-- Parse `args` and run the selection: exit 2 on a usage error or an unknown `--suite`, 1 on an
empty selection or a failed suite, and 0 when every selected suite passed. -/
def run (cfg : Config) (args : List String) : IO UInt32 := do
  match Plan.parseArgs args with
  | .error e =>
    IO.eprintln (ciLine e)
    IO.eprintln Plan.usage
    return 2
  | .ok o =>
    let all := sorted cfg.registry
    if let some bad := o.suites.find? fun n => !all.any (named n) then
      IO.eprintln (ciLine s!"--suite {bad} names no suite of the registry")
      return 2
    let pick (s : Suite) := o.suites.isEmpty || o.suites.any (named · s)
    let selected := Plan.selectSuites all pick (o.shard.getD Plan.allShard)
    if o.list then
      for s in selected do IO.println s.path
      return 0
    if selected.isEmpty then
      IO.eprintln "mitos-test: the selection holds no suite"
      return 1
    let ctx : Context :=
      { root := cfg.root, registered := cfg.registry.map (·.module), imports := ← Std.Mutex.new () }
    try execute ctx cfg.runId o selected
    catch e =>
      IO.eprintln (ciLine s!"mitos-test: {e}")
      return 1

end MitosGateTest.Driver
