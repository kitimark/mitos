module

public import MitosGateTest.Driver
public import MitosGateTest.Cases
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The driver of `lake test`, run in this process on suites of its own in a scratch checkout: what it
counts as a failure, its exit codes, the order it runs in, the record it writes, and the records it
refuses to write. The record it writes is then checked with `mitos-gate suites verify`, as `prove`
checks the records of the `lean-tests` lanes.
-/

namespace MitosGateTest.Suite.Driver

open MitosGate
open System (FilePath)

def runId : String := "4243"

def fake (n : String) : SuiteId := .str `MitosGateTest.Suite n

/-- The context of a suite that reads no file. -/
def noFiles : Context := { root := ".", discovered := [] }

def passing : Suite := { module := fake "APass", run := fun _ => expect "passes" true }
def failing : Suite := { module := fake "BFail", run := fun _ => expect "fails" false "on purpose" }
def empty : Suite := { module := fake "CEmpty", run := fun _ => pure () }
def throwing : Suite :=
  { module := fake "DThrows", run := fun _ => throw (IO.userError "boom") }
/-- A suite that sorts first and ends last of these. -/
def slow : Suite := { module := fake "AASlow", run := fun _ => do IO.sleep 300; expect "slow" true }
/-- A suite that rewrites its own file while it runs. -/
def editing : Suite :=
  { module := fake "EEdits", run := fun ctx => do
      IO.FS.writeFile (ctx.root / (fake "EEdits").path) "-- changed\n"
      expect "edits" true }

/-- A scratch checkout holding the file of each suite, committed. -/
def makeRepo (repo : FilePath) (suites : List Suite) : IO Unit := do
  IO.FS.createDirAll repo
  discard <| Workspace.git repo #["init", "-q"]
  for s in suites do Workspace.writeFile repo s.path s!"-- {s.module}\n"
  discard <| Workspace.git repo #["add", "-A"]
  discard <| Workspace.git repo #["commit", "-qm", "fixture"]

/-- Where `@rec` in the driver's arguments points: a shard directory of `lean-tests`, not yet made,
alone in its parent, as `prove` downloads it. -/
def recDir (tmp : FilePath) : FilePath := tmp / "logs" / "lean-tests-0"

/-- Run the driver on `suites` in a fresh checkout of them, with its output captured. -/
def drive (suites : List Suite) (args : List String) (inRepo : FilePath → IO α)
    (runIdEnv : Option String := some runId) : IO (UInt32 × String × α) :=
  IO.FS.withTempDir fun tmp => do
    let repo := tmp / "repo"
    makeRepo repo suites
    IO.FS.createDirAll (tmp / "logs")
    let (out, code) ← IO.FS.withIsolatedStreams
      (MitosGateTest.Driver.run { root := repo, suites, runId := runIdEnv } (args.map fun a =>
        if a == "@rec" then (recDir tmp).toString else a))
    return (code, out, ← inRepo tmp)

def exitCase (name : String) (suites : List Suite) (args : List String) (code : UInt32)
    (part : String) : CheckM Unit := do
  let (got, out, ()) ← drive suites args fun _ => pure ()
  expect name (got == code && (out.splitOn part).length > 1)
    s!"exit {got}, want {code} and {repr part}; output: {out}"

/-- A commit with the flags of `Workspace.git` starts no maintenance, which could outlive the commit
and race the removal of the scratch repository (#1044). The control turns maintenance back on, in the
foreground, to show that the trace names it. -/
def maintenanceCase : CheckM Unit := do
  let (config, control, trace) ← IO.FS.withTempDir fun repo => do
    makeRepo repo [passing]
    let commit (extra : Array String) : IO String := do
      let out ← Workspace.runProc "git" (Workspace.gitFlags repo ++ extra ++
        #["commit", "-q", "--allow-empty", "-m", "traced"]) none #[("GIT_TRACE", some "1")]
      return out.stderr
    let config (key : String) : IO String :=
      Workspace.git repo #["config", "--default", "unset", "--get", key]
    return ((← config "maintenance.auto", ← config "gc.auto"),
      ← commit #["-c", "maintenance.auto=true", "-c", "maintenance.autoDetach=false"], ← commit #[])
  expectEq "Workspace.git turns automatic maintenance and gc off" config ("false", "0")
  expectContains "control: with maintenance on, the trace of a commit names it" control "maintenance run"
  expect "a commit in a scratch repository starts no maintenance"
    (trace.contains "commit" && !trace.contains "maintenance run") trace

/-- `a` and `b` are in `out`, and the first `a` comes before every `b`. -/
def comesBefore (out a b : String) : Bool :=
  match out.splitOn a with
  | pre :: _ :: _ => (pre.splitOn b).length == 1 && (out.splitOn b).length > 1
  | _ => false

/-- Three suites on two workers: the first passes only if the third starts while it runs, which a
free worker allows and fixed batches of two do not. It waits at most 10 s. -/
def poolCase : CheckM Unit := do
  let lateStarted ← IO.mkRef false
  let waits : Suite := { module := fake "AWaits", run := fun _ => do
    let mut seen := false
    for _ in [0:500] do
      if ← lateStarted.get then
        seen := true
        break
      IO.sleep 20
    expect "the third suite started while this one ran" seen }
  let quick : Suite := { module := fake "BQuick", run := fun _ => expect "quick" true }
  let late : Suite := { module := fake "CLate", run := fun _ => do
    lateStarted.set true
    expect "late" true }
  let ran ← MitosGateTest.Driver.runAll noFiles [waits, quick, late] 2
  expectEq "a free worker starts the next suite while a slower one still runs"
    (ran.map (MitosGateTest.Driver.passed ·.2.results)) [true, true, true]

def runSuiteCase (name : String) (s : Suite) (want : List (String × CheckStatus)) :
    CheckM Unit := do
  let rs ← MitosGateTest.Driver.runSuite noFiles s
  expectEq name (rs.results.toList.map fun r => (r.name, r.status)) want

/-- Run `suites verify --prefix lean-tests` from `repo` on the shard directory `dir`. -/
def verify (ctx : Context) (repo dir : FilePath) : IO IO.Process.Output :=
  Workspace.runGate ctx.root #["suites", "verify", "--root", repo.toString, "--prefix", "lean-tests",
    "--job", "lane=success", "--shards", "1", dir.toString] (some repo)
    #[("GITHUB_RUN_ID", some runId)]

def casesCase : CheckM Unit := do
  let mk (n : Nat) : CheckM Unit := do
    IO.sleep (UInt32.ofNat ((4 - n) * 150))
    expect s!"case {n}" true
  let t0 ← IO.monoMsNow
  let ((), rs) ← (runCases { root := ".", discovered := [], jobs := 4 } 4 ((List.range 4).map mk)).run #[]
  let ms := (← IO.monoMsNow) - t0
  expectEq "runCases records the cases in their order, though the last ends first"
    (rs.toList.map (·.name)) ["case 0", "case 1", "case 2", "case 3"]
  expect "runCases runs the cases at once: 600 ms of sleep each, 1500 ms in all, ends under 1200 ms"
    (ms < 1200) s!"{ms} ms"
  let ref ← IO.mkRef #[]
  let stops : List (CheckM Unit) :=
    [expect "first" true, do expect "second" true; throw (IO.userError "stop"),
      do IO.sleep 100; expect "third" true]
  let r ← (ReaderT.run (runCases { root := ".", discovered := [], jobs := 3 } 3 stops) ref).toBaseIO
  let names := (← ref.get).toList.map (·.name)
  expect "runCases stops where a serial run stops: the throwing case's checks, its error, no later case"
    (names == ["first", "second"] && match r with | .error e => toString e == "stop" | .ok _ => false)
    s!"{names}"

def slotsCase : CheckM Unit := do
  let sem ← Std.Semaphore.new 2
  let ctx : Context := { root := ".", discovered := [], jobs := 4, slots := some sem }
  let active ← IO.mkRef 0
  let peak ← IO.mkRef 0
  let probe : CheckM Unit := do
    let n ← active.modifyGet fun n => (n + 1, n + 1)
    peak.modify (max · n)
    IO.sleep 100
    active.modify (· - 1)
    expect "probe" true
  let ((), rs) ← (ctx.withSlot (runCases ctx 4 (List.replicate 6 probe))).run #[]
  let p ← peak.get
  expect "runCases keeps to the run's slots: 6 cases, a limit of 4, 2 slots, 2 at once at most and at least"
    (p == 2 && rs.size == 6 && (← sem.availablePermits) == 2) s!"peak {p}, {rs.size} checks"

def run (ctx : Context) : CheckM Unit := do
  casesCase
  slotsCase
  maintenanceCase
  runSuiteCase "a suite whose checks pass passes" passing [("passes", .pass)]
  runSuiteCase "a failed check fails the suite" failing [("fails", .fail)]
  runSuiteCase "a suite that records no check fails" empty [("the suite records a check", .fail)]
  runSuiteCase "a suite that throws fails" throwing [("the suite runs to its end", .fail)]
  let order ← MitosGateTest.Driver.runAll noFiles [failing, passing, empty, failing] 2
  expectEq "runAll keeps the order of the suites, jobs at a time"
    (order.map (MitosGateTest.Driver.passed ·.2.results)) [false, true, false, false]
  poolCase
  expectEq "a suite whose task gave back no run fails"
    ((MitosGateTest.Driver.collate [passing] #[] 0).map (MitosGateTest.Driver.passed ·.2.results))
    [false]
  expectEq "the driver sorts the suites by path"
    ((MitosGateTest.Driver.sorted [failing, passing]).map (·.path)) [passing.path, failing.path]
  let stamped : MitosGateTest.Driver.Ran :=
    { results := #[130, 130, 200].map fun t => { name := "c", status := .pass, stampMs := t },
      startMs := 100, endMs := 210 }
  expectEq "a check's time runs from the previous check, the first from the suite's start"
    ((MitosGateTest.Driver.timed stamped).toList.map (·.2)) [30, 0, 70]
  exitCase "every suite passed: exit 0" [passing] [] 0 "mitos-test: 1 suites, 0 failed"
  exitCase "the console shows each check's time" [passing] [] 0 "ok   passes  ["
  exitCase "the console ends with the slowest suites and checks" [passing] [] 0
    "mitos-test: slowest checks (ms; informational)"
  exitCase "a failed suite: exit 1, and it is named" [passing, failing] ["--jobs", "2"] 1
    s!"mitos-test: failed: {failing.path}"
  let (code, out, ()) ← drive [passing, slow] ["--jobs", "2"] fun _ => pure ()
  expect "the console prints the suites in path order, though a later one ends first"
    (code == 0 && comesBefore out s!"== {slow.path}" s!"== {passing.path}") s!"exit {code}; {out}"
  exitCase "an unknown option: exit 2" [passing] ["--bogus"] 2 "usage"
  exitCase "a --suite that names no suite: exit 2" [passing] ["--suite", "Nope"] 2
    "--suite Nope names no suite"
  exitCase "a --suite picks its suite by its last component" [passing, failing]
    ["--suite", "APass"] 0 "mitos-test: 1 suites, 0 failed"
  exitCase "a --skip leaves its suite out" [passing, failing] ["--skip", failing.path] 0 "mitos-test: 1 suites, 0 failed"
  exitCase "a --skip that is no suite's path: exit 2" [passing] ["--skip", "Nope"] 2 "--skip Nope is the path of no suite"
  exitCase "a --skip of every suite: exit 1" [passing] ["--skip", passing.path] 1 "the selection holds no suite"
  exitCase "an empty selection: exit 1" [passing] ["--shard", "1/2"] 1 "the selection holds no suite"
  exitCase "--list prints the selection in path order" [failing, passing] ["--list"] 0
    s!"{passing.path}\n{failing.path}\n"
  let pr := { passing with module := `PRTest.Suite.APass }
  let bench := { passing with module := `BenchTest.Suite.APass }
  let (code, out, (recFiles, verifyOut)) ← drive [passing, failing, bench, pr] ["--record-dir", "@rec"]
    fun tmp => do
      let dir := recDir tmp
      let files := (← dir.readDir).map (·.fileName)
      return (files.qsort (· < ·) |>.toList, ← verify ctx (tmp / "repo") dir)
  expect "with --record-dir, a failed suite still exits 1" (code == 1) s!"exit {code}; {out}"
  expectEq "the record directory holds record.tsv and one log per suite" recFiles
    ["000.log", "001.log", "002.log", "003.log", "record.tsv"]
  let (_, _, saved) ← drive [passing] ["--record-dir", "@rec"] fun tmp =>
    IO.FS.readFile (recDir tmp / "000.log")
  expectEq "a saved log holds no time" saved (MitosGateTest.Driver.logText passing #[{ name := "passes", status := .pass }])
  expect "suites verify refuses the record of a failed suite" (verifyOut.exitCode == 1 &&
    ((verifyOut.stdout ++ verifyOut.stderr).splitOn s!"suite {failing.path} exited 1").length > 1)
    s!"exit {verifyOut.exitCode}: {verifyOut.stdout}{verifyOut.stderr}"
  let (code, out, omitted) ← drive [passing, bench, pr] ["--record-dir", "@rec"] fun tmp =>
    verify ctx (tmp / "repo") (recDir tmp)
  expect "a committed deletion of the vendor suite cannot shrink the required inventory"
    (code == 0 && omitted.exitCode == 1 && omitted.stderr.contains "missing required suite")
    s!"{out}{omitted.stdout}{omitted.stderr}"
  let vendor := { passing with module := fake "Vendor" }
  let (code, out, verifyOut) ← drive [passing, vendor, bench, pr] ["--record-dir", "@rec"] fun tmp =>
    verify ctx (tmp / "repo") (recDir tmp)
  expect "suites verify accepts the record of a run that passed" (code == 0 &&
    verifyOut.exitCode == 0 && (verifyOut.stdout.splitOn "verified 4 suites").length > 1)
    s!"driver exit {code}: {out}; verify exit {verifyOut.exitCode}: {verifyOut.stdout}{verifyOut.stderr}"
  let badTool := { failing with module := `PRTest.Suite.APass }
  let (code, out, rejected) ← drive [passing, bench, badTool] ["--record-dir", "@rec"] fun tmp =>
    verify ctx (tmp / "repo") (recDir tmp)
  expect "a failed PR suite with the same basename as two passing suites fails verification"
    (code == 1 && rejected.exitCode == 1 && (rejected.stdout ++ rejected.stderr).contains
      s!"suite {badTool.path} exited 1") s!"{out}{rejected.stdout}{rejected.stderr}"
  let (code, out, written) ← drive [passing] ["--record-dir", "@rec"] (runIdEnv := none) fun tmp =>
    (recDir tmp).pathExists
  expect "no GITHUB_RUN_ID: exit 1 and no record" (code == 1 && !written &&
    (out.splitOn "GITHUB_RUN_ID is not a positive decimal run id").length > 1) s!"exit {code}: {out}"
  let (code, out, written) ← IO.FS.withTempDir fun tmp => do
    IO.FS.createDirAll (tmp / "rec")
    let (code, out, ()) ← drive [passing] ["--record-dir", (tmp / "rec").toString] fun _ => pure ()
    return (code, out, ← (tmp / "rec" / "record.tsv").pathExists)
  expect "an existing --record-dir: exit 1 and no record" (code == 1 && !written &&
    (out.splitOn "it must be a fresh directory").length > 1) s!"exit {code}: {out}"
  let (code, out, written) ← drive [passing, editing] ["--record-dir", "@rec"] fun tmp =>
    (recDir tmp).pathExists
  expect "a suite file that changes during the run: exit 1 and no record" (code == 1 && !written &&
    (out.splitOn "the checkout or a suite changed during the run").length > 1) s!"exit {code}: {out}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Driver
