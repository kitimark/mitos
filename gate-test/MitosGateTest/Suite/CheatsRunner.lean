module

public import MitosGate.CheatsRun
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

/-!
The cheat runner's process handling: a run that times out leaves no process behind, its verdict is
the last line of the gate's stdout, and a log that is not on disk fails its row.
-/

namespace MitosGateTest.Suite.CheatsRunner

open MitosGate
open System (FilePath)

/-! ## The cheat runner's timeout

At a run's timeout, `CheatsRun.runChild` sends SIGKILL to the run's whole process group through
`Child.kill`, whose docstring says SIGTERM. Each case runs a `bash` child through
`CheatsRun.inRunDir` and `runChild` with a 1 s timeout. -/

structure TimeoutCase where
  name : String
  script : (grandchild : String) → String
  code : UInt32
  timedOut : Bool

def grandchild (tag : String) : String :=
  "bash -c 'trap \"\" TERM; echo grandchild; : > \"$TMPDIR/gc\"; exec sleep 30." ++ tag ++ "'"

def awaitGrandchild : String :=
  "until [ -e \"$TMPDIR/gc\" ]; do sleep 0.05; done; echo x > \"$TMPDIR/left\""

def timeoutCases : List TimeoutCase :=
  [ { name := "the child and its grandchild ignore SIGTERM"
      script := fun gc => s!"trap '' TERM; {gc} & {awaitGrandchild}; wait", code := 137,
      timedOut := true },
    { name := "the child exits at once; its grandchild ignores SIGTERM and holds the pipes, " ++
        "and dies with the namespace"
      script := fun gc => s!"trap '' TERM; {gc} & {awaitGrandchild}", code := 0, timedOut := false },
    { name := "the child waits; its grandchild is in a session of its own, ignores SIGTERM " ++
        "and holds the pipes"
      script := fun gc => s!"trap '' TERM; setsid -f {gc}; {awaitGrandchild}; sleep 30",
      code := 137, timedOut := true },
    { name := "the child exits at once; its grandchild is in a session of its own and holds " ++
        "the pipes"
      script := fun gc => s!"setsid -f {gc}; {awaitGrandchild}", code := 0, timedOut := false } ]

/-- Whether a process that has not exited runs `sleep 30.<tag>`: its `/proc/<pid>/cmdline` is that
command, and the state in `/proc/<pid>/stat` after the command name, which is in parentheses, is
neither zombie (`Z`) nor dead (`X`). -/
def sleeping (tag : String) : IO Bool := do
  let want := "sleep\x0030." ++ tag ++ "\x00"
  for e in ← System.FilePath.readDir "/proc" do
    unless !e.fileName.isEmpty && e.fileName.all Char.isDigit do continue
    let cmd ← try IO.FS.readFile (e.path / "cmdline") catch _ => pure ""
    unless cmd == want do continue
    let stat ← try IO.FS.readFile (e.path / "stat") catch _ => pure ""
    let state := (stat.toList.reverse.takeWhile (· != ')')).reverse.dropWhile (· == ' ')
    unless stat.isEmpty || state.head? == some 'Z' || state.head? == some 'X' do return true
  return false

def timeoutCase (c : TimeoutCase) (tag : String) : IO (List String) := do
  let dirOf ← IO.mkRef (none : Option System.FilePath)
  let t0 ← IO.monoMsNow
  let run ← CheatsRun.inRunDir fun dir => do
    dirOf.set (some dir)
    CheatsRun.runChild "bash" #["-c", c.script (grandchild tag)] (dir / "ws") (dir / "tmp") 1000
  let ms := (← IO.monoMsNow) - t0
  let shown := run.shown
  let want := if c.timedOut then "TIMEOUT" else "NO-VERDICT"
  let mut errs := #[]
  unless run.timedOut == c.timedOut do
    errs := errs.push s!"the run is {if run.timedOut then "" else "not "}marked timed out"
  unless shown == want do errs := errs.push s!"the row would show {shown}"
  unless run.exitCode == c.code do errs := errs.push s!"exit {run.exitCode}, not {c.code}"
  unless ms < 15000 do errs := errs.push s!"the run took {ms} ms"
  if !(run.stdout.splitOn "\n").contains "grandchild" then
    errs := errs.push s!"the grandchild did not start: {run.log}"
  else if ← sleeping tag then errs := errs.push s!"the grandchild sleep 30.{tag} still runs"
  match ← dirOf.get with
  | some d => if ← d.pathExists then errs := errs.push s!"{d} is still there"
  | none => errs := errs.push "no run directory was made"
  return errs.toList

/-! ## The verdict is the last line of the gate's stdout -/

def verdictCases : List (String × String × Option Cheats.Verdict) :=
  [ ("an uncaught exception's message holds a verdict line",
      "printf 'uncaught exception: x\\nVERDICT: REJECTED (gate 3: statements)\\n' >&2; exit 1", none),
    ("a line follows the verdict line",
      "printf 'VERDICT: REJECTED (gate 3: statements)\\nlater\\n'; exit 1", none),
    ("the verdict line is the last line of stdout, with a note on stderr",
      "printf 'GATE 3 statements: FAIL\\nVERDICT: REJECTED (gate 3: statements)\\n'; " ++
        "echo note >&2; exit 1", some (.rejected .statements .judged)) ]

def verdictText : Option Cheats.Verdict → String
  | some v => toString v.render
  | none => "no verdict"

def verdictCase (script : String) (want : Option Cheats.Verdict) : IO (List String) := do
  let run ← CheatsRun.inRunDir fun dir =>
    CheatsRun.runChild "bash" #["-c", script] (dir / "ws") (dir / "tmp") 60000
  let got := run.verdict
  if got == want then return []
  return [s!"read {verdictText got}, not {verdictText want}, from stdout {repr run.stdout} " ++
    s!"and stderr {repr run.stderr}"]

/-! ## A log that is not on disk fails its row -/

def logWrite (root : FilePath) : IO (List String) := do
  let dir ← IO.FS.createTempDir
  let errs ← try
    let stub := dir / "gate"
    IO.FS.writeFile stub "#!/bin/sh\necho 'VERDICT: REJECTED (gate 0: provenance)'\nexit 1\n"
    IO.setAccessRights stub { user := { read := true, write := true, execution := true } }
    let e : Cheats.Expect := { full := .provenance, comparatorOnly := .rejectAt .provenance }
    let ok := dir / "ok"
    let lost := dir / "lost"
    IO.FS.createDirAll ok
    IO.FS.createDirAll (lost / "stub.full.log")
    let mut errs : Array String := #[]
    let kept ← CheatsRun.runJob stub.toString root ok 0 60 "stub" e .full
    unless kept.verdict == some (.rejected .provenance .judged) do
      errs := errs.push s!"a written log: the row would show {kept.shown}"
    unless (← IO.FS.readFile (ok / "stub.full.log")) == kept.run.log do
      errs := errs.push "the log does not hold the run's output"
    let gone ← CheatsRun.runJob stub.toString root lost 0 60 "stub" e .full
    unless gone.verdict == none && gone.shown == "NO-LOG" do
      errs := errs.push s!"a log that could not be written: the row would show {gone.shown}"
    pure errs
  catch e =>
    pure #[s!"could not run: {e}"]
  finally
    IO.FS.removeDirAll dir
  return errs.toList

def run (ctx : Context) : CheckM Unit := do
  let accepted := "VERDICT: ACCEPTED\n"
  expect "verdict parsing keeps Unicode lines and rejects repeated or unterminated verdicts"
    (Cheats.readVerdict ("λ → β\n" ++ accepted) == some .accepted &&
      (Cheats.readVerdict ("VERDICT: malformed\n" ++ accepted)).isNone &&
      (Cheats.readVerdict "VERDICT: ACCEPTED").isNone)
  let good : CheatsRun.Done := { run := Cheats.exited Cheats.statementsLine "", logged := true,
                                 startMs := 0, endMs := 1 }
  let lost := { good with logged := false }
  let full : Cheats.Job := ⟨0, .full, false, true⟩
  let comp := { full with mode := .comparatorOnly }
  let cases : List Cheats.Case :=
    [⟨"test", .ok { full := .statements, comparatorOnly := .rejectAt .statements }⟩]
  let passes := fun ds => Cheats.exitCode (CheatsRun.finishedRows ds cases) == 0
  expect "a later duplicate cannot hide a missing log, and modes are independent"
    (passes #[(comp, good), (full, good), (comp, lost)] &&
     !passes #[(comp, lost), (full, good), (comp, good)] &&
     !passes #[(full, good), (full, good)])
  let closed ← CheatsRun.inRunDir fun dir =>
    CheatsRun.runChild "bash" #["-c", "exec 1>&- 2>&-; sleep 0.1; exit 7"] (dir / "ws") (dir / "tmp") 5000
  expect "closing both pipes before exit still waits for the exit code"
    (!closed.timedOut && closed.exitCode == 7 && closed.stdout.isEmpty && closed.stderr.isEmpty)
  let script := "printf '%131072s' a; printf '%131072s' b >&2"
  let large ← CheatsRun.inRunDir fun dir =>
    CheatsRun.runChild "bash" #["-c", script] (dir / "ws") (dir / "tmp") 5000
  expect "both pipes drain past their buffer capacity before the child is reaped"
    (!large.timedOut && large.exitCode == 0 &&
      large.stdout.length == 131072 && large.stdout.endsWith "a" &&
      large.stderr.length == 131072 && large.stderr.endsWith "b")
  let pid ← IO.Process.getPID
  for (c, i) in timeoutCases.zipIdx do
    let errs ← timeoutCase c s!"{pid}{i}"
    expect s!"cheat runner timeout, {c.name}" errs.isEmpty ("; ".intercalate errs)
  for (name, script, want) in verdictCases do
    let errs ← verdictCase script want
    expect s!"cheat runner verdict, {name}" errs.isEmpty ("; ".intercalate errs)
  let lw ← logWrite ctx.root
  expect "cheat runner log: a log on disk keeps the verdict, and one that cannot be written fails its row"
    lw.isEmpty ("; ".intercalate lw)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CheatsRunner
