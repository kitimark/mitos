module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.CheatsRunner
public import MitosGateTest.Workspace

@[expose] public section

/-!
The bound on the suites' own child processes: `Workspace.runProc` with `timeoutMs` kills a child
that outlives it together with its process group, and leaves the exit code and output of a child
that ends in time as they are.
-/

namespace MitosGateTest.Suite.ChildTimeout

open System (FilePath)

/-- Why a `bash` child that ignores SIGTERM and starts a grandchild that ignores it too, both
outliving a 1 s bound, is not killed as `runProc` says: exit 137, the note in `stderr`, both gone
well before the grandchild's 30 s sleep ends. -/
def killed (tag : String) : IO (List String) :=
  IO.FS.withTempDir fun tmp => do
    let script := s!"trap '' TERM; {CheatsRunner.grandchild tag} & {CheatsRunner.awaitGrandchild}; wait"
    let t0 ← IO.monoMsNow
    let out ← Workspace.runProc "bash" #["-c", script] (some tmp)
      #[("TMPDIR", some tmp.toString)] (some 1000)
    let ms := (← IO.monoMsNow) - t0
    let mut errs := #[]
    unless out.exitCode == 137 do errs := errs.push s!"exit {out.exitCode}, not 137"
    unless (out.stderr.splitOn "timed out after 1000 ms").length > 1 do
      errs := errs.push s!"stderr does not name the timeout: {out.stderr}"
    unless ms < 15000 do errs := errs.push s!"the run took {ms} ms"
    if !(out.stdout.splitOn "\n").contains "grandchild" then
      errs := errs.push s!"the grandchild did not start: {out.stdout}{out.stderr}"
    else if ← CheatsRunner.sleeping tag then
      errs := errs.push s!"the grandchild sleep 30.{tag} still runs"
    return errs.toList

def run (_ : Context) : CheckM Unit := do
  let errs ← killed s!"{(← IO.monoNanosNow) % 1000000000}"
  expect "runProc kills a child that outlives its bound, with its process group" errs.isEmpty
    ("; ".intercalate errs)
  let out ← Workspace.runProc "bash" #["-c", "echo out; echo err >&2; exit 3"] (timeoutMs := some 60000)
  expectEq "runProc keeps the exit code and output of a child that ends in time"
    (out.exitCode, out.stdout, out.stderr) (3, "out\n", "err\n")

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.ChildTimeout
