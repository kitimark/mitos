import MitosGateTest.Suite
import MitosGateTest.Workspace
import MitosGate.Workflow.CiSelect

/-!
`MitosGate.Workflow.CiSelect.cli`, the command line that `ci-lane.sh select` and `project` run with
`lean --run`. The table behind it is proved and fixed by the theorems and `#guard`s of its module;
this suite runs the part they leave out: reading the NUL-separated path lists, writing the result
file, and printing nothing. Each call of `cli` runs with both standard streams captured, because
`ci-lane.sh` fails the call on any byte of standard output.

The lane list of `CiSelect.ciLanes`, which the theorems and fixtures use, must be the list of
`ci-lane.sh --lanes`, which `select` hands to `cli`.
-/

namespace MitosGateTest.Suite.CiSelect

open MitosGate.Workflow.CiSelect
open System (FilePath)

/-- The exit code, standard output and standard error of `cli args`. -/
def call (args : List String) : IO (UInt32 × String × String) := do
  let (err, out, code) ← IO.FS.withIsolatedStreams do
    IO.FS.withIsolatedStreams (isolateStderr := false) (cli args)
  return (code, out, err)

/-- Run `cli` on `verb`, an input of NUL-terminated paths and `rest`. The result file's text, with
the exit code and the text of both streams. -/
def runVerb (tmp : FilePath) (verb : String) (input : String) (rest : List String) :
    IO (UInt32 × String × String × Option String) := do
  let inFile := tmp / s!"{verb}-input"
  let outFile := tmp / s!"{verb}-result"
  IO.FS.writeFile inFile input
  if ← outFile.pathExists then IO.FS.removeFile outFile
  let (code, out, err) ← call ([verb, inFile.toString, outFile.toString] ++ rest)
  let result ← if ← outFile.pathExists then some <$> IO.FS.readFile outFile else pure none
  return (code, out, err, result)

def run (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let paths (ps : List String) : String := String.join (ps.map (· ++ "\x00"))
    -- select: the lanes a docs and plan change leaves out, as one JSON list on one line
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["docs/process.md", "plan/phase-3.md"]) ["core", "eval", "gate-tests-0"]
    expect "select: a change of no-lane paths selects none of the lanes it is given"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- select: a shared path selects every lane, in the order given
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["docs/process.md", "gate/Main.lean"]) ["core", "eval", "gate-tests-0"]
    expect "select: a shared path selects every lane, in the order given"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"eval\",\"gate-tests-0\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- select: eval tooling alone starts the eval lane and no other
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["eval/mutants/Mutants/Output.lean", "docs/process.md"]) ["core", "eval", "gate-tests-0"]
    expect "select: a change of eval tooling selects the eval lane only"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"eval\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- select: gate scripts and fixtures start the lanes that read them (core, gate-tests, lean-tests)
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["gate/land_capture.py", "gate/watch-fixtures/routes/runs.json"])
      ["core", "eval", "gate-tests-0", "lean-tests-0", "cheat-shard-0", "accept"]
    expect "select: a change of gate scripts selects the lanes that read them"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"gate-tests-0\",\"lean-tests-0\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- select: a gate Lean module is shared, so every lane runs
    let (code, out, err, result) ← runVerb tmp "select" (paths ["gate/land_capture.py", "gate/MitosGate/Lint.lean"])
      ["core", "eval", "cheat-shard-0"]
    expect "select: a gate module with a gate script selects every lane"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"eval\",\"cheat-shard-0\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- select: an empty change selects every lane (a diff with no path is no evidence of a narrow one)
    let (code, out, err, result) ← runVerb tmp "select" "" ["core", "eval"]
    expect "select: no changed path selects every lane"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"eval\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- drop: the tracked files of areas the job does not read, each ended by NUL
    let (code, out, err, result) ← runVerb tmp "drop"
      (paths ["docs/a.md", "gate/Main.lean", "plan/phase-3.md", ".claude/scripts/land.sh"]) ["build"]
    expect "drop: the files of areas a job does not read, NUL-terminated, and no shared file"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "docs/a.md\x00plan/phase-3.md\x00")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- drop: a job that is not eval loses the eval tooling it never reads
    let (code, out, err, result) ← runVerb tmp "drop"
      (paths ["eval/score/Score.lean", "eval/cheats/x/case.lean", "docs/a.md"]) ["core"]
    expect "drop: eval tooling and docs go, the cheat cases stay"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "eval/score/Score.lean\x00docs/a.md\x00")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- drop: the cheat shards and the accept lane lose the gate scripts the test lanes read
    let (code, out, err, result) ← runVerb tmp "drop"
      (paths ["gate/land_capture.py", "gate/MitosGate/Lint.lean", "gate/watch-fixtures/a.json"]) ["accept"]
    expect "drop: gate scripts and fixtures go, the Lean modules stay"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "gate/land_capture.py\x00gate/watch-fixtures/a.json\x00")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    -- a bad argument list: the usage on standard error, exit 2, nothing on standard output
    for args in [[], ["select"], ["drop", "a", "b"], ["drop", "a", "b", "c", "d"], ["other", "a", "b", "c"]] do
      let (code, out, err) ← call args
      expect s!"usage: {args}" (code == 2 && out.isEmpty && (err.splitOn "usage:").length > 1)
        s!"exit {code}, stdout {repr out}, stderr {repr err}"
    -- an input that cannot be read is an error, so ci-lane.sh runs every lane or fails its job
    let missing := tmp / "missing"
    let failed ← try
      let (code, _, _) ← call ["select", missing.toString, (tmp / "missing-result").toString, "core"]
      pure (code != 0)
    catch _ => pure true
    expect "an unreadable input does not write a result" (failed && !(← (tmp / "missing-result").pathExists)) ""
    -- the lane list of the fixtures is the lane list of the script
    let lanes ← Workspace.runProc "bash" #[".github/scripts/ci-lane.sh", "--lanes"] (some ctx.root)
      (timeoutMs := some 20000)
    expect "ciLanes is the list of ci-lane.sh --lanes"
      (lanes.exitCode == 0 && lanes.stdout.splitOn "\n" == ciLanes ++ [""])
      s!"exit {lanes.exitCode}, stdout {repr lanes.stdout}, stderr {repr lanes.stderr}"

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CiSelect
