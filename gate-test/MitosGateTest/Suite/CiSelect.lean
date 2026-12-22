module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace
public import MitosGate.Workflow.CiSelect

@[expose] public section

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

/-- The real pull-request projection runs before build packs the runner inputs.
Project a scratch Git tree so this probe never deletes a file of the checkout. -/
def projectBuild (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let tree := tmp / "source"
    let keep := ["tests/contracts/extract.json", "tests/contracts/run.jsonl",
      "tests/contracts/web/go.mod", "tests/contracts/sdk/go.mod", "run/RunTest/mkfixtures.sh",
      "core/MitosProtocol/Identifier.lean", "core/MitosProtocol/PathClass.lean",
      "core/MitosProtocol/PathList.lean",
      "tools/BenchTest/Suite/Trial.lean", "tools/PRTest/Suite/Land.lean",
      "tools/TestSupport/Offline.lean", ".agents/scripts/pilot-usage.py",
      ".github/scripts/serial-acceptance.patch"]
    for path in keep ++ ["lean-toolchain", ".github/scripts/ci-lane.sh",
        "gate/MitosGate/Workflow/CiSelect.lean"] do
      Workspace.writeFile tree path (← IO.FS.readFile (ctx.root / path))
    Workspace.writeFile tree "docs/omitted.md" "control"
    discard <| Workspace.git tree #["init", "-q"]
    discard <| Workspace.git tree #["add", "-A"]
    discard <| Workspace.git tree #["commit", "-qm", "fixture"]
    let script := "set -euo pipefail\n" ++
      "source <(sed -n '/^selector=/p; /^classify() {/,/^}/p; /^project() {/,/^}/p' .github/scripts/ci-lane.sh)\n" ++
      "project build"
    let r ← Workspace.runProc "bash" #["-c", script] (some tree)
      #[("RUNNER_TEMP", some tmp.toString), ("GITHUB_EVENT_NAME", some "pull_request")]
    expect "build projects out the control document" (r.exitCode == 0 &&
      !(← (tree / "docs/omitted.md").pathExists)) (r.stdout ++ r.stderr)
    for path in keep do
      expect s!"build keeps {path} byte for byte"
        ((← IO.FS.readBinFile (tree / path)) == (← IO.FS.readBinFile (ctx.root / path))) path

def run (ctx : Context) : CheckM Unit := do
  projectBuild ctx
  IO.FS.withTempDir fun tmp => do
    let paths (ps : List String) : String := String.join (ps.map (· ++ "\x00"))
    let shards := ["lean-tests-0", "lean-tests-1", "lean-tests-2", "lean-tests-3", "run-tests-0"]
    for input in ["tools/TestSupport/Offline.lean", ".agents/scripts/pilot-usage.py",
        ".github/scripts/serial-acceptance.patch"] do
      let (code, out, err, result) ← runVerb tmp "select" (paths [input]) shards
      expect s!"changing {input} reaches every test shard"
        (code == 0 && out.isEmpty && err.isEmpty &&
          result == some "[\"lean-tests-0\",\"lean-tests-1\",\"lean-tests-2\",\"lean-tests-3\",\"run-tests-0\"]\n")
        s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["docs/process.md", "plan/phase-3.md"]) ["core", "eval", "gate-tests-0"]
    expect "select: a change of no-lane paths selects none of the lanes it is given"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["docs/process.md", "gate/Main.lean"]) ["core", "eval", "gate-tests-0"]
    expect "select: a shared path selects every lane, in the order given"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"eval\",\"gate-tests-0\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["eval/mutants/Mutants/Output.lean", "docs/process.md"])
      ["core", "eval", "eval-1", "eval-2", "gate-tests-0"]
    expect "select: a change of eval tooling selects the entire eval family only"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"eval\",\"eval-1\",\"eval-2\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "select"
      (paths ["gate/land_capture.py", "gate/workflow-fixtures/alias.yml"])
      ["core", "eval", "gate-tests-0", "lean-tests-0", "cheat-shard-0", "accept"]
    expect "select: a change of gate scripts selects the lanes that read them"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"gate-tests-0\",\"lean-tests-0\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "select" (paths ["gate/land_capture.py", "gate/MitosGate/Lint.lean"])
      ["core", "eval", "cheat-shard-0"]
    expect "select: a gate module with a gate script selects every lane"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"eval\",\"cheat-shard-0\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "select" "" ["core", "eval"]
    expect "select: no changed path selects every lane"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "[\"core\",\"eval\"]\n")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "drop"
      (paths ["docs/a.md", "gate/Main.lean", "plan/phase-3.md", ".claude/scripts/land.sh"]) ["build"]
    expect "drop: the files of areas a job does not read, NUL-terminated, and no shared file"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "docs/a.md\x00plan/phase-3.md\x00")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "drop"
      (paths ["eval/score/Score.lean", "eval/cheats/x/case.lean", "docs/a.md",
        ".github/scripts/serial-acceptance.patch"]) ["core"]
    expect "drop: core retains cheat cases and the acceptance rehearsal patch"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "eval/score/Score.lean\x00docs/a.md\x00")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    let (code, out, err, result) ← runVerb tmp "drop"
      (paths ["gate/land_capture.py", "gate/MitosGate/Lint.lean", "gate/workflow-fixtures/a.yml"]) ["accept"]
    expect "drop: gate scripts and fixtures go, the Lean modules stay"
      (code == 0 && out.isEmpty && err.isEmpty && result == some "gate/land_capture.py\x00gate/workflow-fixtures/a.yml\x00")
      s!"exit {code}, stdout {repr out}, stderr {repr err}, result {repr result}"
    for args in [[], ["select"], ["drop", "a", "b"], ["drop", "a", "b", "c", "d"], ["other", "a", "b", "c"]] do
      let (code, out, err) ← call args
      expect s!"usage: {args}" (code == 2 && out.isEmpty && (err.splitOn "usage:").length > 1)
        s!"exit {code}, stdout {repr out}, stderr {repr err}"
    let missing := tmp / "missing"
    let failed ← try
      let (code, _, _) ← call ["select", missing.toString, (tmp / "missing-result").toString, "core"]
      pure (code != 0)
    catch _ => pure true
    expect "an unreadable input does not write a result" (failed && !(← (tmp / "missing-result").pathExists)) ""
    let lanes ← Workspace.runProc "bash" #[".github/scripts/ci-lane.sh", "--lanes"] (some ctx.root)
      (timeoutMs := some 20000)
    expect "ciLanes is the list of ci-lane.sh --lanes"
      (lanes.exitCode == 0 && lanes.stdout.splitOn "\n" == ciLanes ++ [""])
      s!"exit {lanes.exitCode}, stdout {repr lanes.stdout}, stderr {repr lanes.stderr}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CiSelect
