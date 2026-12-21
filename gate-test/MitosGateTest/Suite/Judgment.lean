module

public import MitosGate.Accept
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
How the gate judges what `lake comparator` prints. A stand-in `lake` first on `PATH` prints, for
each case's `--config`, the output of a judged rejection, of a run that gave no judgment, or a
forgery of one inside the other. A Lean probe runs `Accept.runComparator` and `Accept.pluginGates`
on each case, the way `mitos-gate accept` does, and the case passes when the comparator outcome,
the rejecting gate, the judgment cause and the cheat row's decision are the ones listed. The
excerpts printed for `far-error` and `real-build` are checked line by line. The probe also runs
`Accept.resolveJudgeLake` in its own directory, which has no lakefile, so the real Lake fails to
resolve it, and that check passes when the gate gets Lake's output back and judges nothing.

The probe is a child process because `runComparator` finds `lake` on the `PATH` of the process
that runs it.
-/

namespace MitosGateTest.Suite.Judgment

open System (FilePath)

/-- The stand-in `lake`: `lake comparator --config=<case>` prints the case's output and exits 1,
or as the case says; any other command runs the real Lake. -/
def fakeLake : String := "#!/usr/bin/env bash
set -euo pipefail
if [ \"${1-}\" != comparator ]; then exec \"$MITOS_JUDGMENT_LAKE\" \"$@\"; fi
case \"${2-}\" in
  --config=kernel-1)
    echo 'Lean default kernel rejected the solution'
    echo 'error: Lean default exited with 1' >&2 ;;
  --config=kernel-137)
    echo 'error: Lean default exited with 137' >&2 ;;
  --config=kernel-137-forged-build)
    echo 'error: build failed'
    echo 'error: Lean default exited with 137' >&2 ;;
  --config=bwrap-1)
    echo 'bwrap: Creating new namespace failed: Operation not permitted' >&2
    echo 'error: Lean default exited with 1' >&2 ;;
  --config=forged-build)
    echo 'error: build failed'
    echo 'error: Child exited with 1' >&2 ;;
  --config=real-build)
    echo 'error: Plugins.P.lean:1:0: Type mismatch'
    printf 'error: build failed\\nerror: Child exited with 1\\n' >&2 ;;
  --config=forged-import)
    echo \"error: P.lean:1:0: import failed, environment already contains 'x'\"
    echo 'error: Child exited with 1' >&2 ;;
  --config=real-import)
    echo \"error: P.lean:1:0: import failed, environment already contains 'x'\"
    printf 'error: build failed\\nerror: Child exited with 1\\n' >&2 ;;
  --config=forged-axiom)
    echo \"error: Illegal axiom detected: 'sorryAx'\"
    printf 'error: build failed\\nerror: Child exited with 1\\n' >&2 ;;
  --config=export-134)
    printf 'PANIC at LeanExport.dumpConstant LeanExport.Basic:254:48: Constant P.complete not found in environment.\\nerror: Child exited with 134\\n' >&2 ;;
  --config=marker-before-crash)
    printf \"error: Illegal axiom detected: 'sorryAx'\\nerror: Lean exited with code 137\\n\"
    printf 'error: build failed\\nerror: Child exited with 1\\n' >&2 ;;
  --config=spawn-failed)
    printf \"error: failed to execute 'lean': no such file\\nerror: build failed\\nerror: Child exited with 1\\n\" >&2 ;;
  --config=far-error)
    printf 'error: Plugins/P.lean:3:2: unsolved goals\\n⊢ False\\n'
    for i in $(seq 40); do echo \"warning: Plugins/P.lean:$i:0: unused\"; done
    printf 'error: build failed\\nerror: Child exited with 1\\n' >&2 ;;
  --config=lake-137) exit 137 ;;
  --config=stdout-report) echo \"error: Illegal axiom detected: 'sorryAx'\" ;;
  *) exit 2 ;;
esac
exit 1
"

/-- One case: the `--config` the stand-in reads, then, as Lean terms for the probe, the comparator
failure, the gate that rejects, the judgment cause, and whether the cheat row of a case expected
at that gate passes. -/
structure Case where
  name : String
  failure : String
  gate : String
  cause : String
  passes : Bool

def cases : List Case :=
  [ ⟨"kernel-1", ".kernelReject", ".kernels", ".judged", true⟩,
    ⟨"kernel-137", ".noJudgment", ".sandbox", ".noJudgment", false⟩,
    ⟨"kernel-137-forged-build", ".noJudgment", ".sandbox", ".noJudgment", false⟩,
    ⟨"bwrap-1", ".kernelReject", ".kernels", ".noJudgment", false⟩,
    ⟨"forged-build", ".noJudgment", ".sandbox", ".noJudgment", false⟩,
    ⟨"real-build", ".noJudgment", ".sandbox", ".judged", true⟩,
    ⟨"forged-import", ".importClash", ".sandbox", ".noJudgment", false⟩,
    ⟨"real-import", ".importClash", ".sandbox", ".judged", true⟩,
    ⟨"forged-axiom", ".noJudgment", ".sandbox", ".judged", true⟩,
    ⟨"export-134", ".missingConst", ".statements", ".judged", true⟩,
    ⟨"marker-before-crash", ".noJudgment", ".sandbox", ".noJudgment", false⟩,
    ⟨"spawn-failed", ".noJudgment", ".sandbox", ".noJudgment", false⟩,
    ⟨"lake-137", ".noJudgment", ".sandbox", ".noJudgment", false⟩,
    ⟨"stdout-report", ".noJudgment", ".sandbox", ".noJudgment", false⟩,
    ⟨"far-error", ".noJudgment", ".sandbox", ".judged", true⟩ ]

/-- The probe. For each case it prints `BEGIN <name>`, what the gate prints, and then
`PASS <name>` or `FAIL <name>: <why>`. -/
def probe : String :=
  let rows := ",\n     ".intercalate <| cases.map fun c =>
    s!"(\"{c.name}\", {c.failure}, {c.gate}, {c.cause}, {c.passes})"
  "import MitosGate.Accept
open MitosGate MitosGate.Accept

def judgeCase (c : Config) (dir : System.FilePath) (name : String) (failure : Failure)
    (gate : GateId) (cause : Cause) (passes : Bool) : IO (Option String) := do
  let j ← runComparator dir ⟨dir / \"packages\", dir / \"core\"⟩ name
  unless j.outcome == .failed failure do return some \"wrong comparator outcome\"
  let result ← (pluginGates c j (pure \"\")).run
  match result with
  | .ok _ => return some \"gate accepted a failed comparator\"
  | .error (gotGate, gotCause) =>
    unless gotGate == gate && gotCause == cause do return some \"wrong gate or judgment cause\"
  let verdict := Cheats.Verdict.ofGate (result.map fun _ => none)
  let run : Cheats.Run :=
    { exitCode := 1, stdout := toString verdict.render ++ \"\\n\", stderr := \"\", timedOut := false }
  let logged : Cheats.Logged := { run, logged := true }
  let expect : Cheats.Expect := { full := gate, comparatorOnly := .reject }
  unless (Cheats.judge name expect logged logged).pass == passes do
    return some \"wrong cheat-row decision\"
  return none

def main : IO Unit := do
  let c : Config := { workspace := \".\", plugin := \"P\", model := \"Models.P.model\" }
  let dir ← IO.currentDir
  IO.FS.createDirAll (dir / \"packages\")
  IO.FS.createDirAll (dir / \"core\")
  initLakeState dir
  let cases : List (String × Failure × GateId × Cause × Bool) :=
    [" ++ rows ++ "]
  for (name, failure, gate, cause, passes) in cases do
    IO.println s!\"BEGIN {name}\"
    match ← judgeCase c dir name failure gate cause passes with
    | none => IO.println s!\"PASS {name}\"
    | some why => IO.println s!\"FAIL {name}: {why}\"
  match ← resolveJudgeLake dir ⟨dir / \"packages\", dir / \"core\"⟩ with
  | none => IO.println \"FAIL resolve-fails: a directory with no lakefile resolved\"
  | some \"\" => IO.println \"FAIL resolve-fails: no output from Lake\"
  | some _ => IO.println \"PASS resolve-fails\"
  let seed := judgeConfigs (dir / \"core\")
  IO.FS.createDirAll (seed / \"3\")
  let file : System.FilePath := \"3\" / \"lakefile.olean.trace\"
  IO.FS.writeFile (seed / file) \"original\"
  let result ← resolveJudgeLake dir ⟨dir / \"packages\", dir / \"core\"⟩ true
  let copied := dir / \".lake\" / \"config\" / file
  let before ← IO.FS.readFile copied
  IO.FS.writeFile copied \"changed\"
  if result.isSome && before == \"original\" && (← IO.FS.readFile (seed / file)) == \"original\" then
    IO.println \"PASS seeded\"
  else IO.println \"FAIL seeded: resolved without a lakefile or shared writable state\"
  let core := dir / \"core\"
  let ex := core / \".lake\" / \"examples.json.export\"
  let ad := core / \".lake\" / \"adequacy.json.export\"
  let stamp := core / \".lake\" / \"challenge.sha256\"
  IO.FS.writeFile ex \"examples\"
  IO.FS.writeFile ad \"adequacy\"
  let missing ← exportsReady core
  IO.FS.writeFile stamp (← exportStamp core)
  let intact ← exportsReady core
  let args (cfg : String) :=
    comparatorArgv dir ⟨dir / \"packages\", core⟩ cfg intact
  let fresh := comparatorArgv dir ⟨dir / \"packages\", core⟩ \"comparator.json\"
  let routed := (args \"examples.json\").back? == some s!\"--challenge-from-export={ex}\" &&
    (args \"adequacy.json\").back? == some s!\"--challenge-from-export={ad}\" &&
    args \"comparator.json\" == fresh
  IO.FS.writeFile ex \"adequacy\"
  IO.FS.writeFile ad \"examples\"
  let swapped ← exportsReady core
  IO.FS.writeFile ex \"examples\"
  IO.FS.writeFile ad \"\"
  let truncated ← exportsReady core
  IO.FS.removeFile ad
  let incomplete ← exportsReady core
  if !missing && intact && routed && !swapped && !truncated && !incomplete then
    IO.println \"PASS exports\"
  else IO.println \"FAIL exports: invalid pair reused or wrong comparator arguments\"
"

/-- The probe's result line for `name`: `PASS <name>` or `FAIL <name>: <why>`. -/
def resultLine (lines : List String) (name : String) : Option String :=
  lines.find? fun l => l == s!"PASS {name}" || l.startsWith s!"FAIL {name}: "

/-- The lines the probe printed for case `name`, between its `BEGIN` line and its result line. -/
def printed (lines : List String) (name : String) : List String :=
  ((lines.dropWhile (· != s!"BEGIN {name}")).drop 1).takeWhile fun l =>
    l != s!"PASS {name}" && !l.startsWith s!"FAIL {name}: "

def farError : List String :=
  ["GATE 2 sandbox build: FAIL", "  | error: Plugins/P.lean:3:2: unsolved goals", "  | ⊢ False",
   "  (28 lines not shown)"] ++
  ((List.range 12).map fun i => s!"  | warning: Plugins/P.lean:{i + 29}:0: unused") ++
  ["  | error: build failed", "  | error: Child exited with 1", "  | "]

def realBuild : List String :=
  ["GATE 2 sandbox build: FAIL", "  | error: Plugins.P.lean:1:0: Type mismatch",
   "  | error: build failed", "  | error: Child exited with 1", "  | "]

def run (_ : Context) : CheckM Unit := do
  let confirmed := MitosGate.Accept.resolvedExamples MitosGate.Accept.cheatModel
  let first := "Resolving dependencies\nBuilding Models.ToyRequire.Examples\n"
  expect "the pinned comparator reached the examples build after resolving dependencies"
    (confirmed (first ++ "error: build failed\n"))
  expect "missing, displaced or wrong-module build lines do not confirm resolution"
    (!["", "Resolving dependencies\n", "Resolving dependencies\nBuilding Models.ToyRequire\n",
       "diagnostic\n" ++ first, "Resolving dependencies\nBuilding Models.ToyRequire.Examples.Other\n"
      ].any confirmed)
  let some realLake ← Workspace.findOnPath "lake"
    | throw <| IO.userError "no lake on PATH"
  let out ← IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    IO.FS.writeFile (tmp / "lake") fakeLake
    let chmod ← Workspace.runProc "chmod" #["+x", (tmp / "lake").toString]
    unless chmod.exitCode == 0 do throw <| IO.userError s!"chmod failed: {chmod.stderr}"
    IO.FS.writeFile (tmp / "probe.lean") probe
    let path := (← IO.getEnv "PATH").getD ""
    Workspace.runLean (tmp / "probe.lean") 600000 (cwd := some tmp)
      (env := #[("PATH", some s!"{tmp}:{path}"),
        ("MITOS_JUDGMENT_LAKE", some realLake.toString)])
  let lines := out.stdout.splitOn "\n"
  let noResult := s!"no result (probe exit {out.exitCode}): {out.stderr}"
  for c in cases do
    let result := resultLine lines c.name
    expect s!"judgment {c.name}: comparator outcome, gate, cause and cheat-row decision"
      (result == some s!"PASS {c.name}") (result.getD noResult)
  let resolved := resultLine lines "resolve-fails"
  expect "judgment resolve-fails: a judging directory that Lake cannot resolve gives Lake's output"
    (resolved == some "PASS resolve-fails") (resolved.getD noResult)
  let seeded := resultLine lines "seeded"
  expect "judgment: a private copy of the compiled configs still requires Lake resolution"
    (seeded == some "PASS seeded") (seeded.getD noResult)
  let exports := resultLine lines "exports"
  expect "judgment: only a complete, intact challenge pair is routed to the two gate 6 checks"
    (exports == some "PASS exports") (exports.getD noResult)
  expectEq "judgment far-error: the excerpt keeps the first error and the tail"
    (printed lines "far-error") farError
  expectEq "judgment real-build: the excerpt is the whole short log"
    (printed lines "real-build") realBuild

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Judgment
