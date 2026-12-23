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
or as the case says; any other command runs the real Lake, at `@LAKE@`. The path is in the script,
because the gate clears the environment of its own Lake runs. -/
def fakeLake : String := "#!/usr/bin/env bash
set -euo pipefail
if [ \"${1-}\" != comparator ]; then exec '@LAKE@' \"$@\"; fi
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
  let verdict := Cheats.Verdict.ofGate result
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

/-- Resolves the judging directory it starts in, as the gate does. -/
def resolveProbe : String :=
  "import MitosGate.Accept
open MitosGate.Accept

def main : IO UInt32 := do
  let dir ← IO.currentDir
  initLakeState dir
  if let some out ← resolvePins dir ⟨dir / \"packages\", dir / \"core\"⟩ then
    IO.eprint out
    return 1
  return 0
"

open MitosGate.Accept Lean in
/-- A local package whose configured remote is absent. The checked-out revision resolves
offline. A different pin must fail even though the package is usable by path. Its lakefile is code,
so Lake compiles it, and a gate run with `LEAN_GITHASH` set must leave a compiled configuration that
the comparator's steps, which run without that variable, load as it is. -/
def checkResolution (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let dir ← IO.FS.realPath tmp
    let pkg := dir / "packages" / "Fixture"
    let core := dir / "core"
    let url := s!"file://{dir}/absent"
    Workspace.writeFile pkg "lakefile.lean" "import Lake\nopen Lake DSL\npackage Fixture\n"
    -- Lake makes a package's `.lake` when it loads a lakefile that is code, and the gate mounts the
    -- packages read-only. Core's packages are built, so each has one.
    Workspace.writeFile pkg ".gitignore" ".lake\n"
    IO.FS.createDir (pkg / ".lake")
    discard <| Workspace.git pkg #["init", "-q"]
    discard <| Workspace.git pkg #["remote", "add", "origin", url]
    discard <| Workspace.git pkg #["add", "lakefile.lean", ".gitignore"]
    discard <| Workspace.git pkg #["commit", "-q", "-m", "fixture"]
    let head ← Workspace.git pkg #["rev-parse", "HEAD"]
    IO.FS.writeFile (dir / "lean-toolchain") (← IO.FS.readFile (ctx.root / "lean-toolchain"))
    let entry := Json.mkObj [("name", "Fixture"), ("type", "git"), ("url", url),
      ("inputRev", head), ("inherited", false), ("subDir", .null), ("configFile", "lakefile.lean")]
    for other in [entry.setObjVal! "subDir" "nested", entry.setObjVal! "name" "../escape",
                  entry.setObjVal! "type" "path"] do
      expect "judgment leaves unsupported package layouts unchanged" (resolvedPackage? other).isNone
        other.compress
    for rev in ["0000000000000000000000000000000000000000", head] do
      let pin := entry.setObjVal! "rev" (.str rev)
      let manifest := Json.mkObj [("version", "1.3.0"), ("name", "fixtureCore"),
        ("lakeDir", ".lake"), ("packages", .arr #[pin])]
      let lake ← IO.ofExcept (judgeLake manifest.compress)
      Workspace.writeFile core "lakefile.toml" lake.coreLakefile
      Workspace.writeFile core "lake-manifest.json" lake.coreManifest
      IO.FS.writeFile (dir / "lakefile.toml") lake.lakefile
      let file := dir / "lake-manifest.json"
      IO.FS.writeFile file lake.manifest
      let builds : MitosGate.Builds := ⟨dir / "packages", core⟩
      discard <| seedJudgeLake dir builds true
      -- A missed build must not leave a partial workspace for the explicit resolve.
      let original ← IO.FS.readFile (dir / ".lake" / "package-overrides.json")
      Workspace.writeFile (judgeConfigs core) "seed" "clean"
      Workspace.writeFile dir ".lake/build/partial" "stale"
      let matched ← resolveWithModel dir builds lake
      let overrides ← IO.FS.readFile (dir / ".lake" / "package-overrides.json")
      let seeded ← IO.FS.readFile (dir / ".lake" / "config" / "seed")
      expect "a missing stamp restores the private Lake state without installing paths"
        (!matched && seeded == "clean" && !(← (dir / ".lake" / "build").pathExists) &&
          overrides == original) overrides
      let result ← resolvePins dir builds (some lake)
      let actual ← IO.FS.readFile (dir / ".lake" / "package-overrides.json")
      let json ← IO.ofExcept (Json.parse actual)
      let pkgs ← IO.ofExcept (json.getObjValD "packages").getArr?
      expect "judgment retains the original manifest" ((← IO.FS.readFile file) == lake.manifest) actual
      if rev != head then
        expect "judgment installs no overrides on a wrong pin" (result.isSome && pkgs.isEmpty) actual
      else
        let localPkg := ((pin.setObjVal! "type" "path").setObjVal! "dir" "packages/Fixture").setObjVal!
          "copy" (.bool false)
        expect "judgment uses the checked directory after successful resolution"
          (result.isNone && pkgs == #[localPkg]) (result.getD actual)
        let args := lakeArgv dir builds lakeState #["resolve-deps"]
        let again ← MitosGate.runOutput "bwrap" args dir
        expect "Lake can load the resolved workspace without manifest warnings"
          (again.exitCode == 0 && !again.stderr.contains "manifest out of date") again.stderr
        IO.FS.removeDirAll (dir / ".lake")
        IO.FS.writeFile (dir / "resolve.lean") resolveProbe
        let first ← Workspace.runLean (dir / "resolve.lean") 600000 (cwd := some dir)
          (env := #[("LEAN_GITHASH", some "0000000000000000000000000000000000000000")])
        expect "judgment resolves with LEAN_GITHASH set for the gate" (first.exitCode == 0)
          first.stderr
        let args := lakeArgv dir builds lakeState #["resolve-deps"] (← MitosGate.CoreBuild.lakeOptions)
        let reused ← MitosGate.runOutput "bwrap" args dir
        expect "Lake loads the configurations compiled with LEAN_GITHASH set for the gate, read-only"
          (reused.exitCode == 0) (reused.stdout ++ reused.stderr)

open MitosGate.Accept in
def checkModelExports : CheckM Unit := do
  let eligible := modelEligible true true
  expect "model build eligibility requires valid challenges and local package support"
    (eligible modelPins && !modelEligible false true modelPins && !modelEligible true false modelPins)
  for (path, hash) in modelPins do
    let rest := modelPins.erase (path, hash)
    expect s!"absent or changed {path} forces fresh exports"
      (!eligible rest && !eligible ((path, "changed") :: rest))
  let source := challenge "ToyRequire" cheatModel
  expect "both the plugin and generated challenge must match"
    (matchesChallenge "ToyRequire" source && !matchesChallenge "Other" source &&
     !matchesChallenge "ToyRequire" (source ++ " ") &&
     !matchesChallenge "ToyRequire" (challenge "ToyRequire" "Models.Other.model"))
  let args := fun cfg c m => comparatorArgv "/d" ⟨"/p", "/k"⟩ cfg c m
  for config in ["examples.json", "adequacy.json"] do
    expect s!"{config} can use only its own pair of exports"
      (args config true true == args config false false ++
        #[s!"--challenge-from-export=/k/.lake/{config}.export",
          s!"--solution-from-export=/k/.lake/{config}.model.export"] &&
       args config false true == args config false false)
  expect "a model match cannot supply a plugin challenge or plugin solution"
    (args "comparator.json" true true == args "comparator.json" false false)
  let verified := fun cfg => comparatorArgv "/d" ⟨"/p", "/k"⟩ cfg (verifiedChallenge := true)
  expect "a verified challenge supplies only the plugin challenge"
    (verified "comparator.json" == args "comparator.json" false false ++
      #["--challenge-from-export=/k/.lake/plugin.challenge.export"] &&
     ["examples.json", "adequacy.json", "other"].all fun cfg => verified cfg == args cfg false false)
  IO.FS.withTempDir fun dir => do
    let entry := dir / "core"
    let lib := dir / ".lake" / "build" / "lib" / "lean"
    let exports := modelPlan.map Prod.fst
    expect "the stamp covers the generated challenge and its export"
      (exports.contains "plugin.challenge.export" && modelArtifacts.contains "Challenge/ToyRequire.olean")
    for name in exports do Workspace.writeFile entry (".lake/" ++ name) name
    for name in modelArtifacts do Workspace.writeFile lib name name
    let stamp ← modelStamp entry dir
    for path in exports.map (entry / ".lake" / ·) ++ modelArtifacts.map (lib / ·) do
      let old ← IO.FS.readFile path
      IO.FS.writeFile path "changed"
      expect s!"the model stamp binds {old}" ((← modelStamp entry dir) != stamp)
      IO.FS.writeFile path old
    IO.FS.removeFile (lib / "Models/ToyRequire.olean")
    let missing ← (modelStamp entry dir).toBaseIO
    expect "an incomplete model cannot supply a stamp" (!missing.isOk)

open MitosGate.Accept in
def checkCoreProbe : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let root := tmp / ".lake" / "judge-core"
    let other := s!".probe-{← IO.Process.getPID}"
    Workspace.writeFile root other "busy"
    let (chosen, temporary) ← coreBuildRoot
      { mitosRoot := tmp, workspace := tmp, plugin := "P", model := "Models.P.model" }
    if temporary then IO.FS.removeDirAll chosen
    expect "a worker with the same PID keeps its probe and both workers can use the shared build"
      (!temporary && chosen == root && (← root.readDir).map (·.fileName) == #[other] &&
        (← IO.FS.readFile (root / other)) == "busy")

open MitosGate.Accept in
def checkModelBuild : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let id ← MitosGate.sha256 "test"
    let some src := modelRun tmp id | throw <| IO.userError "missing run directory"
    expect "an invocation may not supply a path for compiled modules"
      (modelRun tmp "../run" == none && modelRun tmp (id ++ "/x") == none &&
       src == tmp / (".models-" ++ id))
    let dst := tmp / "private"
    for f in modelBuildFiles do Workspace.writeFile src f f
    Workspace.writeFile src "lib/lean/Plugins/ToyRequire.olean" "unexpected"
    let stamp ← modelBuildStamp src
    copyModelBuild src dst stamp
    let files ← IO.ofExcept (← (regularFiles dst).run)
    expect "only the four modules' artifacts, traces, index and C files enter the private build"
      (files.size == 28 && files.all modelBuildFiles.contains &&
       modelArtifacts.all (fun f => files.contains ("lib/lean/" ++ f)))
    let c := "ir/Models/ToyRequire.c"
    IO.FS.writeFile (dst / c) "private"
    expect "the private build cannot change the shared C source" ((← modelBuildStamp src) == stamp)
    for f in [c, "lib/lean/Models/ToyRequire.trace", "lib/lean/Challenge/ToyRequire.olean"] do
      IO.FS.writeFile (src / f) "changed"
      expect s!"a changed {f} cannot seed a build" (!(← (copyModelBuild src dst stamp).toBaseIO).isOk)
      IO.FS.writeFile (src / f) f
    IO.FS.removeFile (src / c)
    expect "an incomplete build cannot seed a judgment" (!(← (copyModelBuild src dst stamp).toBaseIO).isOk)

def run (ctx : Context) : CheckM Unit := do
  checkModelBuild
  checkCoreProbe
  checkResolution ctx
  checkModelExports
  let reuses := MitosGate.Accept.useExports true false MitosGate.Accept.cheatModel
  let tc := "leanprover/lean4:v4.37.1"
  expect "only the audited Lean revision and matching toolchain may reuse challenge exports"
    (reuses MitosGate.Accept.exportRevision tc &&
      !reuses "other" tc && !reuses MitosGate.Accept.exportRevision "leanprover/lean4:v4.36.0")
  let rev := MitosGate.Accept.exportRevision
  let model := MitosGate.Accept.cheatModel
  expect "cached challenges cannot defer resolution to a comparator when installing overrides"
    (MitosGate.Accept.usePackageOverrides true false model rev tc &&
      !MitosGate.Accept.comparatorMayResolve true true true)
  expect "a paranoid run builds its own challenges"
    (!MitosGate.Accept.useExports true true model rev tc)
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
    IO.FS.writeFile (tmp / "lake") (fakeLake.replace "@LAKE@" realLake.toString)
    let chmod ← Workspace.runProc "chmod" #["+x", (tmp / "lake").toString]
    unless chmod.exitCode == 0 do throw <| IO.userError s!"chmod failed: {chmod.stderr}"
    IO.FS.writeFile (tmp / "probe.lean") probe
    let path := (← IO.getEnv "PATH").getD ""
    Workspace.runLean (tmp / "probe.lean") 600000 (cwd := some tmp)
      (env := #[("PATH", some s!"{tmp}:{path}")])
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
