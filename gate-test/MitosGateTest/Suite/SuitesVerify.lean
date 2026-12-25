module

public import MitosGate.SuitesRecord
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate suites verify` end to end, on the binary `lake test` built, for the `lean-tests`
inventory that `prove` verifies the `lean-tests` lanes against: the Lean suites of
the gate, benchmark and PR suite directories in Git `HEAD`. The `gate-tests` inventory has its own cases in
`Suite.SuitesVerifyGateTests`, and its executor's in `Suite.NativeDriver`; two cases
here check that a `gate-tests` record still reads `gate/*-test.sh`, and others that a `run-tests`
record, the one `lake --dir run test` writes and `prove` verifies, reads `run/RunTest/Suite/`.
-/

namespace MitosGateTest.Suite.SuitesVerify

open MitosGate
open System (FilePath)

def suiteDir : String := "gate-test/MitosGateTest/Suite"

def bench := "tools/BenchTest/Suite/A.lean"

def pr := "tools/PRTest/Suite/A.lean"

def runSuiteDir : String := "run/RunTest/Suite"

def runId : String := "4242"

/-- A scratch checkout with four Lean suites, one `run/` suite and one gate script, committed. -/
def makeRepo (repo : FilePath) : IO Unit := do
  IO.FS.createDirAll repo
  discard <| Workspace.git repo #["init", "-q"]
  Workspace.writeFile repo s!"{suiteDir}/A.lean" "-- suite A\n"
  Workspace.writeFile repo s!"{suiteDir}/Vendor.lean" "-- vendor suite\n"
  Workspace.writeFile repo pr "-- PR suite A\n"
  Workspace.writeFile repo bench "-- benchmark suite A\n"
  Workspace.writeFile repo s!"{runSuiteDir}/R.lean" "-- run suite R\n"
  Workspace.writeFile repo "gate/x-test.sh" "#!/bin/sh\n"
  discard <| Workspace.runProc "chmod" #["755", (repo / "gate" / "x-test.sh").toString]
  discard <| Workspace.git repo #["add", "-A"]
  discard <| Workspace.git repo #["commit", "-qm", "fixture"]

/-- One record row: the file, its SHA-256 in the checkout, the exit code and the log name. -/
structure Row where
  path : String
  exit : Nat := 0
  digestOf : Option String := none

def digest (repo : FilePath) (rel : String) : IO String := do
  MitosGate.sha256Hex (← IO.FS.readBinFile (repo / rel))

/-- Write `dir/record.tsv` for shard `0/1` of the checkout's `HEAD`, and one log per row. -/
def writeRecord (repo dir : FilePath) (rows : List Row) : IO Unit := do
  IO.FS.createDirAll dir
  let commit ← Workspace.git repo #["rev-parse", "HEAD"]
  let tree ← Workspace.git repo #["rev-parse", "HEAD^{tree}"]
  let mut lines := #["version=1", s!"run={runId}", s!"commit={commit}", s!"tree={tree}", "shard=0/1"]
  let mut pos := 0
  for r in rows do
    let d ← match r.digestOf with
      | some d => pure d
      | none => digest repo r.path
    let log := SuitesRecord.logFileName pos
    lines := lines.push s!"{r.path}\t{d}\t{r.exit}\t{log}"
    IO.FS.writeFile (dir / log) s!"== {r.path}\nok   fixture\n1 passed, 0 failed\n"
    pos := pos + 1
  IO.FS.writeFile (dir / "record.tsv") (String.intercalate "\n" lines.toList ++ "\n")

/-- Run `suites verify` from the checkout on one shard directory. -/
def verify (ctx : Context) (repo shard : FilePath) (dirPrefix : String) (lane := "success")
    (skipped : List String := []) :
    IO IO.Process.Output :=
  Workspace.runGate ctx.root (#["suites", "verify", "--root", repo.toString, "--prefix", dirPrefix,
    "--job", s!"lane={lane}", "--shards", "1"] ++ (skipped.flatMap (["--skip", ·])).toArray ++ #[shard.toString]) (some repo)
    #[("GITHUB_RUN_ID", some runId)]

def good : List Row := [{ path := s!"{suiteDir}/A.lean" }, { path := s!"{suiteDir}/Vendor.lean" }]

/-- One case: a fresh checkout and record, an `edit` to either, and the expected exit code and
message. -/
def case (ctx : Context) (name : String) (rows : List Row) (code : UInt32) (part : String)
    (edit : FilePath → IO Unit := fun _ => pure ()) (dirPrefix := "lean-tests") (lane := "success") (addBench := true) (addPR := true)
    (skipped : List String := []) :
    CheckM Unit := do
  let out ← IO.FS.withTempDir fun tmp => do
    let repo := tmp / "repo"
    makeRepo repo
    let shard := tmp / "logs" / s!"{dirPrefix}-0"
    let rows := if dirPrefix == "lean-tests" && addBench then rows ++ [{ path := bench }] else rows
    writeRecord repo shard (if dirPrefix == "lean-tests" && addPR then rows ++ [{ path := pr }] else rows)
    edit repo
    verify ctx repo shard dirPrefix lane skipped
  let text := out.stdout ++ out.stderr
  expect name (out.exitCode == code && (text.splitOn part).length > 1)
    s!"exit {out.exitCode}, want {code} and {repr part}; output: {text}"

def run (ctx : Context) : CheckM Unit := do
  expect "the gate binary that lake test builds first is there"
    (← (Workspace.gateBin ctx.root).pathExists) (Workspace.gateBin ctx.root).toString
  case ctx "a complete lean-tests record of the Lean suites in HEAD is accepted" good 0
    "lean-tests: verified 4 suites across 1 shards"
  let vendor := s!"{suiteDir}/Vendor.lean"
  let first : List Row := [{ path := s!"{suiteDir}/A.lean" }]
  case ctx "a suite that is skipped by name needs no row" first 0 s!"lean-tests: skipped {vendor}" (skipped := [vendor])
  case ctx "a skip hides no other suite" [] 1 "expected 3 suite rows, got 2" (skipped := [vendor])
  case ctx "a suite that is skipped and has a row is refused" good 1 "expected 3 suite rows, got 4" (skipped := [vendor])
  case ctx "a name that is no suite cannot be skipped" first 1 "a name that is skipped is no suite"
    (skipped := [vendor, s!"{suiteDir}/Gone.lean"])
  case ctx "a suite of another inventory cannot be skipped" first 1 "a name that is skipped is no suite"
    (skipped := [vendor, s!"{runSuiteDir}/R.lean"])
  case ctx "only the suites of lake test can be skipped" [{ path := s!"{runSuiteDir}/R.lean" }] 2
    "--skip requires the lean-tests prefix" (dirPrefix := "run-tests") (skipped := [s!"{runSuiteDir}/R.lean"])
  case ctx "a record that omits the vendor suite is refused" [{ path := s!"{suiteDir}/A.lean" }] 1
    "expected 4 suite rows, got 3"
  case ctx "a failed vendor log cannot pass under a successful row" good 1
    s!"invalid suite log for {suiteDir}/Vendor.lean"
    (edit := fun repo => IO.FS.writeFile (repo / ".." / "logs" / "lean-tests-0" / "001.log")
      s!"== {suiteDir}/Vendor.lean\nFAIL vendor check\n1 passed, 0 failed\n")
  case ctx "passing gate suites cannot hide an omitted tool" good 1
    "expected 4 suite rows, got 3" (addBench := false)
  case ctx "a failed tool still fails a successful lane" (good ++ [{ path := bench, exit := 1 }]) 1
    s!"suite {bench} exited 1" (addBench := false)
  case ctx "a repeated tool is rejected" (good ++ [{ path := bench }]) 1
    "expected 4 suite rows, got 5"
  case ctx "a stale tool source is rejected" good 1 s!"suite differs from the checkout: {bench}"
    (edit := fun repo => Workspace.writeFile repo bench "-- mutation\n")
  case ctx "a missing benchmark log cannot pass" good 1 "extra or incomplete shard evidence files"
    (edit := fun repo => IO.FS.removeFile (repo / ".." / "logs" / "lean-tests-0" / "002.log"))
  case ctx "an unexpected benchmark row is rejected"
    (good ++ [{ path := s!"{suiteDir}/A.lean" }]) 1 "suite row 2 does not match" (addBench := false)
  case ctx "a missing tool directory cannot pass" good 1
    "tools/BenchTest/Suite directory is not a regular directory"
    (edit := fun repo => IO.FS.removeDirAll (repo / "tools/BenchTest/Suite"))
  case ctx "a forged tool row is rejected"
    (good ++ [{ path := bench, digestOf := some (String.ofList (List.replicate 64 '0')) }]) 1
    "suite row 2 does not match" (addBench := false)
  case ctx "passing gate and benchmark suites cannot hide an omitted PR suite" good 1
    "expected 4 suite rows, got 3" (addPR := false)
  let throughBench := good ++ [{ path := bench }]
  let lastRow (name : String) (row : Row) (part : String) :=
    case ctx name (throughBench ++ [row]) 1 part (addBench := false) (addPR := false)
  lastRow "a PR suite failed despite a successful lane" { path := pr, exit := 7 } s!"suite {pr} exited 7"
  lastRow "repeating the same-named benchmark is no PR result" { path := bench } "suite row 3 does not match"
  lastRow "a forged PR digest is rejected"
    { path := pr, digestOf := some (String.ofList (List.replicate 64 '0')) } "suite row 3 does not match"
  case ctx "a stale PR suite is rejected" good 1 s!"suite differs from the checkout: {pr}"
    (edit := fun repo => Workspace.writeFile repo pr "-- mutation\n")
  case ctx "a tool record from an earlier commit is rejected" good 1 "different run/checkout identity"
    (edit := fun repo => do discard <| Workspace.git repo #["commit", "--allow-empty", "-qm", "next"])
  let log (repo : FilePath) := repo / ".." / "logs" / "lean-tests-0" / "003.log"
  case ctx "a missing PR log cannot pass" good 1 "extra or incomplete shard evidence files"
    (edit := fun repo => IO.FS.removeFile (log repo))
  for (name, text) in [
      ("empty", ""), ("missing check", s!"== {pr}\n0 passed, 0 failed\n"),
      ("swapped", s!"== {bench}\nok   fixture\n1 passed, 0 failed\n"),
      ("failure hidden by exit zero", s!"== {pr}\nFAIL fixture\n1 passed, 0 failed\n"),
      ("wrong count", s!"== {pr}\nok   fixture\n2 passed, 0 failed\n")] do
    case ctx s!"a malformed PR log cannot pass: {name}" good 1 s!"invalid suite log for {pr}"
      (edit := fun repo => IO.FS.writeFile (log repo) text)
  case ctx "a suite that failed is refused"
    [{ path := s!"{suiteDir}/A.lean" }, { path := s!"{suiteDir}/Vendor.lean", exit := 1 }] 1
    s!"suite {suiteDir}/Vendor.lean exited 1"
  case ctx "a row whose digest is not the suite's is refused"
    [{ path := s!"{suiteDir}/A.lean", digestOf := some (String.ofList (List.replicate 64 '0')) },
      { path := s!"{suiteDir}/Vendor.lean" }] 1 "suite row 0 does not match"
  case ctx "rows out of the inventory's order are refused"
    [{ path := s!"{suiteDir}/Vendor.lean" }, { path := s!"{suiteDir}/A.lean" }] 1 "suite row 0 does not match"
  case ctx "a failed lane is refused" good 1 "job lane result is failure, not success" (lane := "failure")
  case ctx "a suite file that Git does not track is refused" good 1 "suite inventory differs from Git HEAD"
    (edit := fun repo => Workspace.writeFile repo s!"{suiteDir}/C.lean" "-- untracked\n")
  case ctx "a suite changed after its commit is refused" good 1
    s!"suite differs from the checkout: {suiteDir}/A.lean"
    (edit := fun repo => Workspace.writeFile repo s!"{suiteDir}/A.lean" "-- changed\n")
  case ctx "a directory in the suite directory is refused" good 1 s!"not a Lean suite file: {suiteDir}/Sub"
    (edit := fun repo => Workspace.writeFile repo s!"{suiteDir}/Sub/W.lean" "-- nested\n")
  case ctx "a file that is not a Lean suite in the suite directory is refused" good 1
    s!"not a Lean suite file: {suiteDir}/README.md"
    (edit := fun repo => Workspace.writeFile repo s!"{suiteDir}/README.md" "suites\n")
  case ctx "a hidden file in the suite directory is refused" good 1
    s!"not a Lean suite file: {suiteDir}/.A.lean"
    (edit := fun repo => Workspace.writeFile repo s!"{suiteDir}/.A.lean" "-- hidden\n")
  case ctx "a suite that is a symbolic link is refused" good 1 s!"not a regular suite file: {suiteDir}/Vendor.lean"
    (edit := fun repo => do
      IO.FS.removeFile (repo / suiteDir / "Vendor.lean")
      discard <| Workspace.runProc "ln" #["-s", "A.lean", (repo / suiteDir / "Vendor.lean").toString])
  case ctx "a committed file that is not a Lean suite is refused" good 1
    s!"not a Lean suite file in the checkout: {suiteDir}/notes.txt"
    (edit := fun repo => do
      Workspace.writeFile repo s!"{suiteDir}/notes.txt" "x\n"
      discard <| Workspace.git repo #["add", "-A"]
      discard <| Workspace.git repo #["commit", "-qm", "notes"]
      IO.FS.removeFile (repo / suiteDir / "notes.txt"))
  case ctx "a Lean suite committed as executable is refused" good 1
    s!"suite is not a regular file in the checkout: {suiteDir}/A.lean"
    (edit := fun repo => do
      discard <| Workspace.git repo #["update-index", "--chmod=+x", s!"{suiteDir}/A.lean"]
      discard <| Workspace.git repo #["commit", "-qm", "mode"])
  case ctx "a prefix with no inventory is refused before any record is read" good 2
    "has no inventory for --prefix gate-tests-extra" (dirPrefix := "gate-tests-extra")
  case ctx "a gate-tests record still lists gate/*-test.sh" [{ path := "gate/x-test.sh" }] 0
    "gate-tests: verified 1 suites across 1 shards" (dirPrefix := "gate-tests")
  case ctx "a gate-tests record of the Lean suites is refused" good 1 "expected 1 suite rows, got 2"
    (dirPrefix := "gate-tests")
  let runner : Row := { path := s!"{runSuiteDir}/R.lean" }
  case ctx "a run-tests record of the run/ suites in HEAD is accepted" [runner] 0
    "run-tests: verified 1 suites across 1 shards" (dirPrefix := "run-tests")
  case ctx "the runner row is missing" [] 1 "expected 1 suite rows, got 0" (dirPrefix := "run-tests")
  case ctx "the runner row appears twice" [runner, runner] 1 "expected 1 suite rows, got 2"
    (dirPrefix := "run-tests")
  case ctx "the runner failed" [{ runner with exit := 1 }] 1 s!"suite {runner.path} exited 1"
    (dirPrefix := "run-tests")
  case ctx "a runner record from a previous commit is refused" [runner] 1 "different run/checkout identity"
    (dirPrefix := "run-tests") (edit := fun repo => do
      discard <| Workspace.git repo #["commit", "--allow-empty", "-qm", "next"])
  case ctx "a run-tests record of the gate-test Lean suites is refused" good 1 "expected 1 suite rows, got 2"
    (dirPrefix := "run-tests")

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.SuitesVerify
