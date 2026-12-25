module

import RunTest.Record
import RunTest.Suite.Answer
import RunTest.Suite.Blobs
import RunTest.Suite.Digest
import RunTest.Suite.Execution
import RunTest.Suite.Graph
import RunTest.Suite.Impact
import RunTest.Suite.JsonText
import RunTest.Suite.LeanHeader
import RunTest.Suite.LeanLakefile
import RunTest.Suite.QueryJson
import RunTest.Suite.Readers
import RunTest.Suite.Repos
import RunTest.Suite.SnapshotJson

/-!
The `lake test` driver of `run/`, `testDriver` in `run/lakefile.toml`: `lake --dir run test`. It
runs every suite of `run/RunTest/Suite/` in the order of their paths, prints each suite's log, and
exits 0 only when every check passed. With `--record-dir DIR` it also writes `RunTest.Record`'s
evidence, and `mitos-gate suites verify --prefix run-tests` in CI's `prove` job refuses a record
that lacks a file of `run/RunTest/Suite/`.
-/

namespace RunTest

/-- Each suite: its file, relative to the repository root, and its checks, each a name and
whether it passed. -/
def suites : List (String × IO (List (String × Bool))) :=
  [("run/RunTest/Suite/Answer.lean", Suite.Answer.checks),
   ("run/RunTest/Suite/Blobs.lean", Suite.Blobs.checks),
   ("run/RunTest/Suite/Digest.lean", Suite.Digest.checks),
   ("run/RunTest/Suite/Execution.lean", Suite.Execution.checks),
   ("run/RunTest/Suite/Graph.lean", Suite.Graph.checks),
   ("run/RunTest/Suite/Impact.lean", Suite.Impact.checks),
   ("run/RunTest/Suite/JsonText.lean", Suite.JsonText.checks),
   ("run/RunTest/Suite/LeanHeader.lean", Suite.LeanHeader.checks),
   ("run/RunTest/Suite/LeanLakefile.lean", Suite.LeanLakefile.checks),
   ("run/RunTest/Suite/QueryJson.lean", Suite.QueryJson.checks),
   ("run/RunTest/Suite/Readers.lean", Suite.Readers.checks),
   ("run/RunTest/Suite/Repos.lean", Suite.Repos.checks),
   ("run/RunTest/Suite/SnapshotJson.lean", Suite.SnapshotJson.checks)]

/-- The record directory, if any, or `none` for arguments the driver does not take. -/
def parseArgs : List String → Option (Option String)
  | [] => some none
  | ["--record-dir", dir] => some (some dir)
  | _ => none

theorem parseArgs_record : parseArgs ["--record-dir", "d"] = some (some "d") := by decide

theorem parseArgs_refuses :
    parseArgs ["--record-dir"] = none ∧ parseArgs ["--record-dir", "d", "e"] = none ∧
      parseArgs ["--suite", "d"] = none := by
  decide

/-- One check's line of the log, on one line whatever its name holds. -/
def logLine (name : String) (ok : Bool) : String :=
  (if ok then "ok   " else "FAIL ") ++ name.map fun c => if c == '\n' || c == '\r' then ' ' else c

end RunTest

open RunTest in
public def main (args : List String) : IO UInt32 := do
  let some recordDir := parseArgs args
    | IO.eprintln "usage: lake --dir run test -- [--record-dir DIR]"
      return 2
  let mut ran := []
  for (path, checks) in suites.mergeSort fun a b => decide (a.1 ≤ b.1) do
    let results ← try checks catch e => pure [(s!"the suite runs to its end: {e}", false)]
    let log := String.intercalate "\n" (s!"== {path}" :: results.map fun (n, ok) => logLine n ok)
    IO.println log
    ran := ran ++ [(path, results.all (·.2), log ++ "\n")]
  if let some dir := recordDir then
    Record.write dir ran
  let failed := ran.filter (!·.2.1)
  IO.println s!"mitos-run-test: {ran.length} suites, {failed.length} failed"
  return if failed.isEmpty then 0 else 1
