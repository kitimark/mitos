module

import MitosRun

/-!
`scan-report`: what the evaluation says of a snapshot that `mitos scan` saved. It writes `report.json`
and `report.md` (`MitosRun.Report`), and compares the designated files of a fixture with the blobs that
the scan read, and the repository pairs between them with the expected ones. It needs no clone, no
worker and no network. IO glue: `Report.of` and `Report.passes` decide.
-/

open MitosRun

private def reportUsage : String :=
  "usage: scan-report <snapshot.jsonl> --out <new dir> [--pinned <fixture> [--expect <pairs.tsv>]]"

/-- The fixture's designated files, joined to the repositories of the snapshot by URL. -/
private def designated (s : Mitos.Snapshot) (fixture : System.FilePath) :
    RunM (List (Pinned × String)) := do
  let file := fixture / "pins.tsv"
  let pins ← orAbort file.toString (readFetchedPins (← readText file))
  let repos := s.repos.map fun r => ⟨r.name, r.url, r.commit, r.licence⟩
  return (← orAbort file.toString (pinJoin repos (pins.map (·.1)))).zip (pins.map (·.2))

private def run (file out : System.FilePath) (pinned expect : Option System.FilePath) :
    RunM UInt32 := do
  let s ← orAbort file.toString (readSnapshot (← IO.FS.readBinFile file))
  let pins ← (pinned.mapM (designated s) : RunM _)
  let want ← expect.mapM fun e => do orAbort e.toString (readPairs (← readText e))
  if ← out.pathExists then throw s!"{out} exists; --out takes a new directory"
  let r := Report.of (view s) (pins.getD [])
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "report.md") (renderMd r)
  IO.FS.writeFile (out / "report.json") ((Lean.toJson r).compress ++ "\n")
  let ok := r.passes want
  IO.println s!"scan-report: {r.observations.length} observations, {r.edges.length} edges, \
    {r.pinned.countP (·.same)} of {r.pinned.length} designated files, {r.pinnedPairs.length} pairs: \
    {if ok then "as expected" else "NOT as expected"}"
  return if ok then 0 else 1

public def main (args : List String) : IO UInt32 := do
  let (file, out, pinned, expect) ← match args with
    | [file, "--out", out] => pure (file, out, none, none)
    | [file, "--out", out, "--pinned", p] => pure (file, out, some p, none)
    | [file, "--out", out, "--pinned", p, "--expect", e] => pure (file, out, some p, some e)
    | _ => IO.eprintln reportUsage; return 2
  try
    match ← (run file out (pinned.map .mk) (expect.map .mk)).run with
    | .ok code => return code
    | .error why => IO.eprintln (printable s!"scan-report: {why}"); return 2
  catch e =>
    IO.eprintln (printable s!"scan-report: {e}")
    return 2
