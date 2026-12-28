module

meta import MitosRun
meta import ScanReport
public meta import Lean.Elab.Command

/-!
`scan-report` on one snapshot of two repositories, run when this module is built: the exit codes, and
what is written with each. The verdict itself is proved (`MitosRun.Report.passes_iff`). This covers the
program around it.
-/

open Mitos MitosRun

namespace ScanReportTest

meta def oid (c : Char) : String := String.ofList (List.replicate 40 c)

/-- `web` requires the module that `sdk` declares. -/
meta def scan : Snapshot where
  rules := Rules.version
  repos := [⟨"web", "https://example.com/web", oid '1', "MIT", 0, [], []⟩,
    ⟨"sdk", "https://example.com/sdk", oid '2', "MIT", 0, [], []⟩]
  extractors := [⟨"GoMod", "0", [
    ⟨"go.requirement", .runtime, "module", [⟨["module", "version"], some ⟨"go-module", [.field "module"]⟩⟩], false⟩,
    ⟨"go.module", .runtime, "module", [⟨["module"], some ⟨"go-module", [.field "module"]⟩⟩], false⟩]⟩]
  builds := []
  files := [
    ⟨some "GoMod", "web", "go.mod", .read .source (oid 'a')
      [⟨0, ⟨"go.requirement", [⟨"module", ⟨8, 3⟩, "sdk"⟩, ⟨"version", ⟨12, 2⟩, "v1"⟩]⟩⟩]⟩,
    ⟨some "GoMod", "sdk", "go.mod", .read .source (oid 'b')
      [⟨1, ⟨"go.module", [⟨"module", ⟨7, 3⟩, "sdk"⟩]⟩⟩]⟩]

meta def pins (blob : String) : String :=
  "# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)\n" ++
    s!"web\thttps://example.com/web\t{oid '1'}\tgo.mod\t{blob}\tMIT\n" ++
    s!"sdk\thttps://example.com/sdk\t{oid '2'}\tgo.mod\t{oid 'b'}\tMIT\n"

/-- What went wrong, if anything. -/
meta def failures : IO (List String) := IO.FS.withTempDir fun dir => do
  let some bytes := encode scan | return ["the snapshot is not well formed"]
  IO.FS.writeBinFile (dir / "snapshot.jsonl") bytes
  IO.FS.writeFile (dir / "cut.jsonl") "{"
  for (name, blob) in [("same", oid 'a'), ("other", oid 'c')] do
    IO.FS.createDir (dir / name)
    IO.FS.writeFile (dir / name / "pins.tsv") (pins blob)
  for (name, pair) in [("pairs.tsv", "web\tsdk\n"), ("turned.tsv", "sdk\tweb\n")] do
    IO.FS.writeFile (dir / name) ("# requiring\tproviding\n" ++ pair)
  let mut wrong := []
  for (name, file, fixture, pairs, want) in [
      ("the expected pairs", "snapshot.jsonl", "same", "pairs.tsv", (0 : UInt32)),
      ("other pairs", "snapshot.jsonl", "same", "turned.tsv", 1),
      ("another blob", "snapshot.jsonl", "other", "pairs.tsv", 1),
      ("a file that is no snapshot", "cut.jsonl", "same", "pairs.tsv", 2)] do
    let out := dir / s!"out {name}"
    let code ← _root_.main [(dir / file).toString, "--out", out.toString, "--pinned", (dir / fixture).toString,
      "--expect", (dir / pairs).toString]
    let written ← ["report.json", "report.md"].allM fun (f : String) => (out / f).pathExists
    unless code == want && written == (want != 2) do wrong := s!"{name}: exit {code}, written {written}" :: wrong
  return wrong

run_cmd do
  let wrong ← (failures : IO _)
  unless wrong.isEmpty do throwError "scan-report: {wrong}"

end ScanReportTest
