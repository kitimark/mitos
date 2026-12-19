module

public import MitosGate.AcceptanceEvidence
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

namespace MitosGateTest.Suite.AcceptanceEvidence

open MitosGate.AcceptanceEvidence
open System (FilePath)

def hex (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def inputs : MitosGate.AcceptanceEvidence.Context :=
  ⟨"91", "2", hex 40 'a', hex 40 'b', hex 64 'c',
   [("GhaUses", hex 64 'd'), ("GoEnv", hex 64 'e'), ("New", hex 64 'f')]⟩

/-- Independent gate output fixture. Each arm has to lint all three names. -/
def lint : String :=
  String.join (List.replicate 3
    "GATE 0 provenance: PASS\nGATE 1 lint: PASS — 0 violation(s)\nVERDICT: ACCEPTED\n")

def log (p ms : String) : String :=
  "GATE 0 provenance: PASS\nGATE 1 lint: PASS — 0 violation(s)\n" ++
  s!"GATE 2 sandbox build: PASS — built check: 5 module(s), 0 violation(s), {ms} ms\n" ++
  "GATE 3 statements: PASS\nGATE 4 axioms: PASS — propext, Quot.sound, Classical.choice\n" ++
  "GATE 5 kernels: PASS — lean4lean, nanoda, con-leche, con-ron, paranoid\n" ++
  s!"GATE 6 model adequacy: PASS — Models.{p}.model.adequate : Mitos.Model.Adequate Models.{p}.model Models.{p}.model.examples, examples from Models.{p}.Examples\n" ++
  "GATE 7 corpus: PASS — 1 case(s), 1 key(s) in expected.tsv, 0 triage line(s), at most 20 s per case\n" ++
  "  case example: 1 fact(s), 1 key(s)\n" ++
  s!"recorded examples/acme/accepted/{p}.json\nVERDICT: ACCEPTED\n"

def serial : Slot :=
  ⟨lint, [("GhaUses", log "GhaUses" "21"), ("GoEnv", log "GoEnv" "32"), ("New", log "New" "43")]⟩
def workerA : Slot := ⟨lint, [("GhaUses", log "GhaUses" "1")]⟩
def workerB : Slot := ⟨lint, [("GoEnv", log "GoEnv" "2"), ("New", log "New" "3")]⟩

def rejected (root : FilePath) : IO Bool := do
  try
    verifyAll root inputs
    return false
  catch _ => return true

def run (_ : MitosGateTest.Context) : CheckM Unit := do
  let ok := verify inputs.names serial workerA
  expect "both partitions match serial despite different built check times" (ok workerB)
  expect "missing result" (!ok { workerB with records := workerB.records.take 1 })
  expect "duplicate result" (!ok { workerB with records := workerB.records ++ workerB.records })
  expect "out of order" (!ok { workerB with records := workerB.records.reverse })
  expect "extra result" (!ok { workerB with records := workerB.records ++ workerA.records })
  expect "wrong partition" (!verify inputs.names serial workerB workerA)
  expect "incomplete serial" (!verify inputs.names workerA workerA workerB)
  expect "incomplete lint" (!ok { workerB with lint := "" })
  expect "noncanonical run" (!{ inputs with run := "01" }.valid)
  expect "empty inventory" (!{ inputs with records := [] }.valid)
  expect "invalid lock digest" (!{ inputs with models := hex 64 'z' }.valid)
  for (before, after) in [
      ("GATE 0", "GATE 1"), ("0 violation(s)", "1 violation(s)"), ("21 ms", "-1 ms"),
      ("GATE 3 statements: PASS\n", ""), ("axioms", "skipped"),
      (", paranoid", ""), ("Models.GhaUses.model", "Models.Other.model"),
      ("1 case(s)", "2 case(s)"), ("case example:", "case .bad:"), ("  case example: 1 fact(s), 1 key(s)\n", ""),
      ("GhaUses.json", "Wrong.json"), ("VERDICT: ACCEPTED", "VERDICT: REJECTED"),
      ("VERDICT: ACCEPTED", "VERDICT: ACCEPTED\nVERDICT: ACCEPTED")] do
    let bad := (log "GhaUses" "21").replace before after
    expect s!"reject malformed log even with matching copies: {before.trimAscii}"
      ((transcript "GhaUses" bad).isNone)
  IO.FS.withTempDir fun root => do
    for i in [1, 2] do
      save (root / s!"accept-{i}-serial") inputs i .serial serial
      save (root / s!"accept-{i}-left") inputs i .left workerA
      save (root / s!"accept-{i}-right") inputs i .right workerB
    verifyAll root inputs
    let dir := root / "accept-2-left"
    let header := dir / "manifest.txt"
    let orig ← IO.FS.readFile header
    for (name, old, new) in [
        ("version", "mitos-accept-v1", "mitos-accept-v2"), ("run", "91 2", "90 2"),
        ("attempt", "91 2", "91 1"), ("pair", "2 left", "1 left"), ("arm", "left", "right"),
        ("commit", hex 40 'a', hex 40 'b'), ("tree", hex 40 'b', hex 40 'a'),
        ("model", hex 64 'c', hex 64 'd'), ("record", hex 64 'd', hex 64 'e'),
        ("other worker's record", hex 64 'f', hex 64 'a'), ("duplicate", orig, orig ++ orig)] do
      IO.FS.writeFile header (orig.replace old new)
      expect s!"reject stale or malformed {name}" (← rejected root)
    IO.FS.writeFile header orig
    let file := dir / "record-GhaUses.log"
    IO.FS.writeFile file (log "GhaUses" "20")
    expect "even a timing change invalidates the raw log digest" (← rejected root)
    IO.FS.writeFile file ((log "GhaUses" "1").replace "1 fact(s)" "2 fact(s)")
    let changed : Slot := ⟨lint, [("GhaUses", ← IO.FS.readFile file)]⟩
    IO.FS.writeFile header (← changed.header inputs 2 .left)
    expect "regenerated digest cannot hide changed corpus results" (← rejected root)
    IO.FS.writeFile header orig
    IO.FS.writeFile file (log "GhaUses" "1")
    verifyAll root inputs
    IO.FS.writeFile (dir / "extra.log") ""
    expect "unexpected file" (← rejected root)
    IO.FS.removeFile (dir / "extra.log")
    IO.FS.createDir (root / "accept-3-left")
    expect "extra partition" (← rejected root)
    IO.FS.removeDir (root / "accept-3-left")
    IO.FS.removeFile file
    expect "missing file" (← rejected root)
    IO.FS.writeBinFile file ⟨#[0xff]⟩
    expect "invalid UTF-8" (← rejected root)
    IO.FS.writeBinFile file (ByteArray.mk (Array.replicate (1024 * 1024 + 1) 65))
    let tooLarge ← try
      discard <| readText file
      pure false
    catch _ => pure true
    expect "oversized logs are rejected before decoding" tooLarge
    IO.FS.removeFile file
    let link ← Workspace.runProc "ln" #["-s", (root / "accept-1-left" / "record-GhaUses.log").toString,
      file.toString]
    expect "reject symlink to identical bytes" (link.exitCode == 0 && (← rejected root))
    IO.FS.removeDirAll dir
    expect "missing partition" (← rejected root)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.AcceptanceEvidence
