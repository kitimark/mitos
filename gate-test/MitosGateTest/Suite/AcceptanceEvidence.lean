module

public import MitosGate.AcceptanceCi
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace
public import MitosGateTest.TrialFixture

@[expose] public section

namespace MitosGateTest.Suite.AcceptanceEvidence

open MitosGate.AcceptanceEvidence
open System (FilePath)
open MitosGateTest.TrialFixture

def hex (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def inputs : MitosGate.AcceptanceEvidence.Context :=
  ⟨"91", "2", hex 40 'a', hex 40 'b', hex 64 'c',
   [("GhaUses", hex 64 'd'), ("GoEnv", hex 64 'e'), ("New", hex 64 'f')]⟩

/-- Independent gate output fixture. Each arm has to lint all three names. -/
def lint : String :=
  String.join (List.replicate 3
    "GATE 0 provenance: PASS\nGATE 1 lint: PASS — 0 violation(s)\nVERDICT: ACCEPTED\n")

def serial : Slot :=
  ⟨lint, [("GhaUses", log "GhaUses" "21"), ("GoEnv", log "GoEnv" "32"), ("New", log "New" "43")]⟩
def workerA : Slot := ⟨lint, [("GhaUses", log "GhaUses" "1")]⟩
def workerB : Slot := ⟨lint, [("GoEnv", log "GoEnv" "2"), ("New", log "New" "3")]⟩

def rejected (root : FilePath) : IO Bool := do
  try
    verifyAll root inputs
    return false
  catch _ => return true

/-- Four checked-out plugins and one case per model. The gate itself discovers the
inventory and records, and the compiled verifier reconstructs the context. Only
the expensive Lake children are simulated. GoEnv holds its private write open
until New has finished and the scheduler starts Other in the free slot. -/
def requiredCi (ctx : MitosGateTest.Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let repo := tmp / "repo"
    let out := tmp / "out"
    let acme := repo / "examples/acme"
    IO.FS.createDirAll repo
    IO.FS.createDir out
    discard <| Workspace.git repo #["init", "-q"]
    let put := Workspace.writeFile acme
    for p in ["GhaUses", "GoEnv", "New", "Other"] do
      put s!"Plugins/{p}.lean" "-- synthetic fixture\n"
      put s!"accepted/{p}.json" ("{\"plugin\":\"" ++ p ++ "\",\"model\":\"Models." ++ p ++ ".model\"}\n")
      let d := s!"Models/{p}/Corpus/"
      put (d ++ "pins.tsv") (MitosGate.Corpus.pinsHeader ++ "\nexample\tx\t-\t-\t-\n")
      put (d ++ "cases/example") "key"
      put (d ++ "expected.tsv") (MitosGate.Corpus.expectedHeader ++ "\nexample\trequires\tm\tkey\n")
      put (d ++ "triage.tsv") (MitosGate.Corpus.triageHeader ++ "\n")
      Workspace.writeFile tmp (p ++ ".log") (log p "9")
    let data := (← MitosGate.Accept.modelFiles acme).toList
    let hashes ← MitosGate.sha256Many (data.map Prod.snd)
    put "models.lock" (MitosGate.Accept.renderLock ((data.map Prod.fst).zip hashes))
    discard <| Workspace.git repo #["add", "-A"]
    discard <| Workspace.git repo #["commit", "-qm", "fixture"]
    let sha ← Workspace.git repo #["rev-parse", "HEAD"]
    Workspace.writeFile tmp "lint.log" (lintLog 4)
    Workspace.writeFile tmp "lake" "#!/bin/sh
set -eu
wait_for() {
  for i in $(seq 100); do
    if [ -f \"$1\" ]; then return; fi
    sleep 0.05
  done
  echo \"timed out waiting for $1\" >&2
  exit 1
}
echo \"$*\" >> ../calls
case \"$*\" in
  'exe mitos-gate accept --all --lint-only') cat ../lint.log ;;
  'exe mitos-gate accept --all --record '*)
    records=examples/acme/accepted
    case \"$6:$STOP_AT\" in
      GoEnv:)
        touch \"$records/busy\" ../started
        wait_for ../third
        rm \"$records/busy\" ;;
      New:)
        wait_for ../started
        test ! -e \"$records/busy\"
        touch ../second ;;
      Other:)
        test -f ../second
        touch ../third ;;
      New:change) echo changed > \"$records/New.json\" ;;
      New:fail) cat ../New.log; exit 1 ;;
    esac
    cat ../\"$6\".log ;;
  *) exit 2 ;;
esac
[ \"$5\" != \"${STOP_AT:-}\" ] || exit 1
"
    Workspace.runOk "chmod" #["+x", (tmp / "lake").toString]
    let invoke (args : Array String) (attempt := "3") (stopAt := "") (commit := sha) :=
      Workspace.runGate ctx.root (#["accept-ci"] ++ args) (some repo)
        #[("PATH", some s!"{tmp}:/usr/bin:/bin"), ("GITHUB_RUN_ID", some "88"),
          ("MITOS_BUILD_ATTEMPT", some attempt), ("GITHUB_RUN_ATTEMPT", some "4"),
          ("GITHUB_SHA", some commit), ("STOP_AT", some stopAt)] (some 30000)
    for worker in ["accept-0", "accept-1"] do
      let run ← invoke #["run", worker, (out / worker).toString]
      expect s!"required worker {worker}" (run.exitCode == 0) (run.stdout ++ run.stderr)
    let calls := (← IO.FS.readFile (tmp / "calls")).splitOn "\n"
    expectEq "each worker lints every plugin before its own records" (calls.take 3)
      ["exe mitos-gate accept --all --lint-only", "exe mitos-gate accept --all --record GhaUses",
       "exe mitos-gate accept --all --lint-only"]
    expectEq "the second worker ran exactly its three records" ((calls.drop 3).mergeSort)
      ["", "exe mitos-gate accept --all --record GoEnv", "exe mitos-gate accept --all --record New",
       "exe mitos-gate accept --all --record Other"]
    let check := #["verify", "success", out.toString]
    let good ← invoke check
    expect "a retry can verify both slots of the same build"
      (good.exitCode == 0 && good.stdout == "Both partitions verified for 4 plugins.\n") good.stderr
    let refuse (label : String) (r : IO.Process.Output) : CheckM Unit :=
      expect label (r.exitCode != 0 && !r.stderr.contains "PANIC") (r.stdout ++ r.stderr)
    refuse "a different build cannot reuse successful slots" (← invoke check "2")
    refuse "another workflow revision" (← invoke check "3" "" inputs.tree)
    refuse "failed matrix with complete artifacts" (← invoke #["verify", "failure", out.toString])
    for stop in ["--lint-only", "--record"] do
      let dir := tmp / "failed"
      refuse s!"child exits nonzero after complete {stop} output"
        (← invoke #["run", "accept-0", dir.toString] "3" stop)
      expect "failed child produced no evidence" (!(← dir.pathExists))
    for stop in ["change", "fail"] do
      let dir := tmp / stop
      refuse s!"one of three records fails despite complete receipts: {stop}"
        (← invoke #["run", "accept-1", dir.toString] "3" stop)
      expect "no partial slot or leaked record edit"
        (!(← dir.pathExists) && (← Workspace.git repo #["status", "--porcelain"]).isEmpty)
    refuse "serial timing control cannot supply a PR result"
      (← invoke #["run", "serial", (tmp / "serial").toString])
    let record := tmp / "GhaUses.log"
    for (old, new) in [("case example:", "case missing:"), ("1 key(s) in expected", "2 key(s) in expected"),
        ("1 fact(s)", "0 fact(s)"), ("1 key(s)\n", "0 key(s)\n"), ("GATE 3 statements: PASS\n", "")] do
      IO.FS.removeDirAll (out / "accept-0")
      IO.FS.writeFile record ((log "GhaUses" "9").replace old new)
      let emit ← invoke #["run", "accept-0", (out / "accept-0").toString]
      expect "regenerate the worker's manifest for the altered transcript" (emit.exitCode == 0) emit.stderr
      refuse s!"reject altered gate or corpus with matching digest: {old.trimAscii}" (← invoke check)
    IO.FS.writeFile record (log "GhaUses" "9")
    IO.FS.removeDirAll (out / "accept-0")
    refuse "missing acceptance worker" (← invoke check)
    let restore ← invoke #["run", "accept-0", (out / "accept-0").toString]
    expect "restored pair verifies" (restore.exitCode == 0 && (← invoke check).exitCode == 0)
    IO.FS.createDir (out / "accept-2")
    refuse "extra acceptance worker" (← invoke check)
    IO.FS.removeDir (out / "accept-2")
    put "accepted/GoEnv.json" "{}\n"
    refuse "changed record in the verifier checkout" (← invoke check)

def run (ctx : MitosGateTest.Context) : CheckM Unit := do
  requiredCi ctx
  -- Same successful records in both pairs. GoImport and ToyRequire swap workers.
  let names := ["GhaUses", "GoEnv", "GoImport", "GoMod", "ToyRequire"]
  let slot (ps : List String) : Slot :=
    ⟨lintLog names.length, ps.map fun p => (p, log p "1")⟩
  let agreesWithSerial := verify names (slot names)
  expect "the new split covers every serial result"
    (agreesWithSerial (slot ["GhaUses", "GoImport"]) (slot ["GoEnv", "GoMod", "ToyRequire"]))
  expect "the old split fails even with all five results"
    (!agreesWithSerial (slot ["GhaUses", "ToyRequire"]) (slot ["GoEnv", "GoImport", "GoMod"]))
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
