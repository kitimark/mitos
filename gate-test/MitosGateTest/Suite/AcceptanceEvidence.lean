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
  ⟨"91", "2", hex 40 'a', hex 40 'b', ["GhaUses", "GoEnv", "New"], []⟩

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
inventory, and the compiled verifier reconstructs the context. Only
the expensive gate children are simulated. GoEnv stays in flight
until New and Other have run beside it. -/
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
      let d := s!"Models/{p}/Corpus/"
      put (d ++ "pins.tsv") (MitosGate.Corpus.pinsHeader ++ "\nexample\tx\t-\t-\t-\n")
      put (d ++ "cases/example") "key"
      put (d ++ "expected.tsv") (MitosGate.Corpus.expectedHeader ++ "\nexample\tm\tname=key\n")
      put (d ++ "triage.tsv") (MitosGate.Corpus.triageHeader ++ "\n")
      Workspace.writeFile tmp (p ++ ".log") (log p "9")
    Workspace.writeFile tmp "lint.log" (lintLog 1)
    let gate := ".lake/build/bin/mitos-gate"
    Workspace.writeFile repo gate "#!/bin/sh
set -eu
wait_for() {
  for i in $(seq 100); do
    if [ -f \"$1\" ]; then return; fi
    sleep 0.05
  done
  echo \"timed out waiting for $1\" >&2
  exit 1
}
mode=${9:---judge}
test \"$*\" = \"accept --workspace examples/acme --plugin $5 --model Models.$5.model --paranoid${9:+ $9}\"
echo \"$mode $5\" >> ../calls
case \"$mode\" in
  --lint-only) cat ../lint.log ;;
  --judge)
    case \"$5:$STOP_AT\" in
      GoEnv:overlap)
        touch ../started
        wait_for ../third ;;
      New:overlap)
        wait_for ../started
        touch ../second ;;
      Other:overlap)
        wait_for ../second
        touch ../third ;;
      *:serial)
        mkdir ../exclusive
        sleep 0.1
        rmdir ../exclusive ;;
      New:change) echo changed > examples/acme/Plugins/New.lean ;;
      New:fail) cat ../New.log; exit 1 ;;
    esac
    cat ../\"$5\".log ;;
  *) exit 2 ;;
esac
[ \"$mode\" != \"${STOP_AT:-}\" ] || exit 1
"
    Workspace.runOk "chmod" #["+x", (repo / gate).toString]
    discard <| Workspace.git repo #["add", "-A"]
    discard <| Workspace.git repo #["commit", "-qm", "fixture"]
    let sha ← Workspace.git repo #["rev-parse", "HEAD"]
    let invoke (args : Array String) (attempt := "3") (stopAt := "") (commit := sha) :=
      Workspace.runGate ctx.root (#["accept-ci"] ++ args) (some repo)
        #[("PATH", some s!"{tmp}:/usr/bin:/bin"), ("GITHUB_RUN_ID", some "88"),
          ("MITOS_BUILD_ATTEMPT", some attempt), ("GITHUB_RUN_ATTEMPT", some "4"),
          ("GITHUB_SHA", some commit), ("STOP_AT", some stopAt)] (some 30000)
    let run ← invoke #["run", "--shard", "0/1", "--jobs", "5", (out / "accept-0").toString] "3" "overlap"
    expect "one worker judges all plugins" (run.exitCode == 0) (run.stdout ++ run.stderr)
    let calls := (← IO.FS.readFile (tmp / "calls")).splitOn "\n"
    expectEq "one complete lint pass before any judgment" (calls.take 4)
      ["--lint-only GhaUses", "--lint-only GoEnv", "--lint-only New", "--lint-only Other"]
    expectEq "each plugin is judged once" ((calls.drop 4).mergeSort)
      ["", "--judge GhaUses", "--judge GoEnv", "--judge New", "--judge Other"]
    let check := #["verify", "--shards", "1", "success", out.toString]
    let good ← invoke check
    expect "a retry can verify the result of the same build"
      (good.exitCode == 0 && good.stdout == "Verified acceptance for 4 plugins.\n") good.stderr
    let refuse (label : String) (r : IO.Process.Output) : CheckM Unit :=
      expect label (r.exitCode != 0 && !r.stderr.contains "PANIC") (r.stdout ++ r.stderr)
    refuse "a different build cannot reuse a successful result" (← invoke check "2")
    refuse "another workflow revision" (← invoke check "3" "" inputs.tree)
    refuse "failed matrix with complete artifacts" (← invoke #["verify", "--shards", "1", "failure", out.toString])
    for stop in ["--lint-only", "--judge"] do
      let dir := tmp / "failed"
      refuse s!"child exits nonzero after complete {stop} output"
        (← invoke #["run", "--shard", "0/1", "--jobs", "5", dir.toString] "3" stop)
      expect "failed child produced no evidence" (!(← dir.pathExists))
    for stop in ["change", "fail"] do
      let dir := tmp / stop
      refuse s!"one of four plugins fails despite complete receipts: {stop}"
        (← invoke #["run", "--shard", "0/1", "--jobs", "5", dir.toString] "3" stop)
      expect "no partial slot" (!(← dir.pathExists))
      put "Plugins/New.lean" "-- synthetic fixture\n"
    for (spec, jobs) in [("0/0", "1"), ("2/2", "1"), ("0/5", "1"), ("00/1", "1"),
        ("0/1", "0"), ("0/1", "-1"), ("0/1", "01")] do
      refuse s!"invalid shard {spec} or jobs {jobs}"
        (← invoke #["run", "--shard", spec, "--jobs", jobs, (tmp / "invalid").toString])
    refuse "retired worker"
      (← invoke #["run", "accept-1", (tmp / "retired").toString])
    refuse "serial timing control cannot supply a PR result"
      (← invoke #["run", "serial", (tmp / "serial").toString])
    let record := tmp / "GhaUses.log"
    for (old, new) in [("case example:", "case missing:"), ("1 row(s) in expected", "2 row(s) in expected"),
        ("1 observation(s)", "0 observation(s)"), ("1 distinct\n", "0 distinct\n"), ("GATE 3 statements: PASS\n", "")] do
      IO.FS.removeDirAll (out / "accept-0")
      IO.FS.writeFile record ((log "GhaUses" "9").replace old new)
      let emit ← invoke #["run", "--shard", "0/1", "--jobs", "5", (out / "accept-0").toString]
      expect "regenerate the worker's manifest for the altered transcript" (emit.exitCode == 0) emit.stderr
      refuse s!"reject altered gate or corpus with matching digest: {old.trimAscii}" (← invoke check)
    IO.FS.writeFile record (log "GhaUses" "9")
    IO.FS.removeDirAll (out / "accept-0")
    refuse "missing acceptance worker" (← invoke check)
    let restore ← invoke #["run", "--shard", "0/1", "--jobs", "5", (out / "accept-0").toString]
    expect "restored evidence verifies" (restore.exitCode == 0 && (← invoke check).exitCode == 0)
    let manifestPath := out / "accept-0" / "manifest.txt"
    let header ← IO.FS.readFile manifestPath
    for identity in ["0 left", "0 right", "1 serial", "0 pr", "0 pr-0-of-2"] do
      IO.FS.writeFile manifestPath (header.replace "0 pr-0-of-1" identity)
      refuse s!"wrong manifest identity {identity}" (← invoke check)
    IO.FS.writeFile manifestPath header
    let pluginLog := out / "accept-0" / "judge-New.log"
    IO.FS.removeFile pluginLog
    refuse "missing judgment log" (← invoke check)
    IO.FS.writeFile pluginLog (log "New" "8")
    refuse "changed judgment log" (← invoke check)
    IO.FS.writeFile pluginLog (log "New" "9")
    expect "restored log verifies" ((← invoke check).exitCode == 0)
    IO.FS.createDir (out / "accept-1")
    refuse "extra acceptance worker" (← invoke check)
    IO.FS.removeDir (out / "accept-1")
    let pair := tmp / "pair"
    IO.FS.createDir pair
    let verifyPair := #["verify", "--shards", "2", "success", pair.toString]
    for k in [0, 1] do
      let dir := pair / s!"accept-{k}"
      let result ← invoke #["run", "--jobs", "1", "--shard", s!"{k}/2", dir.toString] "3" "serial"
      expect s!"worker {k} of two" (result.exitCode == 0) result.stderr
      let expected := if k == 0 then ["GhaUses", "New"] else ["GoEnv", "Other"]
      exactDirectory dir ("manifest.txt" :: "lint.log" :: expected.map logName)
      expectEq "each shard lints the full inventory" (← IO.FS.readFile (dir / "lint.log")) (lintLog 4)
      if k == 0 then refuse "missing second shard" (← invoke verifyPair)
    expect "both shards verified" ((← invoke verifyPair).exitCode == 0)
    refuse "wrong configured count" (← invoke #["verify", "--shards", "1", "success", pair.toString])
    refuse "zero shards" (← invoke #["verify", "--shards", "0", "success", pair.toString])
    let l := pair / "accept-0"
    let r := pair / "accept-1"
    let swap : IO Unit := do
      IO.FS.rename l (tmp / "swap")
      IO.FS.rename r l
      IO.FS.rename (tmp / "swap") r
    swap
    refuse "swapped shard artifacts" (← invoke verifyPair)
    swap
    let header ← IO.FS.readFile (r / "manifest.txt")
    for wrong in ["pr-0-of-2", "pr-1-of-3"] do
      IO.FS.writeFile (r / "manifest.txt") (header.replace "pr-1-of-2" wrong)
      refuse s!"reject stale shard identity {wrong}" (← invoke verifyPair)
    IO.FS.writeFile (r / "manifest.txt") header
    expect "restored pair verifies" ((← invoke verifyPair).exitCode == 0)
    let skip (ps : List String) := (ps.flatMap fun p => ["--skip", s!"examples/acme/Plugins/{p}.lean"]).toArray
    let some_ := skip ["New", "GhaUses"]
    let few := tmp / "few"
    IO.FS.createDir few
    let runAll (skipped : Array String) (dir : FilePath) :=
      invoke (#["run"] ++ skipped ++ #["--shard", "0/1", "--jobs", "5", (dir / "accept-0").toString])
    let verifyAt (skipped : Array String) (dir : FilePath) :=
      invoke (#["verify"] ++ skipped ++ #["--shards", "1", "success", dir.toString])
    let before := (← IO.FS.readFile (tmp / "calls")).length
    let result ← runAll some_ few
    expect "a worker that skips two plugins" (result.exitCode == 0) result.stderr
    let calls := (((← IO.FS.readFile (tmp / "calls")).drop before).toString.splitOn "\n").filter
      (·.startsWith "--judge")
    expectEq "a skipped plugin is not judged, and each other one is" calls.mergeSort ["--judge GoEnv", "--judge Other"]
    exactDirectory (few / "accept-0") ["manifest.txt", "lint.log", "judge-GoEnv.log", "judge-Other.log"]
    expectEq "it still lints every plugin" (← IO.FS.readFile (few / "accept-0" / "lint.log")) (lintLog 4)
    let result ← verifyAt some_ few
    expectEq "the verifier says which plugins were skipped" (result.exitCode, result.stdout) (0,
      "Verified acceptance for 2 plugins.\nSkipped New, which main's ledger holds a pass of.\n" ++
        "Skipped GhaUses, which main's ledger holds a pass of.\n")
    refuse "a skipped plugin that the verifier does not skip" (← verifyAt #[] few)
    refuse "one of two skipped plugins that the verifier does not skip" (← verifyAt (skip ["New"]) few)
    refuse "a plugin that the verifier skips and the worker judged" (← verifyAt (skip ["New"]) out)
    refuse "a skipped plugin that is not in the inventory" (← verifyAt (skip ["Gone"]) few)
    refuse "a skipped path that is no plugin" (← verifyAt #["--skip", "eval/cheats/admit"] few)
    refuse "a plugin skipped twice" (← verifyAt (skip ["New", "New"]) few)
    let none_ := tmp / "none"
    IO.FS.createDir none_
    let every := skip ["GhaUses", "GoEnv", "New", "Other"]
    let result ← runAll every none_
    expect "a worker that skips every plugin" (result.exitCode == 0) result.stderr
    expect "verifies when the verifier skips every plugin too" ((← verifyAt every none_).exitCode == 0)
    refuse "and not when the verifier skips none" (← verifyAt #[] none_)
    put "Plugins/GoEnv.lean" "-- changed\n"
    refuse "changed plugin in the verifier checkout" (← invoke check)

def run (ctx : MitosGateTest.Context) : CheckM Unit := do
  requiredCi ctx
  let ok := verify inputs.names serial workerA
  expect "both partitions match serial despite different built check times" (ok workerB)
  expect "missing result" (!ok { workerB with logs := workerB.logs.take 1 })
  expect "duplicate result" (!ok { workerB with logs := workerB.logs ++ workerB.logs })
  expect "out of order" (!ok { workerB with logs := workerB.logs.reverse })
  expect "extra result" (!ok { workerB with logs := workerB.logs ++ workerA.logs })
  expect "wrong partition" (!verify inputs.names serial workerB workerA)
  expect "incomplete serial" (!verify inputs.names workerA workerA workerB)
  expect "incomplete lint" (!ok { workerB with lint := "" })
  expect "noncanonical run" (!{ inputs with run := "01" }.valid)
  expect "a skipped plugin outside the inventory" (!{ inputs with skipped := ["Other"] }.valid)
  expect "empty inventory" (!{ inputs with names := [] }.valid)
  expect "invalid tree" (!{ inputs with tree := hex 40 'z' }.valid)
  for (before, after) in [
      ("GATE 0", "GATE 1"), ("0 violation(s)", "1 violation(s)"), ("21 ms", "-1 ms"),
      ("GATE 3 statements: PASS\n", ""), ("axioms", "skipped"),
      (", paranoid", ""), ("Models.GhaUses.model", "Models.Other.model"),
      ("1 case(s)", "2 case(s)"), ("case example:", "case .bad:"), ("  case example: 1 observation(s), 1 distinct\n", ""),
      ("VERDICT: ACCEPTED", "VERDICT: REJECTED"),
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
        ("version", "mitos-accept-v2", "mitos-accept-v1"), ("run", "91 2", "90 2"),
        ("attempt", "91 2", "91 1"), ("pair", "2 left", "1 left"), ("arm", "left", "right"),
        ("commit", hex 40 'a', hex 40 'b'), ("tree", hex 40 'b', hex 40 'a'),
        ("plugin", "plugin GhaUses", "plugin Other"),
        ("other worker's plugin", "plugin New\n", ""), ("duplicate", orig, orig ++ orig)] do
      IO.FS.writeFile header (orig.replace old new)
      expect s!"reject stale or malformed {name}" (← rejected root)
    IO.FS.writeFile header orig
    let file := dir / "judge-GhaUses.log"
    IO.FS.writeFile file (log "GhaUses" "20")
    expect "even a timing change invalidates the raw log digest" (← rejected root)
    IO.FS.writeFile file ((log "GhaUses" "1").replace "1 observation(s)" "2 observation(s)")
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
    let link ← Workspace.runProc "ln" #["-s", (root / "accept-1-left" / "judge-GhaUses.log").toString,
      file.toString]
    expect "reject symlink to identical bytes" (link.exitCode == 0 && (← rejected root))
    IO.FS.removeDirAll dir
    expect "missing partition" (← rejected root)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.AcceptanceEvidence
