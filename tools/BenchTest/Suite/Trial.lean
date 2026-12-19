module

public import MitosGate.AcceptanceEvidence
public import MitosGate.ContentId
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.TrialFixture
public import MitosGateTest.Workspace
public import TestSupport.Offline

@[expose] public section

/-!
Replay the real benchmark verification command against a two-plugin checkout. Both
the CLI and the test derive identity from Git. Only the test writes evidence. The
synthetic event and elapsed times carry no credentials and never start a workflow.
-/
namespace BenchTest.Suite.Trial

open MitosGate.AcceptanceEvidence MitosGateTest
open System (FilePath)

def repoInputs (root repo : FilePath) : IO MitosGate.AcceptanceEvidence.Context := do
  IO.FS.createDirAll repo
  discard <| Workspace.git repo #["init", "-q"]
  let put := Workspace.writeFile repo
  put ".gitignore" "/.lake/\n"
  let bin := Workspace.gateBin repo
  IO.FS.createDirAll (repo / ".lake" / "build" / "bin")
  let link ← Workspace.runProc "ln" #["-s", (Workspace.gateBin root).toString, bin.toString]
  unless link.exitCode == 0 do throw <| IO.userError link.stderr
  let models := "examples/acme/models.lock"
  put models "fixture\n"
  let digest (path : String) := do MitosGate.ContentId.sha256Hex (← IO.FS.readBinFile (repo / path))
  let records ← ["GhaUses", "GoEnv"].mapM fun p => do
    put s!"examples/acme/Plugins/{p}.lean" "-- inventory only\n"
    let file := s!"examples/acme/accepted/{p}.json"
    put file ("{\"plugin\":\"" ++ p ++ "\",\"model\":\"Models." ++ p ++ ".model\"}\n")
    return (p, ← digest file)
  discard <| Workspace.git repo #["add", "-A"]
  discard <| Workspace.git repo #["commit", "-qm", "fixture"]
  return ⟨"17", "2", ← Workspace.git repo #["rev-parse", "HEAD"],
    ← Workspace.git repo #["rev-parse", "HEAD^{tree}"], ← digest models, records⟩

def trial (ctx : MitosGateTest.Context) (repo dir : FilePath) (sha status : String) :
    IO IO.Process.Output :=
  TestSupport.offline repo "lean" #["-DwarningAsError=true", "--run",
    (ctx.root / "tools/Bench/Acceptance.lean").toString, "verify", dir.toString]
    #["GITHUB_RUN_ID=17", "GITHUB_RUN_ATTEMPT=2", s!"GITHUB_SHA={sha}", s!"MEASURE_RESULT={status}"]

def run (ctx : MitosGateTest.Context) : CheckM Unit := do
  match ← (TestSupport.tracked ctx.root #["tools/Bench/Acceptance.lean"]).toBaseIO with
  | .error e =>
    expect "use the tracked benchmark command" false (toString e)
    return
  | .ok () => expect "use the tracked benchmark command" true
  IO.FS.withTempDir fun tmp => do
    let repo := tmp / "repo"
    let evidence := tmp / "evidence"
    IO.FS.createDir evidence
    let c ← repoInputs ctx.root repo
    let lint := String.join (List.replicate 2
      "GATE 0 provenance: PASS\nGATE 1 lint: PASS — 0 violation(s)\nVERDICT: ACCEPTED\n")
    let record := TrialFixture.log
    for i in [1, 2] do
      save (evidence / s!"accept-{i}-serial") c i .serial
        ⟨lint, [("GhaUses", record "GhaUses" "50"), ("GoEnv", record "GoEnv" "90")]⟩
      save (evidence / s!"accept-{i}-left") c i .left ⟨lint, [("GhaUses", record "GhaUses" "8")]⟩
      save (evidence / s!"accept-{i}-right") c i .right ⟨lint, [("GoEnv", record "GoEnv" "3")]⟩
    let invoke := trial ctx repo evidence
    let verdict := "Both trial pairs match serial acceptance for 2 plugins."
    let good ← invoke c.commit "success"
    expect "the real benchmark CLI and gate agree despite synthetic time differences"
      (good.exitCode == 0 && good.stdout.trimAscii.toString == verdict) (good.stdout ++ good.stderr)
    let refuse (name sha status msg : String) : CheckM Unit := do
      let bad ← invoke sha status
      expect name (bad.exitCode != 0 && !bad.stdout.contains verdict &&
        (bad.stdout ++ bad.stderr).contains msg) (bad.stdout ++ bad.stderr)
    refuse "failed measurement jobs" c.commit "failure" "measurement jobs did not succeed"
    refuse "stale workflow head" c.tree "success" "checkout does not match workflow revision"
    -- Change one result and regenerate its *matching* manifest. A digest check alone
    -- would miss this faster worker returning a different answer.
    let right := evidence / "accept-2-right"
    IO.FS.removeDirAll right
    let changed := (record "GoEnv" "1").replace "case example:" "case different:"
    save right c 2 .right ⟨lint, [("GoEnv", changed)]⟩
    refuse "a faster second pair with different evidence cannot pass"
      c.commit "success" "pair 2: incomplete or inconsistent acceptance logs"
    let pin (path : String) := (TestSupport.tracked repo #[path]).toBaseIO
    let models := "examples/acme/models.lock"
    expect "a tracked fixture is usable" (← pin models).isOk
    Workspace.writeFile repo models "different\n"
    expect "changed fixture bytes stop the suite" !(← pin models).isOk
    Workspace.writeFile repo "new.py" ""
    expect "an untracked command cannot substitute for a pinned input" !(← pin "new.py").isOk

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end BenchTest.Suite.Trial
