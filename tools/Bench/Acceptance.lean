import MitosGate.AcceptanceRun
open MitosGate.AcceptanceRun

open MitosGate.AcceptanceEvidence

/-!
A measurement, with no role in CI admission. Each invocation runs on a fresh runner.
All three arms lint the whole inventory and invoke the existing paranoid record check
once per selected plugin. The serial arm uses the same per-plugin command as the split
arms, so each measurement includes the same inventory, Lake and record checks.
-/
namespace Bench.Acceptance

def sample := ["GhaUses", "GoEnv", "GoImport", "GoMod", "ToyRequire"]
#guard valid sample
#guard left sample == ["GhaUses", "ToyRequire"]
#guard right sample == ["GoEnv", "GoImport", "GoMod"]
#guard right (sample ++ ["Another"]) == right sample ++ ["Another"]
#guard !valid (sample ++ ["GoEnv"])
#guard !valid (sample ++ ["--list"])
#guard !valid []
#guard !valid ["GoEnv"]
#guard !valid ["GhaUses"]

#guard receipts (.lint 2) "VERDICT: ACCEPTED\nVERDICT: ACCEPTED"
#guard !receipts (.lint 2) "VERDICT: ACCEPTED"
#guard !receipts (.lint 1) "VERDICT: REJECTED"
#guard receipts (.record "A") "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED"
#guard !receipts (.record "B") "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED"
#guard !receipts (.record "A") "VERDICT: ACCEPTED"
#guard !receipts (.record "A")
  "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED\nVERDICT: ACCEPTED"

def clean : IO Unit := do
  let status ← checked "git" #["status", "--porcelain", "--untracked-files=all"]
  unless status.isEmpty do throw <| IO.userError "checkout changed"

/-- Compute from this job's clean checkout, independently of any artifact. -/
def context (localOnly : Bool) : IO Context := do
  clean
  checkout ".lake/build/bin/mitos-gate" localOnly "GITHUB_RUN_ATTEMPT"

def run (arm : Arm) (out : Option System.FilePath) : IO Unit := do
  let start ← IO.monoMsNow
  let c ← context out.isNone
  let selected := arm.select c.names id
  IO.println s!"{c.commit}\n{c.tree}"
  IO.println s!"inventory {c.names}, selected {selected}"
  IO.println s!"{c.models}  examples/acme/models.lock"
  let slot ← collect "accept-trial" c arm
  unless (← context out.isNone) == c do throw <| IO.userError "acceptance inputs changed"
  if let some dir := out then
    let pair ← required "PAIR"
    let some i := pairs.find? (fun i => toString i == pair)
      | throw <| IO.userError "unexpected pair"
    save dir c i arm slot
  IO.println s!"accept-trial total {(← IO.monoMsNow) - start} ms"

end Bench.Acceptance

open Bench.Acceptance

def main (args : List String) : IO Unit := do
  if let ["verify", dir] := args then
    unless (← required "MEASURE_RESULT") == "success" do
      throw <| IO.userError "measurement jobs did not succeed"
    let c ← context false
    verifyAll dir c
    IO.println s!"Both trial pairs match serial acceptance for {c.names.length} plugins."
    return
  let arm :: rest := args | throw <| IO.userError "expected serial, left or right"
  let some a := arms.find? (·.label == arm)
    | throw <| IO.userError "expected serial, left or right"
  match rest with
  | [] => run a none
  | [dir] => run a (some dir)
  | _ => throw <| IO.userError "expected at most one output directory"
