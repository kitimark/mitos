import MitosGate.AcceptanceEvidence

open MitosGate.AcceptanceEvidence

/-!
A measurement, with no role in CI admission. Each invocation runs on a fresh runner.
All three arms lint the whole inventory and invoke the existing paranoid record check
once per selected plugin. The serial arm uses the same per-plugin command as the split
arms, so each measurement includes the same inventory, Lake and record checks.
-/
namespace Bench.Acceptance

open Lean (Json)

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

/-- Process glue. Never continue from a failed child or parse its output as a plan. -/
def checked (cmd : String) (args : Array String) (raw := false) : IO String := do
  let result ← IO.Process.output { cmd, args }
  if result.exitCode != 0 then
    IO.eprintln result.stdout
    IO.eprintln result.stderr
    throw <| IO.userError s!"{cmd} exited {result.exitCode}"
  return if raw then result.stdout else result.stdout.trimAscii.toString

#guard receipts (.lint 2) "VERDICT: ACCEPTED\nVERDICT: ACCEPTED"
#guard !receipts (.lint 2) "VERDICT: ACCEPTED"
#guard !receipts (.lint 1) "VERDICT: REJECTED"
#guard receipts (.record "A") "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED"
#guard !receipts (.record "B") "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED"
#guard !receipts (.record "A") "VERDICT: ACCEPTED"
#guard !receipts (.record "A")
  "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED\nVERDICT: ACCEPTED"

def measure (check : Check) : IO String := do
  let (label, args) := match check with
    | .lint _ => ("lint", #["--lint-only"])
    | .record p => (p, #["--record", p])
  let start ← IO.monoMsNow
  let log ← checked "lake" (#["exe", "mitos-gate", "accept", "--all"] ++ args) true
  let elapsed := (← IO.monoMsNow) - start
  IO.print log
  unless receipts check log do throw <| IO.userError "unexpected acceptance output"
  IO.println s!"accept-trial {label} {elapsed} ms"
  return log

def inventory : IO (List String) := do
  let text ← checked ".lake/build/bin/mitos-gate" #["accept", "--all", "--list"]
  let .ok names := (Json.parse text >>= Lean.fromJson? (α := List String))
    | throw <| IO.userError "invalid plugin list"
  unless valid names do throw <| IO.userError "unsafe inventory or empty partition"
  return names

def clean : IO Unit := do
  let status ← checked "git" #["status", "--porcelain", "--untracked-files=all"]
  unless status.isEmpty do throw <| IO.userError "checkout changed"

def required (key : String) : IO String := do
  let some value ← IO.getEnv key | throw <| IO.userError s!"missing {key}"
  return value

def digest (path : String) : IO String := do
  let result ← checked "sha256sum" #["--", path]
  let [hash, file] := result.splitOn "  " | throw <| IO.userError "bad digest output"
  unless file == path && MitosGate.isDigest hash.toList do throw <| IO.userError "bad digest"
  return hash

/-- Compute from this job's clean checkout, independently of any artifact. -/
def context (localOnly : Bool) : IO Context := do
  clean
  let names ← inventory
  let [commit, tree] := (← checked "git" #["rev-parse", "HEAD", "HEAD^{tree}"]).splitOn "\n"
    | throw <| IO.userError "bad git identity"
  if !localOnly then
    unless commit == (← required "GITHUB_SHA") do
      throw <| IO.userError "checkout does not match workflow revision"
  let run ← if localOnly then pure "1" else required "GITHUB_RUN_ID"
  let attempt ← if localOnly then pure "1" else required "GITHUB_RUN_ATTEMPT"
  let models ← digest "examples/acme/models.lock"
  let records ← names.mapM fun p => do return (p, ← digest (MitosGate.AcceptAll.recordPath p))
  let c : Context := { run, attempt, commit, tree, models, records }
  unless c.valid do throw <| IO.userError "invalid acceptance context"
  return c

def run (arm : Arm) (out : Option System.FilePath) : IO Unit := do
  let start ← IO.monoMsNow
  let c ← context out.isNone
  let selected := arm.select c.names id
  IO.println s!"{c.commit}\n{c.tree}"
  IO.println s!"inventory {c.names}, selected {selected}"
  IO.println s!"{c.models}  examples/acme/models.lock"
  let lint ← measure (.lint c.names.length)
  let records ← selected.mapM fun plugin => do
    let body ← measure (.record plugin)
    IO.println (← checked "sha256sum" #[MitosGate.AcceptAll.recordPath plugin])
    return (plugin, body)
  unless (← context out.isNone) == c do throw <| IO.userError "acceptance inputs changed"
  if let some dir := out then
    let pair ← required "PAIR"
    let some i := pairs.find? (fun i => toString i == pair)
      | throw <| IO.userError "unexpected pair"
    save dir c i arm ⟨lint, records⟩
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
