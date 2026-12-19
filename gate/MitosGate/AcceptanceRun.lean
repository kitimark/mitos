module

public import MitosGate.AcceptanceEvidence

@[expose] public section

/-! IO shared by the timing control and CI. The gate derives the inventory from
the checkout. Each record command runs the existing paranoid acceptance and
checks the regenerated records against Git. Timing is informational. -/
namespace MitosGate.AcceptanceRun

open Lean (Json)
open AcceptanceEvidence

/-- Process glue. Never continue from a failed child or parse its output as a plan. -/
def checked (cmd : String) (args : Array String) (raw := false) : IO String := do
  let result ← runOutput cmd args
  if result.exitCode != 0 then
    IO.eprintln result.stdout
    IO.eprintln result.stderr
    throw <| IO.userError s!"{cmd} exited {result.exitCode}"
  return if raw then result.stdout else result.stdout.trimAscii.toString

def measure (tag : String) (check : Check) : IO String := do
  let (label, args) := match check with
    | .lint _ => ("lint", #["--lint-only"])
    | .record p => (p, #["--record", p])
  let start ← IO.monoMsNow
  let log ← checked "lake" (#["exe", "mitos-gate", "accept", "--all"] ++ args) true
  let elapsed := (← IO.monoMsNow) - start
  IO.print log
  unless receipts check log do throw <| IO.userError "unexpected acceptance output"
  IO.println s!"{tag} {label} {elapsed} ms"
  return log

def inventory (gate : String) : IO (List String) := do
  let text ← checked gate #["accept", "--all", "--list"]
  let .ok names := (Json.parse text >>= Lean.fromJson? (α := List String))
    | throw <| IO.userError "invalid plugin list"
  unless valid names do throw <| IO.userError "unsafe inventory or empty partition"
  return names

def required (key : String) : IO String := do
  let some value ← IO.getEnv key | throw <| IO.userError s!"missing {key}"
  return value

def digest (path : String) : IO String := do
  let result ← checked "sha256sum" #["--", path]
  let [hash, file] := result.splitOn "  " | throw <| IO.userError "bad digest output"
  unless file == path && MitosGate.isDigest hash.toList do throw <| IO.userError "bad digest"
  return hash

def checkout (gate : String) (localOnly : Bool) (attemptKey : String) : IO Context := do
  let names ← inventory gate
  let [commit, tree] := (← checked "git" #["rev-parse", "HEAD", "HEAD^{tree}"]).splitOn "\n"
    | throw <| IO.userError "bad git identity"
  if !localOnly then
    unless commit == (← required "GITHUB_SHA") do
      throw <| IO.userError "checkout does not match workflow revision"
  let run ← if localOnly then pure "1" else required "GITHUB_RUN_ID"
  let attempt ← if localOnly then pure "1" else required attemptKey
  let models ← digest "examples/acme/models.lock"
  let records ← names.mapM fun p => do return (p, ← digest (MitosGate.AcceptAll.recordPath p))
  let c : Context := { run, attempt, commit, tree, models, records }
  unless c.valid do throw <| IO.userError "invalid acceptance context"
  return c

def collect (tag : String) (c : Context) (arm : Arm) : IO Slot := do
  let selected := arm.select c.names id
  let lint ← measure tag (.lint c.names.length)
  let records ← selected.mapM fun plugin => do
    let body ← measure tag (.record plugin)
    IO.println (← checked "sha256sum" #[MitosGate.AcceptAll.recordPath plugin])
    return (plugin, body)
  return ⟨lint, records⟩

end MitosGate.AcceptanceRun
