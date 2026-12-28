module

public import MitosGate.AcceptanceEvidence
public import MitosGate.Parallel
public import MitosGate.UnitView

@[expose] public section

/-! IO shared by the timing control and CI. The gate derives the inventory from
the checkout. Each judge command runs the paranoid acceptance of one plugin.
The gate gives each judgment a fresh build directory and writes nothing in the checkout, so
sibling judgments share it. Timing is informational. -/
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

/-- Process glue. Keep each child's output together until it can be printed in order. -/
def measure (check : Check) : IO (String × Nat) := do
  let args := #["exe", "mitos-gate", "accept", "--all"] ++ match check with
    | .lint _ => #["--lint-only"]
    | .judge p => #["--judge", p]
  let start ← IO.monoMsNow
  let log ← checked "lake" args true
  let elapsed := (← IO.monoMsNow) - start
  unless receipts check log do
    IO.eprintln log
    throw <| IO.userError "unexpected acceptance output"
  return (log, elapsed)

def gate := ".lake/build/bin/mitos-gate"

/-- Process glue. The native inventory reader checks every plugin's
name. Use the same paranoid child arguments with the prebuilt binary. -/
def direct (mode : AcceptAll.Mode) (p : String) : Array String :=
  #[gate] ++ ((AcceptAll.childArgs mode p (AcceptAll.modelOf p)).drop 2).toArray

example : direct .judge "P" = #[gate, "accept", "--workspace", "examples/acme",
  "--plugin", "P", "--model", "Models.P.model", "--paranoid"] := by decide +kernel

example : direct .lintOnly "P" = #[gate, "accept", "--workspace", "examples/acme",
  "--plugin", "P", "--model", "Models.P.model", "--paranoid", "--lint-only"] := by decide +kernel

def nativeLint (names : List String) : IO String := do
  let parts ← names.mapM fun p => checked "env" (#["LC_ALL=C"] ++ direct .lintOnly p) true
  let log := String.join parts
  unless log == lintLog names.length do throw <| IO.userError "unexpected lint transcript"
  return log

/-- One judgment by the built binary. The workspace is checked against Git before and after the
batch. After `mitos-gate units plan` the gate sees only the files that the plugin declares. -/
def nativeJudge (p : String) : IO String := do
  let log ← UnitView.withinIfEnabled "." s!"examples/acme/Plugins/{p}.lean" fun _ view =>
    checked "env" (#["LC_ALL=C"] ++ view ++ direct .judge p) true
  unless receipts (.judge p) log do throw <| IO.userError s!"invalid receipt for {p}"
  return log

def inventory (gate : String) : IO (List String) := do
  let text ← checked gate #["accept", "--all", "--list"]
  let .ok names := (Json.parse text >>= Lean.fromJson? (α := List String))
    | throw <| IO.userError "invalid plugin list"
  unless validInventory names do throw <| IO.userError "unsafe or empty inventory"
  return names

def required (key : String) : IO String := do
  let some value ← IO.getEnv key | throw <| IO.userError s!"missing {key}"
  return value

def checkout (gate : String) (localOnly : Bool) (attemptKey : String) (skipped : List String := []) :
    IO Context := do
  let names ← inventory gate
  let [commit, tree] := (← checked "git" #["rev-parse", "HEAD", "HEAD^{tree}"]).splitOn "\n"
    | throw <| IO.userError "bad git identity"
  if !localOnly then
    unless commit == (← required "GITHUB_SHA") do
      throw <| IO.userError "checkout does not match workflow revision"
  let run ← if localOnly then pure "1" else required "GITHUB_RUN_ID"
  let attempt ← if localOnly then pure "1" else required attemptKey
  let c : Context := { run, attempt, commit, tree, names, skipped }
  unless c.valid do throw <| IO.userError "invalid acceptance context"
  return c

/-- Process glue. The serial and paired controls keep their Lake commands.
The PR worker uses the prebuilt gate and a queue for its shard.
Join all children and check every exit before publishing a slot. -/
def collect (tag : String) (c : Context) (arm : Arm) (jobs : Nat := 2) : IO Slot := do
  let native := match arm with | .pr _ => true | _ => false
  unless native || valid c.names do throw <| IO.userError "empty trial partition"
  let selected := arm.select c.judged id
  let start ← IO.monoMsNow
  let lint ← if native then nativeLint c.names else Prod.fst <$> measure (.lint c.names.length)
  let elapsed := (← IO.monoMsNow) - start
  IO.print lint
  IO.println s!"{tag} lint {elapsed} ms"
  let judge := fun (plugin : String) => do
    let t ← IO.monoMsNow
    let body ← if native then nativeJudge plugin else Prod.fst <$> measure (.judge plugin)
    return (plugin, body, (← IO.monoMsNow) - t)
  let results ← if arm == .serial then selected.mapM judge else do
    let jobs ← Parallel.runJobs jobs selected judge
    jobs.toList.mapM IO.ofExcept
  let logs ← results.mapM fun (plugin, body, ms) => do
    IO.print body
    IO.println s!"{tag} {plugin} {ms} ms"
    return (plugin, body)
  return ⟨lint, logs⟩

end MitosGate.AcceptanceRun
