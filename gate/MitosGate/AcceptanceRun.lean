module

public import MitosGate.AcceptanceEvidence
public import MitosGate.Parallel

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

/-- Give each child a private copy of the accepted directory, so even an in-progress write
is invisible to siblings. The gate already gives each judgment a fresh build directory. -/
def isolatedRecord (args : Array String) : IO String :=
  IO.FS.withTempDir fun tmp => do
    let src := (← IO.FS.realPath (AcceptAll.workspace ++ "/accepted")).toString
    let dst := ((← IO.FS.realPath tmp) / "accepted").toString
    discard <| checked "cp" #["-R", "--", src, dst]
    let log ← checked "bwrap" (#["--die-with-parent", "--dev-bind", "/", "/", "--bind", dst, src,
      "--setenv", "GIT_OPTIONAL_LOCKS", "0", "--setenv", "LC_ALL", "C", "--"] ++ args) true
    discard <| checked "diff" #["-qr", "--no-dereference", "--", src, dst]
    return log

/-- Process glue. Keep each child's output together until it can be printed in order. -/
def measure (check : Check) (isolated := false) : IO (String × Nat) := do
  let args := #["exe", "mitos-gate", "accept", "--all"] ++ match check with
    | .lint _ => #["--lint-only"]
    | .record p => #["--record", p]
  let start ← IO.monoMsNow
  let log ← if isolated then isolatedRecord (#["lake"] ++ args) else checked "lake" args true
  let elapsed := (← IO.monoMsNow) - start
  unless receipts check log do
    IO.eprintln log
    throw <| IO.userError "unexpected acceptance output"
  return (log, elapsed)

def gate := ".lake/build/bin/mitos-gate"

/-- Process glue. The native inventory reader checks every record and its
model name. Use the same paranoid child arguments with the prebuilt binary. -/
def direct (mode : AcceptAll.Mode) (p : String) : Array String :=
  #[gate] ++ ((AcceptAll.childArgs mode p (AcceptAll.modelOf p)).drop 2).toArray

example : direct .record "P" = #[gate, "accept", "--workspace", "examples/acme",
  "--plugin", "P", "--model", "Models.P.model", "--paranoid", "--record"] := by decide +kernel

example : direct .lintOnly "P" = #[gate, "accept", "--workspace", "examples/acme",
  "--plugin", "P", "--model", "Models.P.model", "--paranoid", "--lint-only"] := by decide +kernel

def nativeLint (names : List String) : IO String := do
  let parts ← names.mapM fun p => checked "env" (#["LC_ALL=C"] ++ direct .lintOnly p) true
  let log := String.join parts
  unless log == lintLog names.length do throw <| IO.userError "unexpected lint transcript"
  return log

def nativeRecord (p : String) : IO String := do
  let log ← isolatedRecord (direct .record p)
  unless receipts (.record p) log do throw <| IO.userError s!"invalid receipt for {p}"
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

/-- Process glue. The serial and paired controls keep their Lake commands.
The PR worker uses the prebuilt gate and a single queue for all plugins.
Join all children and check every exit before publishing a slot. -/
def collect (tag : String) (c : Context) (arm : Arm) : IO Slot := do
  let selected := arm.select c.names id
  let start ← IO.monoMsNow
  let lint ← if arm == .pr then nativeLint selected else Prod.fst <$> measure (.lint c.names.length)
  let elapsed := (← IO.monoMsNow) - start
  IO.print lint
  IO.println s!"{tag} lint {elapsed} ms"
  let record := fun (plugin : String) => do
    let t ← IO.monoMsNow
    let body ← if arm == .pr then nativeRecord plugin
      else Prod.fst <$> measure (.record plugin) (arm != .serial)
    return (plugin, body, (← IO.monoMsNow) - t)
  let results ← if arm == .serial then selected.mapM record else do
    let jobs ← Parallel.runJobs (if arm == .pr then 5 else 2) selected record
    jobs.toList.mapM IO.ofExcept
  let records ← results.mapM fun (plugin, body, ms) => do
    IO.print body
    IO.println s!"{tag} {plugin} {ms} ms"
    IO.println (← checked "sha256sum" #[MitosGate.AcceptAll.recordPath plugin])
    return (plugin, body)
  return ⟨lint, records⟩

end MitosGate.AcceptanceRun
