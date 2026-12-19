import MitosGate.AcceptAll

/-!
A measurement, with no role in CI admission. Each invocation runs on a fresh runner.
All three arms lint the whole inventory and invoke the existing paranoid record check
once per selected plugin. The serial arm uses the same per-plugin command as the split
arms, so each measurement includes the same inventory, Lake and record checks.
-/
namespace Bench.Acceptance

open Lean (Json)

/-- Keep the slowest and shortest observations from #1240 together. New plugins
automatically participate on the other runner. Neither name is an inventory. -/
def onLeft (name : String) : Bool := name == "GhaUses" || name == "ToyRequire"

def left (xs : List String) := xs.filter onLeft
def right (xs : List String) := xs.filter fun name => !onLeft name

def valid (xs : List String) : Bool :=
  decide (xs.Nodup ∧ (∀ x ∈ xs, MitosGate.AcceptAll.isIdent x = true) ∧
    left xs ≠ [] ∧ right xs ≠ [])

/-- Both workers have work. Together they judge each input once, including names
that were unknown when the experiment was designed. -/
theorem coverage {xs : List String} (h : valid xs) :
    left xs ≠ [] ∧ right xs ≠ [] ∧
    (left xs ++ right xs).Perm xs ∧ (left xs ++ right xs).Nodup ∧
    ∀ x ∈ xs, MitosGate.AcceptAll.isIdent x = true := by
  unfold valid at h
  obtain ⟨unique, names, l, r⟩ := of_decide_eq_true h
  have perm := List.filter_append_perm onLeft xs
  exact ⟨l, r, perm, perm.symm.nodup unique, names⟩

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
def checked (cmd : String) (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd, args }
  if result.exitCode != 0 then
    IO.eprintln result.stdout
    IO.eprintln result.stderr
    throw <| IO.userError s!"{cmd} exited {result.exitCode}"
  return result.stdout.trimAscii.toString

inductive Check where
  | lint (count : Nat)
  | record (plugin : String)

/-- A successful command must also have emitted the expected receipts. These
diagnostics protect timing samples only. The gate checks the actual records. -/
def markers (log : String) : List String :=
  (log.splitOn "\n").filter fun s => s.startsWith "VERDICT:" || s.startsWith "recorded "

def receipts (check : Check) (log : String) : Bool :=
  markers log == match check with
  | .lint count => List.replicate count "VERDICT: ACCEPTED"
  | .record p => ["recorded " ++ MitosGate.AcceptAll.recordPath p, "VERDICT: ACCEPTED"]

theorem receipts_record_iff (p log : String) :
    receipts (.record p) log = true ↔
    markers log = ["recorded examples/acme/accepted/" ++ p ++ ".json", "VERDICT: ACCEPTED"] := by
  simp [receipts, MitosGate.AcceptAll.recordPath, ← String.append_assoc]

#guard receipts (.lint 2) "VERDICT: ACCEPTED\nVERDICT: ACCEPTED"
#guard !receipts (.lint 2) "VERDICT: ACCEPTED"
#guard !receipts (.lint 1) "VERDICT: REJECTED"
#guard receipts (.record "A") "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED"
#guard !receipts (.record "B") "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED"
#guard !receipts (.record "A") "VERDICT: ACCEPTED"
#guard !receipts (.record "A")
  "recorded examples/acme/accepted/A.json\nVERDICT: ACCEPTED\nVERDICT: ACCEPTED"

def measure (check : Check) : IO Unit := do
  let (label, args) := match check with
    | .lint _ => ("lint", #["--lint-only"])
    | .record p => (p, #["--record", p])
  let start ← IO.monoMsNow
  let log ← checked "lake" (#["exe", "mitos-gate", "accept", "--all"] ++ args)
  let elapsed := (← IO.monoMsNow) - start
  IO.println log
  unless receipts check log do throw <| IO.userError "unexpected acceptance output"
  IO.println s!"accept-trial {label} {elapsed} ms"

def inventory : IO (List String) := do
  let text ← checked ".lake/build/bin/mitos-gate" #["accept", "--all", "--list"]
  let .ok names := (Json.parse text >>= Lean.fromJson? (α := List String))
    | throw <| IO.userError "invalid plugin list"
  unless valid names do throw <| IO.userError "unsafe inventory or empty partition"
  return names

def clean : IO Unit := do
  let status ← checked "git" #["status", "--porcelain", "--untracked-files=all"]
  unless status.isEmpty do throw <| IO.userError "checkout changed"

end Bench.Acceptance

open Bench.Acceptance

def main (args : List String) : IO Unit := do
  let start ← IO.monoMsNow
  clean
  let names ← inventory
  let selected ← match args with
    | ["serial"] => pure names
    | ["left"] => pure (left names)
    | ["right"] => pure (right names)
    | _ => throw <| IO.userError "expected serial, left or right"
  let head ← checked "git" #["rev-parse", "HEAD", "HEAD^{tree}"]
  IO.println head
  IO.println s!"inventory {names}, selected {selected}"
  IO.println (← checked "sha256sum" #["examples/acme/models.lock"])
  measure (.lint names.length)
  for plugin in selected do
    measure (.record plugin)
    IO.println (← checked "sha256sum" #[MitosGate.AcceptAll.recordPath plugin])
  clean
  unless (← inventory) == names && (← checked "git" #["rev-parse", "HEAD", "HEAD^{tree}"]) == head do
    throw <| IO.userError "inventory or revision changed"
  IO.println s!"accept-trial total {(← IO.monoMsNow) - start} ms"
