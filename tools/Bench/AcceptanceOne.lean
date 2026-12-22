import MitosGate.AcceptanceCi
import Lean.Util.Profile

/-!
Local timing experiment only. A single process checks the whole inventory and
writes one serial-format trial slot. This is never an input to PR admission.
Run from the repository root after building the native gate.
-/
namespace Bench.AcceptanceOne

open MitosGate AcceptanceEvidence AcceptanceRun

def timed {α : Type} (label : String) (action : IO α) : IO α := do
  let start ← IO.monoMsNow
  let result ← Lean.profileitIO label (Lean.profiler.set {} true) action
  IO.println s!"{label} {(← IO.monoMsNow) - start} ms"
  return result

def inputs : IO Context := do
  let status ← checked "git" #["status", "--porcelain", "--untracked-files=all", "--", AcceptAll.workspace]
  unless status.isEmpty do throw <| IO.userError "acceptance workspace changed"
  unless (← AcceptAll.recordsCommitted) == 0 do throw <| IO.userError "dirty records"
  checkout gate true ""

/-- Use the same per-plugin, corpus, model lock and coverage checks as PR CI.
The trial still uses its own manifest identity. -/
def verifiedSlot (c : Context) (dir : System.FilePath) : IO Slot := do
  let s ← loadSlot dir c 1 .serial
  AcceptanceCi.verifySlot c s
  IO.println s!"Verified {c.names.length} plugins."
  return s

def trial (n : Nat) (dir : System.FilePath) (native : Bool) : IO Unit := do
  let c ← inputs
  let log ← timed "lint" (if native then nativeLint c.names else Prod.fst <$> measure (.lint c.names.length))
  let results ← Parallel.runJobs n c.names fun p => do
    let body ← timed p (if native then nativeRecord p else Prod.fst <$> measure (.record p) true)
    return (p, body)
  let rows ← results.toList.mapM IO.ofExcept
  unless (← inputs) == c do throw <| IO.userError "inputs changed"
  save dir c 1 .serial ⟨log, rows⟩
  discard <| verifiedSlot c dir

end Bench.AcceptanceOne

open Bench.AcceptanceOne MitosGate

def main (args : List String) : IO Unit := do
  match args with
  | ["lint"] => discard <| timed "lint" (AcceptanceRun.nativeLint (← inputs).names)
  | ["compare", a, b] =>
    let c ← inputs
    let x ← verifiedSlot c a
    let y ← verifiedSlot c b
    unless AcceptanceEvidence.agrees x y .serial do throw <| IO.userError "transcripts differ"
    IO.println "All gate and corpus results agree."
  | ["verify", dir] => discard <| verifiedSlot (← inputs) dir
  | [mode, jobs, dir] =>
    let some n := jobs.toNat? | throw <| IO.userError "expected job count"
    unless n > 0 && n ≤ 5 && (mode == "native" || mode == "lake") do
      throw <| IO.userError "expected native or lake and 1 to 5 jobs"
    timed "total" (trial n dir (mode == "native"))
  | _ => throw <| IO.userError "expected lint, verify DIR, compare A B, or (native|lake) JOBS DIR"
