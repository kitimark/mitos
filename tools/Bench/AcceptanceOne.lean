import MitosGate.AcceptanceCi
import Lean.Util.Profile

/-!
Local timing experiment only. A single process checks the whole inventory and
writes one serial-format trial slot. This is never an input to PR admission.
Run from the repository root after building the native gate.
-/
namespace Bench.AcceptanceOne

open MitosGate AcceptanceEvidence AcceptanceRun

def gate := ".lake/build/bin/mitos-gate"

def timed {α : Type} (label : String) (action : IO α) : IO α := do
  let start ← IO.monoMsNow
  let result ← Lean.profileitIO label (Lean.profiler.set {} true) action
  IO.println s!"{label} {(← IO.monoMsNow) - start} ms"
  return result

/-- Process glue. The native inventory reader checks every record and its
model name. Use the same paranoid child arguments with the prebuilt binary. -/
def direct (mode : AcceptAll.Mode) (p : String) : Array String :=
  #[gate] ++ ((AcceptAll.childArgs mode p (AcceptAll.modelOf p)).drop 2).toArray

#guard direct .record "P" == #[gate, "accept", "--workspace", "examples/acme",
  "--plugin", "P", "--model", "Models.P.model", "--paranoid", "--record"]

#guard direct .lintOnly "P" == #[gate, "accept", "--workspace", "examples/acme",
  "--plugin", "P", "--model", "Models.P.model", "--paranoid", "--lint-only"]

def lint (names : List String) : IO String := do
  let parts ← names.mapM fun p => checked "env" (#["LC_ALL=C"] ++ direct .lintOnly p) true
  let log := String.join parts
  unless log == lintLog names.length do throw <| IO.userError "unexpected lint transcript"
  return log

/-- Like AcceptanceRun.isolatedRecord, but invoke the built binary directly.
Compare the entire private tree before discarding it. Check the source tree
against Git before and after the batch. -/
def record (p : String) : IO String :=
  IO.FS.withTempDir fun tmp => do
    let src := (← IO.FS.realPath (AcceptAll.workspace ++ "/accepted")).toString
    let dst := ((← IO.FS.realPath tmp) / "accepted").toString
    discard <| checked "cp" #["-R", "--", src, dst]
    let log ← checked "bwrap" (#["--die-with-parent", "--dev-bind", "/", "/", "--bind", dst, src,
      "--setenv", "LC_ALL", "C", "--"] ++ direct .record p) true
    discard <| checked "diff" #["-qr", "--no-dereference", "--", src, dst]
    unless receipts (.record p) log do throw <| IO.userError s!"invalid receipt for {p}"
    return log

def inputs : IO Context := do
  let status ← checked "git" #["status", "--porcelain", "--untracked-files=all", "--", AcceptAll.workspace]
  unless status.isEmpty do throw <| IO.userError "acceptance workspace changed"
  unless (← AcceptAll.recordsCommitted) == 0 do throw <| IO.userError "dirty records"
  checkout gate true ""

/-- Use the same per-plugin, corpus, model lock and coverage checks as PR CI.
The two projections share the actual lint pass. Only one log is stored. -/
def verifiedSlot (c : Context) (dir : System.FilePath) : IO Slot := do
  let s ← loadSlot dir c 1 .serial
  let data := (← Accept.modelFiles AcceptAll.workspace).toList
  let hashes ← sha256Many (data.map Prod.snd)
  let lock ← IO.FS.readFile "examples/acme/models.lock"
  unless (Accept.lockCheck lock ((data.map Prod.fst).zip hashes)).isEmpty do
    throw <| IO.userError "models.lock does not match the checkout"
  let view := fun (arm : Arm) => { s with records := arm.select s.records Prod.fst }
  unless AcceptanceCi.verified c.names data (view .left) (view .right) do
    throw <| IO.userError "incomplete or invalid transcripts"
  IO.println s!"Verified {c.names.length} plugins."
  return s

def trial (n : Nat) (dir : System.FilePath) (native : Bool) : IO Unit := do
  let c ← inputs
  let log ← timed "lint" (if native then lint c.names else Prod.fst <$> measure (.lint c.names.length))
  let results ← Parallel.runJobs n c.names fun p => do
    let body ← timed p (if native then record p else Prod.fst <$> measure (.record p) true)
    return (p, body)
  let rows ← results.toList.mapM IO.ofExcept
  unless (← inputs) == c do throw <| IO.userError "inputs changed"
  save dir c 1 .serial ⟨log, rows⟩
  discard <| verifiedSlot c dir

end Bench.AcceptanceOne

open Bench.AcceptanceOne MitosGate

def main (args : List String) : IO Unit := do
  match args with
  | ["lint"] => discard <| timed "lint" (lint (← inputs).names)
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
