module

import MitosGate.Worker
meta import MitosGate.Worker

/-! Run with `lake env lean --run eval/score/GoImportProfile.lean CACHE FILE...`.
The root package supplies the gate. The optional probe is a separate native
executable, never a worker cache entry. See GoImportProfile.md. -/

open MitosGate Worker
open System (FilePath)

private def phases (start stop : Nat) (times : List Nat) : Option (List Nat) :=
  match times with
  | [a, b, c, d, e, f] =>
    if start ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ f ∧ f ≤ stop then
      some [a - start, b - a, c - b, d - c, e - d, f - e, stop - f]
    else none
  | _ => none

private theorem phases_accounted {start stop : Nat} {times ns : List Nat}
    (h : phases start stop times = some ns) :
    ns.length = 7 ∧ ns.sum = stop - start := by
  unfold phases at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp
  omega

#guard phases 1 10 [1, 3, 4, 4, 5, 8] == some [0, 2, 1, 0, 1, 3, 2]
#guard phases 1 10 [1, 3, 4, 2, 5, 8] == none
#guard phases 1 10 [1, 3, 4, 5, 8] == none
#guard phases 1 10 [1, 3, 4, 5, 8, 11] == none

-- IO glue. All files go through the normal launching, output and span checks.
private def profile (normal : FilePath) (files : List String) : IO Unit := do
  let probe ← IO.FS.realPath "eval/score/.lake/build/bin/goimport-probe"
  let normalPolicy ← policyFor normal defaultSeconds
  let probePolicy ← policyFor probe defaultSeconds
  let selected ← IO.ofExcept (← runClassify normalPolicy normal.toString files.toArray)
  unless selected.all (·.isRead) do throw <| IO.userError "GoImport does not select every path"
  IO.println ("index\tbytes\tmarks\toutput_bytes\tworker_ns\tprobe_ns\tstartup_ns\tstdin_ns" ++
    "\tdecode_ns\ttokens_ns\textract_ns\tstdout_ns\texit_ns")
  for file in files, i in [:files.length] do
    let some bytes ← readInput file ({} : Caps).input
      | throw <| IO.userError s!"file {i}: input too large"
    let before ← IO.monoNanosNow
    let r ← launch normalPolicy normal.toString #["run"] bytes
    let after ← IO.monoNanosNow
    unless r.status == .ok do throw <| IO.userError s!"file {i}: worker {r.status.tag}"
    let marks ← IO.ofExcept (parseMarks r.out)
    discard <| IO.ofExcept (readObservations bytes marks.toList)
    let start ← IO.monoNanosNow
    let p ← launch probePolicy probe.toString #["run"] bytes
    let stop ← IO.monoNanosNow
    unless p.status == .ok do throw <| IO.userError s!"file {i}: probe {p.status.tag}"
    unless p.out == r.out do throw <| IO.userError s!"file {i}: mark output differs"
    let times ← IO.ofExcept (Lean.Json.parse p.err >>= Lean.fromJson?)
    let some ns := phases start stop times
      | throw <| IO.userError s!"file {i}: invalid clock readings"
    let row := [i, bytes.size, marks.size, r.out.size, after - before, stop - start] ++ ns
    IO.println (String.intercalate "\t" (row.map toString))

public def main (args : List String) : IO UInt32 := do
  let cache :: first :: more := args
    | IO.eprintln "usage: GoImportProfile.lean CACHE FILE..."
      return 2
  let c : Accept.Config := { workspace := "examples/acme", plugin := "GoImport", model := "" }
  let inputs ← IO.ofExcept (← checkInputs c)
  IO.ofExcept (← withWorker c inputs false (some cache) (profile · (first :: more)))
  return 0
