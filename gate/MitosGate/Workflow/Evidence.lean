module

public import Lean.Data.Json
public import MitosGate.Workflow.CiSelect
import all MitosGate.Workflow.CiSelect

@[expose] public section

/-!
After build, prove must check the exact matrix output it received. Do not run the
selector again or guess the intended lanes from the artifacts that arrived.
The shell checks job failures independently before unpacking the gate. Once unpacked,
the gate supplies a closed verification plan, then checks the successful calls against it.
-/
namespace MitosGate.Workflow.Evidence

open CiSelect

structure Jobs where
  rules : String
  build : String
  matrix : String

/-- The two inventories are verified separately but selected together. -/
def group (f : String) : String := if f == "run-tests" then "lean-tests" else f

/-- A plan can use either layout, never a mix. The lane dispatcher checks the
event-specific inventory before any job runs. -/
def inventory (xs : List String) : List String :=
  if xs.contains "accept" then ciLanes else prLanes

/-- Each selected name must exist and bring every member of its group with it. -/
def valid (xs : List String) : Bool :=
  decide xs.Nodup && xs.all fun x =>
    (inventory xs).contains x && (inventory xs).all fun y =>
      group (family x) != group (family y) || xs.contains y

theorem valid_iff (xs : List String) :
    valid xs = true ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∈ inventory xs ∧
      ∀ y ∈ inventory xs, group (family x) = group (family y) → y ∈ xs := by
  simp [valid, List.all_eq_true, Classical.or_iff_not_imp_left]

/-- An empty selection is explicit. A missing or invalid JSON value never becomes []. -/
def decode (text : String) : Except String (List String) :=
  Lean.Json.parse text >>= Lean.fromJson?

def families : List String := ["gate-tests", "lean-tests", "run-tests", "cheat-shard", "accept"]

/-- Serial acceptance (push and manual dispatch) still checks records directly.
Only partitioned acceptance has an additional receipt. -/
def receiptFamily (x : String) := if x == "accept" then "serial" else family x

/-- Keep suite verification before the cheat aggregate. The other lanes have only
the matrix result to check. -/
def required (xs : List String) : List String :=
  families.filter fun f => (xs.map receiptFamily).contains f

def plan (jobs : Jobs) (xs : List String) : Option (List String) :=
  if jobs.rules = "success" ∧ jobs.build = "success" ∧
      jobs.matrix = (if xs = [] then "skipped" else "success") ∧ valid xs then
    some (required xs)
  else none

/-- A receipt is a family name appended only after that verifier exits successfully.
These are local outcomes, never input read out of the uploaded artifacts. -/
def confirm (jobs : Jobs) (xs done : List String) : Bool :=
  plan jobs xs == some done

theorem confirm_iff (jobs : Jobs) (xs done : List String) :
    confirm jobs xs done = true ↔
      jobs.rules = "success" ∧ jobs.build = "success" ∧
      jobs.matrix = (if xs = [] then "skipped" else "success") ∧
      xs.Nodup ∧ (∀ x ∈ xs, x ∈ inventory xs ∧
        ∀ y ∈ inventory xs, group (family x) = group (family y) → y ∈ xs) ∧
      required xs = done := by
  simp only [confirm, beq_iff_eq, plan]
  split <;> simp_all [valid_iff, and_assoc]

theorem confirmed_families {jobs : Jobs} {xs done : List String}
    (h : confirm jobs xs done) :
    done.Nodup ∧ ∀ f, f ∈ done ↔ f ∈ families ∧ ∃ x ∈ xs, receiptFamily x = f := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (confirm_iff ..).mp h
  exact ⟨List.Pairwise.filter _ (show families.Nodup by decide), by simp [required]⟩

/-- The native receipt is required exactly when its sole lane was selected.
Both the push and pull request inventories exclude retired residues. -/
theorem confirmed_native {jobs : Jobs} {xs done : List String}
    (h : confirm jobs xs done) : "gate-tests" ∈ done ↔ "gate-tests-0" ∈ xs := by
  rw [(confirmed_families h).2]
  constructor
  · rintro ⟨_, x, hx, hf⟩
    have one : ∀ lane ∈ ciLanes ++ prLanes, receiptFamily lane = "gate-tests" →
        lane = "gate-tests-0" := by decide
    have mem := (((confirm_iff ..).mp h).2.2.2.2.1 x hx).1
    have both : x ∈ ciLanes ++ prLanes := by
      unfold inventory at mem
      split at mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ mem
    rwa [← one x both hf]
  · exact fun hx => ⟨by decide, "gate-tests-0", hx, by decide⟩

theorem confirmed_accept {jobs : Jobs} {xs done : List String}
    (h : confirm jobs xs done) (x : String) (hx : x ∈ xs) (hw : x ∈ ["accept-0", "accept-1"]) :
    "accept-0" ∈ xs ∧ "accept-1" ∈ xs ∧ "accept" ∈ done ∧ "accept" ∉ xs := by
  have accepted := ((confirm_iff ..).mp h).2.2.2.2.1 x hx
  obtain ⟨_, apart, hf, ne⟩ := acceptWorker x hw
  have old : "accept" ∉ xs := by
    intro hs
    exact apart (by simpa [inventory, hs] using accepted.1)
  have mode : inventory xs = prLanes := by simp [inventory, old]
  rw [mode] at accepted
  have included : ∀ j ∈ ["accept-0", "accept-1"], j ∈ xs := by
    intro j hj
    obtain ⟨mem, _, groupName, _⟩ := acceptWorker j hj
    exact accepted.2 j mem (by rw [hf, groupName])
  exact ⟨included _ (by decide), included _ (by decide),
    ((confirmed_families h).2 _).mpr ⟨by decide, x, hx, by simp [receiptFamily, ne, hf]⟩, old⟩

def cli (args : List String) (usage : String) : IO UInt32 := do
  let mode :: rules :: build :: matrix :: text :: done := args
    | IO.eprintln usage; return 2
  let jobs : Jobs := ⟨rules, build, matrix⟩
  let .ok xs := decode text
    | IO.eprintln "prove: expected one JSON array of lane names"; return 1
  match mode, done with
  | "plan", [] =>
    let some fs := plan jobs xs
      | IO.eprintln "prove: invalid jobs, unknown lane, duplicate or incomplete group"; return 1
    for f in fs do IO.println f
    return 0
  | "confirm", _ =>
    unless confirm jobs xs done do
      IO.eprintln "prove: successful verifications do not match the selected lanes"
      return 1
    return 0
  | _, _ => IO.eprintln usage; return 2

end MitosGate.Workflow.Evidence
