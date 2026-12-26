module

public import Lean.Data.Json
public import MitosGate.IndexMod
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
  acceptShards : Nat

/-- The two inventories are verified separately but selected together. -/
def group (f : String) : String := if f == "run-tests" then "lean-tests" else f

/-- A plan can use either layout, never a mix. The lane dispatcher checks the
event-specific inventory before any job runs. -/
def inventory (n : Nat) (xs : List String) : List String :=
  if xs.contains "accept" then ciLanes else prLanes n

/-- Each selected name must exist and bring every member of its group with it. -/
def valid (n : Nat) (xs : List String) : Bool :=
  decide xs.Nodup && xs.all fun x =>
    (inventory n xs).contains x && (inventory n xs).all fun y =>
      group (family x) != group (family y) || xs.contains y

theorem valid_iff (n : Nat) (xs : List String) :
    valid n xs = true ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∈ inventory n xs ∧
      ∀ y ∈ inventory n xs, group (family x) = group (family y) → y ∈ xs := by
  simp [valid, List.all_eq_true, Classical.or_iff_not_imp_left]

/-- An empty selection is explicit. A missing or invalid JSON value never becomes []. -/
def decode (text : String) : Except String (List String) :=
  Lean.Json.parse text >>= Lean.fromJson?

def families : List String := ["gate-tests", "lean-tests", "run-tests", "cheat-shard", "accept"]

/-- Serial acceptance (push and manual dispatch) still judges every plugin directly.
Only PR acceptance has an additional receipt. -/
def receiptFamily (x : String) := if x == "accept" then "serial" else family x

/-- Keep suite verification before the cheat aggregate. The other lanes have only
the matrix result to check. -/
def required (xs : List String) : List String :=
  families.filter fun f => (xs.map receiptFamily).contains f

def plan (jobs : Jobs) (xs : List String) : Option (List String) :=
  if jobs.rules = "success" ∧ jobs.build = "success" ∧
      jobs.matrix = (if xs = [] then "skipped" else "success") ∧ valid jobs.acceptShards xs then
    some (required xs)
  else none

/-- A receipt is a family name appended only after that verifier exits successfully, or, for `run-tests`,
when the run skipped that unit by the base commit's choice.
These are local outcomes, never input read out of the uploaded artifacts. -/
def confirm (jobs : Jobs) (xs done : List String) : Bool :=
  plan jobs xs == some done

theorem confirm_iff (jobs : Jobs) (xs done : List String) :
    confirm jobs xs done = true ↔
      jobs.rules = "success" ∧ jobs.build = "success" ∧
      jobs.matrix = (if xs = [] then "skipped" else "success") ∧
      xs.Nodup ∧ (∀ x ∈ xs, x ∈ inventory jobs.acceptShards xs ∧
        ∀ y ∈ inventory jobs.acceptShards xs, group (family x) = group (family y) → y ∈ xs) ∧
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
    have one : ∀ lane ∈ ciLanes, receiptFamily lane = "gate-tests" →
        lane = "gate-tests-0" := by decide
    have mem := (((confirm_iff ..).mp h).2.2.2.2.1 x hx).1
    suffices x ∈ ciLanes by rwa [← one x this hf]
    unfold inventory at mem
    split at mem
    · exact mem
    rcases List.mem_append.mp mem with base | worker
    · exact (show ∀ j ∈ ciLanes.dropLast, j ∈ ciLanes by decide) x base
    obtain ⟨fam, ne⟩ := workerFamily worker
    simp [receiptFamily, fam, ne] at hf
  · exact fun hx => ⟨by decide, "gate-tests-0", hx, by decide⟩

/-- Any selected acceptance worker requires all configured workers and the
single aggregate receipt. No serial lane or out-of-range residue can join it. -/
theorem confirmed_accept {jobs : Jobs} {xs done : List String} {x : String}
    (h : confirm jobs xs done) (hx : x ∈ xs) (hw : x ∈ acceptWorkers jobs.acceptShards) :
    "accept" ∈ done ∧ "accept" ∉ xs ∧
    ∀ y, y ∈ xs ∧ family y = "accept" ↔ y ∈ acceptWorkers jobs.acceptShards := by
  have members := ((confirm_iff ..).mp h).2.2.2.2.1
  obtain ⟨_, apart, hf, ne⟩ := acceptWorker hw
  have old : "accept" ∉ xs := by
    intro hs
    exact apart (by simpa [inventory, hs] using (members _ hx).1)
  have mode : inventory jobs.acceptShards xs = prLanes jobs.acceptShards := by simp [inventory, old]
  refine ⟨((confirmed_families h).2 _).mpr ⟨by decide, x, hx, by simp [receiptFamily, ne, hf]⟩, old, ?_⟩
  intro y
  constructor
  · rintro ⟨hy, fam⟩
    have m := (members _ hy).1
    rw [mode] at m
    rcases List.mem_append.mp m with base | w
    · exact absurd fam ((show ∀ j ∈ ciLanes.dropLast, family j ≠ "accept" by decide) y base)
    · exact w
  · intro w
    obtain ⟨m, _, fam, _⟩ := acceptWorker w
    exact ⟨(members _ hx).2 y (mode.symm ▸ m) (by rw [hf, fam]), fam⟩

def cli (args : List String) (usage : String) : IO UInt32 := do
  let mode :: rules :: build :: matrix :: text :: "--accept-shards" :: count :: done := args
    | IO.eprintln usage; return 2
  let some n := IndexMod.parseCanonNat count | IO.eprintln usage; return 2
  unless n > 0 && n ≤ 256 do IO.eprintln usage; return 2
  let jobs : Jobs := ⟨rules, build, matrix, n⟩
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
