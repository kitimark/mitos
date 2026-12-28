module

public import Mitos.Core.Query.Obligation

public section

/-! A response is never too deep to print and never repeats a name, so `Response.Fits` is a statement
about its numbers alone. -/

namespace Mitos.JsonText

/-- Every number in a value. -/
@[expose] def Value.numbers : Value → List Nat
  | .bool _ | .str _ => []
  | .num n => [n]
  | .arr xs => items xs
  | .obj ms => members ms
where
  items : List Value → List Nat
    | [] => []
    | x :: xs => x.numbers ++ items xs
  members : List (String × Value) → List Nat
    | [] => []
    | (_, x) :: ms => x.numbers ++ members ms

theorem Value.mem_numbers_items {n : Nat} : ∀ {xs : List Value},
    n ∈ Value.numbers.items xs ↔ ∃ x ∈ xs, n ∈ x.numbers
  | [] => by simp [Value.numbers.items]
  | x :: xs => by simp [Value.numbers.items, mem_numbers_items (xs := xs)]

theorem Value.mem_numbers_members {n : Nat} : ∀ {ms : List (String × Value)},
    n ∈ Value.numbers.members ms ↔ ∃ p ∈ ms, n ∈ p.2.numbers
  | [] => by simp [Value.numbers.members]
  | (_, x) :: ms => by simp [Value.numbers.members, mem_numbers_members (ms := ms)]

/-- In `d` levels the value fits every bound on its numbers that they meet. -/
def Within (d : Nat) (v : Value) : Prop := ∀ m, (∀ n ∈ v.numbers, n ≤ m) → FitsAt m d v

theorem Within.fitsAt {m d : Nat} {v : Value} (h : Within d v) (hm : ∀ n ∈ v.numbers, n ≤ m) :
    FitsAt m d v := h m hm

theorem Within.str {d s} : Within d (.str s) := fun _ _ => .str
theorem Within.bool {d b} : Within d (.bool b) := fun _ _ => .bool
theorem Within.num {d n} : Within d (.num n) := fun _ h => .num (h n (by simp [Value.numbers]))
theorem Within.arr {d xs} (h : ∀ x ∈ xs, Within d x) : Within (d + 1) (.arr xs) := fun m hm =>
  .arr fun x hx => h x hx m fun n hn => hm n (Value.mem_numbers_items.2 ⟨x, hx, hn⟩)
theorem Within.obj {d ms} (hn : (ms.map Prod.fst).Nodup) (h : ∀ p ∈ ms, Within d p.2) :
    Within (d + 1) (.obj ms) := fun m hm =>
  .obj hn fun p hp => h p hp m fun n hn => hm n (Value.mem_numbers_members.2 ⟨p, hp, hn⟩)

theorem FitsAt.numbers_le {m d : Nat} {v : Value} (h : FitsAt m d v) : ∀ n ∈ v.numbers, n ≤ m := by
  induction h with
  | bool | str => simp [Value.numbers]
  | num h => simpa [Value.numbers] using h
  | arr _ ih =>
    intro n hn
    obtain ⟨x, hx, hn⟩ := Value.mem_numbers_items.1 hn
    exact ih x hx n hn
  | obj _ _ ih =>
    intro n hn
    obtain ⟨p, hp, hn⟩ := Value.mem_numbers_members.1 hn
    exact ih p hp n hn

end Mitos.JsonText

namespace Mitos.Query

open JsonText (Within)
open Rules (Key)

theorem within_map {α : Type} {f : α → J} {d : Nat} (h : ∀ a, Within d (f a)) (xs : List α) :
    Within (d + 1) (.arr (xs.map f)) := .arr (by simpa using fun a _ => h a)

/-- An object whose names differ, with each of its values in one level less. -/
local macro "fields" "[" ts:term,* "]" : tactic => `(tactic|
  (refine .obj (by simp [opt]) ?_; simp [opt, Within.str, Within.num, Within.bool, $[$ts:term],*]))

theorem jStrs_within {d} (xs) : Within (d + 1) (jStrs xs) := within_map (fun _ => .str) xs
theorem jNums_within {d} (xs) : Within (d + 1) (jNums xs) := within_map (fun _ => .num) xs
theorem jSpan_within {d} (s) : Within (d + 1) (jSpan s) := by fields []
theorem jIdentity_within {d} (i) : Within (d + 1) (jIdentity i) := by fields []
theorem jScope_within {d} (s) : Within d (jScope s) := by cases s <;> exact .str
theorem jRole_within {d} (s) : Within d (jRole s) := by cases s <;> exact .str
theorem jStatus_within {d} (s) : Within d (jStatus s) := by cases s <;> exact .str
theorem jAssumption_within {d} (a) : Within (d + 1) (jAssumption a) := by cases a <;> fields []
theorem jFile_within {d} (f) : Within (d + 1) (jFile f) := by fields []
theorem jSubject_within {d} (x) : Within (d + 2) (jSubject x) := by cases x <;> fields [jFile_within]
theorem jQuery_within {d} : ∀ q, Within (d + 3) (jQuery q)
  | .trace _ _ _ none | .trace _ _ _ (some _) | .providers | .consumers none _
  | .consumers (some _) _ | .explain .. | .graph => by fields []
  | .impact _ none | .impact _ (some _) => by fields [jSubject_within]
  | .path _ _ none none | .path _ _ none (some _) | .path _ _ (some _) none
  | .path _ _ (some _) (some _) => by fields [jFile_within]
theorem jRequest_within {d} (r) : Within (d + 4) (jRequest r) := by
  fields [jQuery_within, within_map jScope_within]
theorem jKey_within {d} (k) : Within (d + 2) (jKey k) := by fields [jStrs_within, jNums_within]
theorem jValue_within {d} : ∀ v, Within (d + 1) (jValue v)
  | .registration _ none | .registration _ (some _) | .occurrence _ | .operation _ | .definition _
  | .destination .. | .source .. | .file .. => by fields []
theorem jWitness_within {d} (w) : Within (d + 3) (jWitness w) := by
  fields [jKey_within, within_map jAssumption_within, jStatus_within]
theorem jAnswer_within {d} (a) : Within (d + 5) (jAnswer a) := by
  fields [jValue_within, within_map jWitness_within]
theorem jEnvName_within {d} (e) : Within (d + 2) (jEnvName e) := by fields [jNums_within]
theorem jReason_within {d} (r) : Within (d + 4) (jReason r) := by
  cases r <;> fields [within_map jEnvName_within, jStrs_within, jNums_within]
theorem jFinding_within {d} : ∀ f, Within (d + 7) (jFinding f)
  | ⟨_, _, none, _, _, _, _⟩ | ⟨_, _, some _, _, _, _, _⟩ => by
    fields [within_map jAnswer_within, within_map jReason_within, jNums_within]
theorem jGap_within {d} : ∀ g, Within (d + 1) (jGap g)
  | .file _ _ none none _ | .file _ _ none (some _) _ | .file _ _ (some _) none _
  | .file _ _ (some _) (some _) _ | .form _ | .question _ none _
  | .question _ (some _) _ | .unnamed _ => by fields [jRole_within]
theorem jCoverage_within {d} (c) : Within (d + 3) (jCoverage c) := by
  fields [within_map jGap_within]
theorem jExclusion_within {d} (e) : Within d (jExclusion e) := by cases e <;> exact .str
theorem jExcluded_within {d} (x) : Within (d + 1) (jExcluded x) := by fields [jExclusion_within]
theorem jTrace_within {d} (t) : Within (d + 9) (jTrace t) := by
  cases t <;> fields [jNums_within, within_map jFinding_within, within_map jExcluded_within,
    within_map jNums_within]
theorem jEdge_within {d} (e) : Within (d + 3) (jEdge e) := by
  fields [jIdentity_within, jScope_within, jStrs_within, jKey_within]
theorem jStep_within {d} (s) : Within (d + 5) (jStep s) := by
  fields [jFile_within, within_map jWitness_within]
theorem jImportReason_within {d} (r) : Within (d + 2) (jImportReason r) := by
  cases r <;> fields [jFile_within]
theorem jImportGap_within {d} (g) : Within (d + 3) (jImportGap g) := by
  cases g <;> fields [jFile_within, jImportReason_within]
theorem jReached_within {d} : ∀ r, Within (d + 5) (jReached r)
  | .unknown _ => by fields [jStrs_within]
  | .files l => by
    have h : ∀ a, Within (d + 3) (jAffected "file" jFile a) := fun a => by
      fields [jFile_within, jNums_within, jStatus_within]
    fields [within_map h]
  | .repositories l => by
    have h : ∀ a, Within (d + 3) (jAffected "repo" .str a) := fun a => by
      fields [jNums_within, jStatus_within]
    fields [within_map h]
  | .routes _ none _ => by fields [jNums_within]
  | .routes _ (some l) _ => by
    have h : Within (d + 4) (jRouteList l) := by fields [within_map jNums_within]
    fields [h, jNums_within]
theorem jImportAnswer_within {d} (a) : Within (d + 7) (jImportAnswer a) := by
  fields [jReached_within, within_map jStep_within, within_map jImportGap_within, jNums_within]
theorem jBody_within {d} (b) : Within (d + 10) (jBody b) := by
  cases b <;> simp only [jBody, dependencyFields] <;>
    fields [jTrace_within, jNums_within, within_map jFinding_within, within_map jEdge_within, jStrs_within,
      within_map jImportAnswer_within]
theorem jField_within {d} (f) : Within (d + 1) (jField f) := by fields []
theorem jPlaced_within {d} : ∀ p, Within (d + 3) (jPlaced p)
  | ⟨_, _, _, _, _, _, _, _, none, _, _⟩ | ⟨_, _, _, _, _, _, _, _, some _, _, _⟩ => by
    fields [jRole_within, jScope_within, jAssumption_within, jIdentity_within, jSpan_within,
      within_map jField_within]
theorem jNote_within {d} (n) : Within (d + 2) (jNote n) := by fields [jStrs_within]
theorem jPlace_within {d} : ∀ p, Within (d + 2) (jPlace p)
  | ⟨_, none, none, none⟩ | ⟨_, none, none, some _⟩ | ⟨_, none, some _, none⟩
  | ⟨_, none, some _, some _⟩ | ⟨_, some _, none, none⟩ | ⟨_, some _, none, some _⟩
  | ⟨_, some _, some _, none⟩ | ⟨_, some _, some _, some _⟩ => by fields [jSpan_within]
theorem jDiagnosticSupport_within {d} (s) : Within (d + 4) (jDiagnosticSupport s) := by
  fields [jNums_within, within_map jNote_within]
theorem jDiagnosticAnswer_within {d} : ∀ a, Within (d + 6) (jDiagnosticAnswer a)
  | ⟨_, none, none, _, _⟩ | ⟨_, none, some _, _, _⟩ | ⟨_, some _, none, _, _⟩
  | ⟨_, some _, some _, _, _⟩ => by fields [within_map jDiagnosticSupport_within]
theorem origin_within {d} (a b c : String) :
    Within (d + 1) (.obj [("tool", .str a), ("toolchain", .str b), ("inputs", .str c)]) := by
  fields []
theorem bound_within {d} (n b) :
    Within (d + 1) (.obj [("steps", .num n), ("more", .bool b)]) := by fields []
theorem jDiagnostic_within {d} : ∀ x, Within (d + 8) (jDiagnostic x)
  | ⟨_, _, _, _, none, _, none, _, _, _, _⟩ | ⟨_, _, _, _, none, _, some _, _, _, _, _⟩
  | ⟨_, _, _, _, some _, _, none, _, _, _, _⟩ | ⟨_, _, _, _, some _, _, some _, _, _, _, _⟩ => by
    fields [origin_within, bound_within, within_map jDiagnosticAnswer_within,
      within_map jNote_within, within_map jPlace_within]
theorem jResult_within {d} (r) : Within (d + 11) (jResult r) := by
  fields [jRequest_within, jBody_within, jCoverage_within, within_map jPlaced_within,
    within_map jDiagnostic_within]

theorem failure_within {d} (a b : String) :
    Within (d + 1) (.obj [("code", .str a), ("message", .str b)]) := by fields []

/-- Twelve levels hold every response, and its names differ. -/
theorem encode_within (r : Response) : Within 12 (encode r) := by
  cases r <;> fields [jResult_within, failure_within]

/-- Only a number can be too large to print. -/
theorem Response.fits_iff (r : Response) : r.Fits ↔ ∀ n ∈ (encode r).numbers, n ≤ maxNumber :=
  ⟨JsonText.FitsAt.numbers_le, encode_within r maxNumber⟩

/-- Every error can be printed. -/
theorem Response.error_fits (e : Failure) : (Response.error e).Fits := by
  simp [Response.fits_iff, encode, JsonText.Value.numbers, JsonText.Value.numbers.members, version,
    maxNumber]

end Mitos.Query
