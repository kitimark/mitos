module

public import Mitos.Core.Query.Check
public import Mitos.Core.Query.Bound
public import Mitos.Core.Snapshot.Bound

@[expose] public section

/-! Every number of a result is small when its ids, positions and counts are. -/

namespace Mitos.Proofs.Respond

open Mitos.Query
open Run (Placed)

/-- Every number of the value can be printed. -/
def Small (v : J) : Prop := ∀ n ∈ v.numbers, n ≤ maxNumber

theorem small_str (x : String) : Small (.str x) := by simp [Small, JsonText.Value.numbers]
theorem small_bool (b : Bool) : Small (.bool b) := by simp [Small, JsonText.Value.numbers]
theorem small_num {n : Nat} : Small (.num n) ↔ n ≤ maxNumber := by
  simp [Small, JsonText.Value.numbers]
theorem small_arr {xs : List J} : Small (.arr xs) ↔ ∀ x ∈ xs, Small x := by
  simp only [Small, JsonText.Value.numbers, JsonText.Value.mem_numbers_items]
  exact ⟨fun h x hx n hn => h n ⟨x, hx, hn⟩, fun h n ⟨x, hx, hn⟩ => h x hx n hn⟩
theorem small_obj {ms : List (String × J)} : Small (.obj ms) ↔ ∀ p ∈ ms, Small p.2 := by
  simp only [Small, JsonText.Value.numbers, JsonText.Value.mem_numbers_members]
  exact ⟨fun h x hx n hn => h n ⟨x, hx, hn⟩, fun h n ⟨x, hx, hn⟩ => h x hx n hn⟩

/-- Every id of the list can be printed. -/
def Low (is : List Nat) : Prop := ∀ i ∈ is, i ≤ maxNumber

theorem small_map {α : Type} {f : α → J} {xs : List α} (h : ∀ x ∈ xs, Small (f x)) :
    Small (.arr (xs.map f)) := small_arr.2 (by simpa using h)
theorem small_nums {is : List Nat} (h : Low is) : Small (jNums is) :=
  small_map fun i hi => small_num.2 (h i hi)
theorem small_strs (xs : List String) : Small (jStrs xs) := small_map fun _ _ => small_str _

/-- An object is small when its fields are. -/
local macro "fields" "[" ts:term,* "]" : tactic => `(tactic|
  (refine small_obj.2 ?_; simp [opt, small_str, small_bool, small_num, small_strs, $[$ts:term],*]))

theorem small_scope (x) : Small (jScope x) := by cases x <;> exact small_str _
theorem small_role (x) : Small (jRole x) := by cases x <;> exact small_str _
theorem small_status (x) : Small (jStatus x) := by cases x <;> exact small_str _
theorem small_exclusion (x) : Small (jExclusion x) := by cases x <;> exact small_str _
theorem small_assumption (x) : Small (jAssumption x) := by cases x <;> fields []
theorem small_identity (x) : Small (jIdentity x) := by fields []

theorem small_file (f) : Small (jFile f) := by fields []

theorem small_request {r : Request} (h : r.Ok) : Small (jRequest r) := by
  have hq : Small (jQuery r.query) := by
    obtain ⟨-, -, -, h⟩ := h
    cases hq : r.query with
    | trace a b n e => rw [hq] at h; cases e <;> fields [h.2.2.1]
    | consumers k _ => cases k <;> fields []
    | impact x c =>
      have hx : Small (jSubject x) := by cases x <;> fields [small_file]
      cases c <;> fields [hx]
    | path a b n c =>
      rw [hq] at h
      have hn := h.2.2.1
      cases c <;> cases n <;> fields [small_file, hn]
    | _ => fields []
  fields [hq, small_map fun _ _ => small_scope _]

theorem small_key {k : Rules.Key} (h : Low k.support) : Small (jKey k) := by
  fields [small_nums h]

theorem small_value {x : Rules.Value} (h : Low x.refs) : Small (jValue x) := by
  cases x with
  | occurrence i => fields [h i List.mem_cons_self]
  | registration i p => cases p <;> fields [h i List.mem_cons_self]
  | _ => fields []

theorem small_known {ks : List EnvName} (h : Low (ks.flatMap (·.support))) :
    Small (.arr (ks.map jEnvName)) := small_map fun k hk => by
  have := small_nums fun i hi => h i (List.mem_flatMap.2 ⟨k, hk, hi⟩)
  fields [this]

theorem small_reason {r : Reason} (h : Low r.refs) : Small (jReason r) := by
  cases r with
  | noEnvironment ks | unknownEnvironment ks => fields [small_known h]
  | stopped _ _ is _ | unlinked is _ =>
    have : Small (jNums is) := small_nums h
    fields [this]
  | _ => fields []

theorem small_finding {f : Finding} (h : Low f.refs) (hg : Low f.gaps) : Small (jFinding f) := by
  simp only [Low, Finding.refs, List.mem_cons, List.mem_append, List.mem_flatMap] at h
  have ha : Small (.arr (f.answers.map jAnswer)) := small_map fun a ha => by
    have h1 : Small (jValue a.value) := small_value fun i hi =>
      h i (.inl (.inr ⟨a, ha, .inl hi⟩))
    have h2 : Small (.arr (a.witnesses.map jWitness)) := small_map fun w hw => by
      have h1 : Small (jKey w.key) := small_key fun i hi =>
        h i (.inl (.inr ⟨a, ha, .inr ⟨w, hw, hi⟩⟩))
      fields [h1, small_map fun _ _ => small_assumption _, small_status]
    fields [h1, h2]
  have hr : Small (.arr (f.reasons.map jReason)) := small_map fun r hr =>
    small_reason fun i hi => h i (.inr ⟨r, hr, hi⟩)
  have hs := h _ (.inl (.inl rfl))
  have hg := small_nums hg
  cases he : f.env <;> (rw [jFinding, he]; fields [ha, hr, hs, hg])

theorem small_gap {g : Gap} (h : Low g.refs) (hu : ∀ n, g = .unnamed n → n ≤ maxNumber) :
    Small (jGap g) := by
  cases g with
  | file r p e o w => cases e <;> cases o <;> fields [small_role]
  | form i => fields [h i List.mem_cons_self]
  | question t e w => cases e <;> fields []
  | unnamed n => fields [hu n rfl]

theorem small_excluded (x) : Small (jExcluded x) := by fields [small_exclusion]

/-- The positions of gaps that a body holds. The lists of an answer about imports are its own. -/
def positions : Body → List Nat
  | .trace (.noFile gs _) | .trace (.noSite gs _ _) => gs
  | .trace (.choose _) => []
  | .trace (.site _ fs) => fs.flatMap (·.gaps)
  | .dependencies d | .graph d _ => d.findings.flatMap (·.gaps)
  | .imports _ => []

def unlisted : Body → Nat
  | .trace _ | .imports _ => 0
  | .dependencies d | .graph d _ => d.unlisted

theorem small_findings {fs : List Finding} (h : Low (fs.flatMap Finding.refs))
    (hg : Low (fs.flatMap (·.gaps))) : Small (.arr (fs.map jFinding)) :=
  small_map fun f hf => small_finding (fun i hi => h i (List.mem_flatMap.2 ⟨f, hf, hi⟩))
    fun i hi => hg i (List.mem_flatMap.2 ⟨f, hf, hi⟩)

/-- `respond` gives no answer about imports, and `MitosRun.Answer` prints one only when it fits. -/
theorem small_body {b : Body} (hi : ∀ x, b ≠ .imports x) (h : Low b.refs) (hg : Low (positions b))
    (hu : unlisted b ≤ maxNumber) : Small (jBody b) := by
  have deps {d : Dependencies} (h : Low d.refs) (hg : Low (d.findings.flatMap (·.gaps))) :
      Small (jNums d.providers) ∧ Small (.arr (d.findings.map jFinding)) :=
    ⟨small_nums fun i hi => h i (List.mem_append_left _ hi),
      small_findings (fun i hi => h i (List.mem_append_right _ hi)) hg⟩
  cases b with
  | trace t =>
    have : Small (jTrace t) := by
      cases t with
      | noFile gs xs =>
        have h1 : Small (jNums gs) := small_nums hg
        have h2 : Small (.arr (xs.map jExcluded)) := small_map fun _ _ => small_excluded _
        fields [h1, h2]
      | noSite gs xs cs =>
        have h1 : Small (jNums gs) := small_nums hg
        have h2 : Small (.arr (xs.map jExcluded)) := small_map fun _ _ => small_excluded _
        have h3 : Small (.arr (cs.map jNums)) := small_map fun c hc =>
          small_nums fun i hi => h i (List.mem_flatten.2 ⟨c, hc, hi⟩)
        fields [h1, h2, h3]
      | choose is =>
        have h1 : Small (jNums is) := small_nums h
        fields [h1]
      | site i fs =>
        have h1 : i ≤ maxNumber := h i List.mem_cons_self
        have h2 := small_findings (fun i hi => h i (List.mem_cons_of_mem _ hi)) hg
        fields [h1, h2]
    fields [this]
  | dependencies d =>
    obtain ⟨h1, h2⟩ := deps h hg
    have hu : d.unlisted ≤ maxNumber := hu
    simp only [jBody, dependencyFields]
    fields [h1, h2, hu]
  | graph d es =>
    obtain ⟨h1, h2⟩ := deps (fun i hi => h i (List.mem_append_left _ hi)) hg
    have hu : d.unlisted ≤ maxNumber := hu
    have h3 : Small (.arr (es.map jEdge)) := small_map fun e he => by
      have := small_key (k := e.key) fun i hi =>
        h i (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hi⟩))
      fields [this, small_identity, small_scope]
    simp only [jBody, dependencyFields]
    fields [h1, h2, h3, hu]
  | imports x => exact (hi x rfl).elim

theorem small_placed {p : Placed} (h : p.id ≤ maxNumber) (hs : p.site ∈ p.obs.fields.map (·.span))
    (hf : ∀ f ∈ p.obs.fields, f.span.start ≤ maxNumber ∧ f.span.len ≤ maxNumber) :
    Small (jPlaced p) := by
  have h1 : Small (jSpan p.site) := by
    obtain ⟨f, hm, he⟩ := List.mem_map.1 hs
    rw [← he]
    have := hf f hm
    fields [this.1, this.2]
  have h2 : Small (.arr (p.obs.fields.map jField)) := small_map fun f hm => by
    have := hf f hm
    fields [this.1, this.2]
  cases hi : p.ident <;>
    (rw [jPlaced, hi]; fields [h, h1, h2, small_role, small_scope, small_assumption, small_identity])

end Mitos.Proofs.Respond
