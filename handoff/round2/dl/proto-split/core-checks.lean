module

import all Cli.Facts
import all Cli.Show
import all Cli.Reply
import all Cli.Plan
import all Cli.Strict

/-!
# Prototype: a check that the change can affect is run, or one that covers it is

From a link of the code to the list that `mitos run` runs, for the real `reply` and `Reply.plan`.
-/

namespace Cli
open Mitos Std

theorem mem_nearest {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {s : State} :
    s ∈ a.nearest.map (·.1) ↔ s ∈ a.states := by
  simp only [Answer.nearest, Answer.states, List.mem_map, List.mem_mergeSort]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, h⟩ => ⟨x, hx, by rw [← h, ← e]⟩, fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩⟩

/-- **No check is lost between the answer and the reply.** -/
theorem reply_needs {f : Facts} {passed : List String} {u : Uses} {r : Reply} {W : World} {c : String}
    (h : reply f passed u = some r) (hc : r.complete = true) (ha : Accounted f.ledger checksQuery.rels W)
    (hr : Reach checksQuery W (f.changed.map (⟨"changed", ·⟩)) ⟨"check", c⟩) : ∃ n ∈ r.needs, n.run = c := by
  simp only [reply, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, -, h⟩ := h
  cases h
  have : (⟨"check", c⟩ : State) ∈ a.states := Classical.byContradiction fun h =>
    a.not_reached hc (ha.mono a.rels_sub) h hr
  exact ⟨_, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨(mem_nearest a).2 this, by simp⟩, rfl⟩, rfl⟩

/-! ### Leaving out a build that another one does -/

theorem Need.covers_iff {a b : Need} : a.covers b = true ↔ (b.pr = true → a.pr = true) ∧ (∀ x ∈ b.roots, x ∈ a.roots) ∧
    (strictOf a.run).known = true ∧ (strictOf b.run).known = true ∧ (strictOf b.run).fails ≤ (strictOf a.run).fails ∧
    (strictOf a.run).config = (strictOf b.run).config := by
  simp only [Need.covers, Strict.covers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true']
  cases a.pr <;> cases b.pr <;> simp [and_assoc]

theorem Need.covers_trans {a b c : Need} (h1 : a.covers b = true) (h2 : b.covers c = true) : a.covers c = true := by
  rw [covers_iff] at *
  exact ⟨fun h => h1.1 (h2.1 h), fun x h => h1.2.1 x (h2.2.1 x h), h1.2.2.1, h2.2.2.2.1, Nat.le_trans h2.2.2.2.2.1 h1.2.2.2.2.1,
    h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

/-- The one that `covered` finds for the need `x.1` at the place `x.2`. -/
private def beats (y x : Need × Nat) : Bool :=
  x.2 != y.2 && y.1.covers x.1 && (y.2 < x.2 || !onlyBuilds y.1.run || !x.1.covers y.1)

/-- What covers a build that is left out for `y` also covers it if `y` is left out itself. -/
private theorem beats_trans {x y z : Need × Nat} (h1 : beats z y = true) (h2 : beats y x = true) (hx : onlyBuilds x.1.run = true)
    (hy : onlyBuilds y.1.run = true) (hi : x.2 = z.2 → x = z) : beats z x = true := by
  simp only [beats, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hy] at *
  obtain ⟨⟨n1, c1⟩, o1⟩ := h1
  obtain ⟨⟨n2, c2⟩, o2⟩ := h2
  have c := Need.covers_trans c1 c2
  by_cases hz : onlyBuilds z.1.run = true
  · by_cases hb : x.1.covers z.1 = true
    · have h3 : x.1.covers y.1 = true := Need.covers_trans hb c1
      have h4 : y.1.covers z.1 = true := Need.covers_trans c2 hb
      simp only [h3, h4, hz, Bool.true_eq_false, or_false] at o1 o2
      exact ⟨⟨by omega, c⟩, .inl (.inl (by omega))⟩
    · exact ⟨⟨fun e => hb (by rw [hi e] at c ⊢; exact c), c⟩, .inr (by simpa using hb)⟩
  · exact ⟨⟨fun e => hz (hi e ▸ hx), c⟩, .inl (.inr (by simpa using hz))⟩

private def standIn (needs : List Need) (x : Need × Nat) : Option (Need × Nat) :=
  if !onlyBuilds x.1.run || x.1.roots.isEmpty then none else needs.zipIdx.find? (beats · x)

private theorem covered_eq (needs : List Need) : covered needs = needs.zipIdx.map fun x => (x.1, (standIn needs x).map (·.1)) := by
  simp only [covered, standIn]
  refine List.map_congr_left fun x _ => ?_
  congr 1; split <;> rfl

private theorem index_inj {needs : List Need} {x y : Need × Nat} (hx : x ∈ needs.zipIdx) (hy : y ∈ needs.zipIdx) (h : x.2 = y.2) : x = y := by
  have h1 := List.mem_zipIdx_iff_getElem?.1 hx
  have h2 := List.mem_zipIdx_iff_getElem?.1 hy
  rw [h, h2] at h1; exact Prod.ext (Option.some.inj h1).symm h

/-- Each one that is left out has one above it that stays. -/
private theorem kept_above {needs : List Need} {n : Nat} {x : Need × Nat} (hx : x ∈ needs.zipIdx) (hn : needs.zipIdx.countP (beats · x) ≤ n) :
    ∃ y ∈ needs.zipIdx, standIn needs y = none ∧ (y = x ∨ y.1.covers x.1 = true) := by
  induction n generalizing x with
  | zero =>
    refine ⟨x, hx, ?_, .inl rfl⟩
    unfold standIn; split
    · rfl
    · exact List.find?_eq_none.2 (List.countP_eq_zero.1 (by omega))
  | succ n ih =>
    cases h : standIn needs x with
    | none => exact ⟨x, hx, h, .inl rfl⟩
    | some y =>
      unfold standIn at h
      split at h
      · cases h
      · next hb =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hb
        have hy := List.mem_of_find?_eq_some h
        have hyx := List.find?_some h
        have hc : y.1.covers x.1 = true := by simp only [beats, Bool.and_eq_true] at hyx; exact hyx.1.2
        by_cases hyb : onlyBuilds y.1.run = true
        · have up : ∀ z ∈ needs.zipIdx, beats z y = true → beats z x = true := fun z hz h => beats_trans h hyx hb.1 hyb (index_inj hx hz)
          have : needs.zipIdx.countP (beats · y) < needs.zipIdx.countP (beats · x) := by
            obtain ⟨a, b, e⟩ := List.append_of_mem hy
            rw [e] at up ⊢
            have h1 := List.countP_mono_left (l := a) fun z hz => up z (by simp [hz])
            have h2 := List.countP_mono_left (l := b) fun z hz => up z (by simp [hz])
            have h3 : beats y y = false := by simp [beats]
            simp only [List.countP_append, List.countP_cons, h3, hyx] at h1 h2 ⊢
            simp; omega
          obtain ⟨z, hz, h0, h1⟩ := ih hy (by omega)
          exact ⟨z, hz, h0, .inr (h1.elim (· ▸ hc) (Need.covers_trans · hc))⟩
        · exact ⟨y, hy, by simp [standIn, hyb], .inr hc⟩

/-- **The plan loses nothing.** Each check of the answer is one that is run, or one that is run covers it. -/
theorem plan_all {r : Reply} {n : Need} (hn : n ∈ r.needs) : n ∈ r.plan.all ∨ ∃ m ∈ r.plan.all, m.covers n = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  obtain ⟨y, hy, h0, h1⟩ := kept_above (needs := r.needs) (x := (r.needs[i], i)) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi])) (Nat.le_refl _)
  have hp : y.1 ∈ r.plan.all := by
    have : (y.1, none) ∈ covered r.needs := by rw [covered_eq]; exact List.mem_map.2 ⟨y, hy, by simp [h0]⟩
    simp only [Plan.all, Reply.plan, List.partition_eq_filter_filter, List.mem_append, List.mem_filter, List.mem_map, Function.comp_apply]
    have hm : ∃ a, (a ∈ covered r.needs ∧ (!a.2.isSome) = true) ∧ a.1 = y.1 := ⟨_, ⟨this, rfl⟩, rfl⟩
    grind
  exact h1.elim (fun e => .inl (by rw [e] at hp; exact hp)) fun h => .inr ⟨_, hp, h⟩

/-! ### What the ledger of `checks` can be trusted for

`gather` lists a link `reads` only for a changed file, and its part says that it has read `reads`. So the part is not true of
all of the code. It has to be true only of what this question can come to. -/

/-- What can matter to the question about `changed`. -/
def Matters (changed : List String) (W : World) : World := fun l => W l ∧ (l.rel = "reads" → l.dst ∈ changed)

theorem reach_matters {changed : List String} {W : World} {t : State}
    (h : Reach checksQuery W (changed.map (⟨"changed", ·⟩)) t) : Reach checksQuery (Matters changed W) (changed.map (⟨"changed", ·⟩)) t := by
  obtain ⟨n, h⟩ := h
  suffices Reach checksQuery (Matters changed W) (changed.map (⟨"changed", ·⟩)) t ∧ (t.point = "changed" → t.name ∈ changed) from this.1
  induction h with
  | here h => obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h; exact ⟨.here h, fun _ => hf⟩
  | @hop _ s _ l _ hl ht ih =>
    have ht' := ht
    obtain ⟨-, w, hw, hs, hr, hn, rfl⟩ := ht'
    simp only [checksQuery, List.mem_cons, List.not_mem_nil, or_false] at hw
    refine ⟨ih.1.hop ⟨hl, fun e => ?_⟩ ht, ?_⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp_all [Wire.given, Link.near]
    · rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **From the code to the list that `mitos run` runs.** `T u` is what is true in one unit. If the parts tell the truth about
what can matter, and the answer is complete, a check with a way to it from a changed file is on the list, or one on the list
covers it. -/
theorem checks_sound {f : Facts} {passed : List String} {u : Uses} {r : Reply} {T : String → World} {c : String}
    (h : reply f passed u = some r) (hc : r.complete = true)
    (ht : ∀ p ∈ f.ledger.given checksQuery.rels, p.True f.ledger.inGroup (Matters f.changed (T p.unit)))
    (hr : Reach checksQuery (fun l => ∃ u ∈ f.ledger.units, T u l) (f.changed.map (⟨"changed", ·⟩)) ⟨"check", c⟩) :
    ∃ n ∈ r.needs, n.run = c ∧ (n ∈ r.plan.all ∨ ∃ m ∈ r.plan.all, m.covers n = true) := by
  obtain ⟨k, hk⟩ := reach_matters hr
  obtain ⟨n, hn, e⟩ := reply_needs h hc (f.ledger.accounted _ (fun u => Matters f.changed (T u)) ht)
    ⟨k, hk.mono fun l ⟨⟨u, hu, hl⟩, hm⟩ => ⟨u, hu, hl, hm⟩⟩
  exact ⟨n, hn, e, plan_all hn⟩

end Cli

#print axioms Cli.checks_sound
