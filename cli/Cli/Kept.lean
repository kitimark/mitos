module

public import Cli.Plan
import all Cli.Plan
import all Cli.Reply
import all Cli.Strict

public section

/-!
# No check gets lost between the ledger and what is run

`mitos run` runs `Reply.plan`, which leaves a build out if another check says as much. These theorems are about those
functions, and not about a copy of them. That `Need.covers` says the right thing about Lake is not proved: the suites
`StandsIn` and `Checks` compare it with Lake.
-/

namespace Cli
open Mitos

theorem Need.covers_trans {a b c : Need} (h1 : a.covers b = true) (h2 : b.covers c = true) : a.covers c = true := by
  simp only [Need.covers, Strict.covers, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, beq_iff_eq, Bool.not_eq_true'] at *
  obtain ⟨⟨⟨⟨p1, r1⟩, d1⟩, m1⟩, ⟨⟨k1, k1'⟩, f1⟩, c1⟩ := h1
  obtain ⟨⟨⟨⟨p2, r2⟩, d2⟩, m2⟩, ⟨⟨k2, k2'⟩, f2⟩, c2⟩ := h2
  refine ⟨⟨⟨⟨?_, fun x hx => r1 x (r2 x hx)⟩, fun x hx => d1 x (d2 x hx)⟩, fun x hx => m1 x (m2 x hx)⟩, ⟨⟨k1, k2'⟩, Nat.le_trans f2 f1⟩, c1.trans c2⟩
  rcases p2 with h | h
  · rcases p1 with h' | h'
    · exact .inl h'
    · rw [h] at h'; cases h'
  · exact .inr h

theorem Need.covers_self {a b : Need} (h : a.covers b = true) : b.covers b = true := by
  simp only [Need.covers, Strict.covers, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, beq_iff_eq, Bool.not_eq_true'] at *
  exact ⟨⟨⟨⟨by cases b.pr <;> simp, fun x hx => hx⟩, fun x hx => hx⟩, fun x hx => hx⟩, ⟨⟨h.2.1.1.2, h.2.1.1.2⟩, Nat.le_refl _⟩, trivial⟩

/-- Who stands in for the need at `i`. -/
private def standIn (needs : List Need) (n : Need) (i : Nat) : Option (Need × Nat) :=
  if !onlyBuilds n.run || n.roots.isEmpty then none else
    needs.zipIdx.find? fun (m, j) => i != j && m.covers n && (j < i || !onlyBuilds m.run || !n.covers m)

private theorem covered_eq (needs : List Need) :
    covered needs = needs.zipIdx.map fun (n, i) => (n, (standIn needs n i).map (·.1)) := by
  unfold covered standIn
  congr 1; funext ⟨n, i⟩; dsimp only; split <;> rfl

private theorem count_lt {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) {x : α} :
    ∀ {l : List α}, x ∈ l → q x = true → ¬ p x = true → l.countP p < l.countP q
  | y :: l, hx, hq, hp => by
    have le : l.countP p ≤ l.countP q := List.countP_mono_left fun x _ => h x
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [hq, hp, ite_true]; simp; omega
    · have := count_lt h hx hq hp
      have := h y
      cases h1 : p y <;> cases h2 : q y <;> simp_all <;> omega

/-- How many needs say all that `n` says. It falls from a need to a stricter one that stands in for it. -/
private def above (needs : List Need) (n : Need) : Nat := needs.countP (·.covers n)

private theorem standIn_kept (needs : List Need) : ∀ (u i : Nat) (n : Need), above needs n = u → (n, i) ∈ needs.zipIdx →
    ∀ q, standIn needs n i = some q → ∃ k j, (k, j) ∈ needs.zipIdx ∧ standIn needs k j = none ∧ k.covers n = true := by
  intro u
  induction u using Nat.strongRecOn with | _ u up =>
  intro i
  induction i using Nat.strongRecOn with | _ i left =>
  rintro n hu hn ⟨m, j⟩ hq
  have hs := hq
  unfold standIn at hs
  split at hs
  · cases hs
  have hm := List.mem_of_find?_eq_some hs
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
  obtain ⟨⟨-, hc⟩, hd⟩ := hp
  cases hk : standIn needs m j with
  | none => exact ⟨m, j, hm, hk, hc⟩
  | some q =>
    have more : ∃ k j, (k, j) ∈ needs.zipIdx ∧ standIn needs k j = none ∧ k.covers m = true := by
      have le : above needs m ≤ above needs n := List.countP_mono_left fun x _ h => Need.covers_trans h hc
      by_cases hb : n.covers m = true
      · have same : above needs m = u := by
          have : above needs n ≤ above needs m := List.countP_mono_left fun x _ h => Need.covers_trans h hb
          omega
        rcases hd with (h | h) | h
        · exact left j h m same hm q hk
        · simp [standIn, h] at hk
        · rw [hb] at h; cases h
      · -- `n` says all that it says itself, and it does not say all that `m` says. So fewer needs stand above `m`.
        refine up _ (hu ▸ count_lt (fun x h => Need.covers_trans h hc) (List.fst_mem_of_mem_zipIdx hn)
          (Need.covers_self hc) hb) j m rfl hm q hk
    obtain ⟨k, l, h1, h2, h3⟩ := more
    exact ⟨k, l, h1, h2, Need.covers_trans h3 hc⟩

/-- **What is left out has a stand-in that stays.** No chain and no pair of equal builds leaves the last one out. -/
theorem covered_kept {needs : List Need} {n m : Need} (h : (n, some m) ∈ covered needs) :
    ∃ k, (k, none) ∈ covered needs ∧ k.covers n = true := by
  rw [covered_eq] at h ⊢
  obtain ⟨⟨n', i⟩, hi, he⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.1 he
  obtain ⟨k, j, h1, h2, h3⟩ := standIn_kept needs _ i n' rfl hi q hq
  exact ⟨k, List.mem_map.2 ⟨(k, j), h1, by simp [h2]⟩, h3⟩

theorem covered_fst (needs : List Need) : (covered needs).map (·.1) = needs := by
  rw [covered_eq, List.map_map]
  exact (List.zipIdx_map_fst ..)

private theorem parted {α : Type} (p : α → Bool) (l : List α) : ((l.partition p).1 ++ (l.partition p).2).Perm l := by
  rw [List.partition_eq_filter_filter]; exact List.filter_append_perm p l

/-- What is run is what has no stand-in. -/
theorem Reply.plan_all (r : Reply) :
    r.plan.all.Perm (((covered r.needs).filter (!·.2.isSome)).map (·.1)) := by
  simp only [Reply.plan, Plan.all, List.partition_eq_filter_filter, Function.comp_def]
  generalize ((covered r.needs).filter (!·.2.isSome)).map (·.1) = ks
  let late (n : Need) := r.uses.2.2.isNone && !n.own && n.direct.isEmpty && n.using_.isEmpty && n.unsure.isEmpty
  let own (n : Need) := n.own || !n.compiles.isEmpty
  have h1 := List.filter_append_perm late ((ks.filter (·.pr)).filter own)
  have h2 := List.filter_append_perm own (ks.filter (·.pr))
  have h3 := List.filter_append_perm (·.pr) ks
  refine .trans ?_ h3
  refine .trans ?_ (List.perm_append_comm)
  rw [List.append_assoc, List.append_assoc]
  refine .append_left _ (.trans ?_ h2)
  rw [← List.append_assoc]
  exact (List.perm_append_comm.trans h1).append_right _

/-- **The plan has each need once**, to run or left out. -/
theorem Reply.plan_perm (r : Reply) : (r.plan.all ++ r.plan.less).Perm r.needs := by
  have h : r.plan.less = ((covered r.needs).filter (·.2.isSome)).map (·.1) := by
    simp [Reply.plan, List.partition_eq_filter_filter]
  rw [h]
  refine (r.plan_all.append_right _).trans (List.perm_append_comm.trans ?_)
  rw [← List.map_append]
  exact (((List.filter_append_perm (·.2.isSome) (covered r.needs))).map _).trans (.of_eq (covered_fst _))

/-- **Nothing is lost.** Each need is run, or one that is run says all that it says. -/
theorem Reply.plan_covers (r : Reply) {n : Need} (hn : n ∈ r.needs) :
    n ∈ r.plan.all ∨ ∃ k ∈ r.plan.all, k.covers n = true := by
  have there {k : Need} (h : (k, none) ∈ covered r.needs) : k ∈ r.plan.all :=
    r.plan_all.mem_iff.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, rfl⟩, rfl⟩)
  rw [← covered_fst r.needs] at hn
  obtain ⟨⟨n, o⟩, h, rfl⟩ := List.mem_map.1 hn
  cases o with
  | none => exact .inl (there h)
  | some m => obtain ⟨k, hk, hc⟩ := covered_kept h; exact .inr ⟨k, there hk, hc⟩

/-- **Uses never take a check away.** What the compiled files say changes the order and the words, not the list. -/
theorem reply_uses (f : Facts) (passed : List String) (u v : Uses) :
    (reply f passed u).map (fun r => r.needs.map fun n => (n.run, n.pr, n.roots, n.direct, n.own)) =
      (reply f passed v).map (fun r => r.needs.map fun n => (n.run, n.pr, n.roots, n.direct, n.own)) := by
  unfold reply
  cases ask (.of f.ledger) checksQuery (f.changed.map (⟨"changed", ·⟩)) with
  | none => rfl
  | some a => simp [Function.comp_def]

/-- The needs are the checks that the walk found. -/
theorem reply_needs {f : Facts} {passed : List String} {u : Uses} {r : Reply} (h : reply f passed u = some r) :
    ∃ a, ask (.of f.ledger) checksQuery (f.changed.map (⟨"changed", ·⟩)) = some a ∧ r.complete = a.complete ∧
      r.needs.map (·.run) = ((a.nearest.map (·.1)).filter (·.point == "check")).map (·.name) := by
  unfold reply at h
  cases ha : ask (.of f.ledger) checksQuery (f.changed.map (⟨"changed", ·⟩)) with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h; cases h
    exact ⟨a, rfl, rfl, by simp [Function.comp_def]⟩

/-- **From the ledger to what is run.** If the answer is complete and the ledger accounts for the code, then each check
that a change can reach in the code is run, or one that is run says all that it says. -/
theorem reply_all {f : Facts} {passed : List String} {u : Uses} {r : Reply} (h : reply f passed u = some r)
    (hc : r.complete = true) {W : World} (ha : Accounted f.ledger checksQuery.rels W) {c : String}
    (hr : Reach checksQuery W (f.changed.map (⟨"changed", ·⟩)) ⟨"check", c⟩) :
    ∃ n ∈ r.needs, n.run = c ∧ (n ∈ r.plan.all ∨ ∃ k ∈ r.plan.all, k.covers n = true) := by
  obtain ⟨a, -, hac, hn⟩ := reply_needs h
  have hs : (⟨"check", c⟩ : State) ∈ a.states := Classical.byContradiction fun hs =>
    a.not_reached (hac ▸ hc) (ha.mono a.rels_sub) hs hr
  have : c ∈ r.needs.map (·.run) := by
    rw [hn]
    refine List.mem_map.2 ⟨⟨"check", c⟩, List.mem_filter.2 ⟨?_, by simp⟩, rfl⟩
    obtain ⟨k, hk, he⟩ := List.mem_map.1 (show _ ∈ a.marks.toList.map (·.1) from hs)
    refine List.mem_map.2 ⟨(k.1, k.2.depth), ?_, he⟩
    exact (List.mergeSort_perm ..).mem_iff.2 (List.mem_map.2 ⟨k, hk, rfl⟩)
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 this
  exact ⟨n, hn, rfl, r.plan_covers hn⟩


end Cli
