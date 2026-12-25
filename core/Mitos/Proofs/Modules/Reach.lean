module

public import Mitos.Core.Spec.Modules.Theorems
public import Mitos.Impl.Modules.Impact

@[expose] public section

/-! The search finds what a node affects, with the length of each shortest route. -/

namespace Mitos.Proofs.Modules

open Mitos.Impl.Modules
open Mitos.Modules (Step Affects Affected Chain Certified CertifiedAt Into IsImpact StatusExact sure)

/-! ## New nodes -/

section
variable {κ : Type} [DecidableEq κ]

theorem mem_freshIn {old new ks : List κ} {k : κ} :
    k ∈ freshIn old new ks ↔ k ∈ new ∨ k ∈ ks ∧ k ∉ old := by
  induction ks generalizing new with
  | nil => simp [freshIn]
  | cons j ks ih =>
    by_cases hj : j ∈ old ∨ j ∈ new
    · simp only [freshIn, hj, ite_true, ih, List.mem_cons]
      constructor
      · tauto
      · rintro (h | ⟨rfl | h, hn⟩) <;> tauto
    · simp only [freshIn, hj, ite_false, ih, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h) <;> tauto
      · tauto

theorem nodup_freshIn {old new ks : List κ} (h : new.Nodup) : (freshIn old new ks).Nodup := by
  induction ks generalizing new with
  | nil => exact h
  | cons j ks ih =>
    by_cases hj : j ∈ old ∨ j ∈ new
    · simpa only [freshIn, hj, ite_true] using ih h
    · simp only [freshIn, hj, ite_false]
      exact ih (List.nodup_cons.2 ⟨fun h => hj (.inr h), h⟩)

variable [Hashable κ]

theorem mem_distinct {l : List κ} {k : κ} : k ∈ distinct l ↔ k ∈ l := by
  simp [distinct_eq, mem_freshIn]

theorem nodup_distinct (l : List κ) : (distinct l).Nodup := by
  rw [distinct_eq]; exact nodup_freshIn List.nodup_nil

end

/-! ## Rounds -/

section
variable {α : Type}

/-- The node is `e` steps away, as far as the search knows. -/
def At (x : α) (found : List (α × Nat)) (y : α) (e : Nat) : Prop := y = x ∧ e = 0 ∨ (y, e) ∈ found

/-- What holds before each round: all that is `d` steps away or nearer is found. -/
structure Inv (ss : List (Step α)) (x : α) (d : Nat) (front : List α) (found : List (α × Nat)) :
    Prop where
  nodup  : (found.map (·.1)).Nodup
  sorted : (found.map (·.2)).Pairwise (· ≥ ·)
  le     : ∀ p ∈ found, 1 ≤ p.2 ∧ p.2 ≤ d
  front  : ∀ y, y ∈ front ↔ At x found y d
  step   : ∀ p ∈ found, ∃ s ∈ ss, s.user = p.1 ∧ ∃ e, At x found s.file e ∧ p.2 = e + 1
  closed : ∀ s ∈ ss, ∀ e < d, At x found s.file e → ∃ k ≤ e + 1, (s.user, k) ∈ found

/-- What holds of the result. -/
structure Done (ss : List (Step α)) (x : α) (found : List (α × Nat)) : Prop where
  nodup  : (found.map (·.1)).Nodup
  sorted : (found.map (·.2)).Pairwise (· ≥ ·)
  step   : ∀ p ∈ found, ∃ s ∈ ss, s.user = p.1 ∧ ∃ e, At x found s.file e ∧ p.2 = e + 1
  closed : ∀ s ∈ ss, ∀ e, At x found s.file e → ∃ k ≤ e + 1, (s.user, k) ∈ found

variable [DecidableEq α]

theorem roundsIn_done {ss : List (Step α)} {x : α} {next : α → List α}
    (hnext : ∀ y z, z ∈ next y ↔ ∃ s ∈ ss, s.file = y ∧ s.user = z) {n d : Nat} {front : List α}
    {found : List (α × Nat)} (h : Inv ss x d front found) (hn : ss.length < n + found.length) :
    Done ss x (roundsIn next n d front found) := by
  induction n generalizing d front found with
  | zero =>
    have hs : found.map (·.1) ⊆ ss.map (·.user) := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨s, hs, hu, -⟩ := h.step p hp
      exact List.mem_map.2 ⟨s, hs, hu⟩
    have := (List.Nodup.subperm h.nodup hs).length_le
    simp only [List.length_map] at this
    omega
  | succ n ih =>
    have hnew : ∀ y, y ∈ freshIn (found.map (·.1)) [] (front.flatMap next) ↔
        (∃ s ∈ ss, At x found s.file d ∧ s.user = y) ∧ y ∉ found.map (·.1) := fun y => by
      simp only [mem_freshIn, List.not_mem_nil, false_or, List.mem_flatMap, hnext, h.front]
      refine and_congr_left' ⟨?_, ?_⟩
      · rintro ⟨_, ha, s, hs, rfl, hu⟩; exact ⟨s, hs, ha, hu⟩
      · rintro ⟨s, hs, ha, hu⟩; exact ⟨_, ha, s, hs, rfl, hu⟩
    have hclosed : ∀ s ∈ ss, ∀ e ≤ d, At x found s.file e →
        (∃ k ≤ e + 1, (s.user, k) ∈ found) ∨
          e = d ∧ s.user ∈ freshIn (found.map (·.1)) [] (front.flatMap next) := by
      intro s hs e he ha
      rcases Nat.lt_or_eq_of_le he with he | rfl
      · exact .inl (h.closed s hs e he ha)
      · by_cases hm : s.user ∈ found.map (·.1)
        · obtain ⟨p, hp, hu⟩ := List.mem_map.1 hm
          exact .inl ⟨p.2, Nat.le_succ_of_le (h.le p hp).2, hu ▸ hp⟩
        · exact .inr ⟨rfl, (hnew _).2 ⟨⟨s, hs, ha, rfl⟩, hm⟩⟩
    have hle : ∀ y e, At x found y e → e ≤ d := by
      rintro y e (⟨-, rfl⟩ | hp)
      · exact Nat.zero_le _
      · exact (h.le _ hp).2
    simp only [roundsIn]
    have hnd : (freshIn (found.map (·.1)) [] (front.flatMap next)).Nodup :=
      nodup_freshIn List.nodup_nil
    generalize freshIn (found.map (·.1)) [] (front.flatMap next) = new at *
    split
    · next he =>
      rw [List.isEmpty_iff] at he
      refine ⟨h.nodup, h.sorted, h.step, fun s hs e ha => ?_⟩
      exact (hclosed s hs e (hle _ _ ha) ha).resolve_right (by simp [he])
    · next he =>
      have hpos : 0 < new.length := by
        cases new with
        | nil => simp at he
        | cons => simp
      have hd : ∀ y k, (y, k) ∈ new.map (·, d + 1) ↔ y ∈ new ∧ k = d + 1 := fun y k => by
        simp only [List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨hz, rfl⟩
        · rintro ⟨hz, rfl⟩; exact ⟨y, hz, rfl, rfl⟩
      have hup : ∀ y e, At x found y e → At x (new.map (·, d + 1) ++ found) y e := fun y e ha =>
        ha.imp_right (List.mem_append_right _)
      refine ih ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by simp only [List.length_append, List.length_map]; omega)
      · rw [List.map_append, List.map_map]
        simp only [Function.comp_def, List.map_id']
        exact List.nodup_append.2 ⟨hnd, h.nodup, fun y hy z hz he => ((hnew y).1 hy).2 (he ▸ hz)⟩
      · rw [List.map_append, List.map_map]
        refine List.pairwise_append.2 ⟨?_, h.sorted, ?_⟩
        · simp [Function.comp_def]
        · intro k hk j hj
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
          exact Nat.le_succ_of_le (h.le p hp).2
      · rintro ⟨y, k⟩ hp
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨-, rfl⟩ := (hd y k).1 hp; simp
        · exact ⟨(h.le _ hp).1, Nat.le_succ_of_le (h.le _ hp).2⟩
      · intro y
        refine ⟨fun hy => .inr (List.mem_append_left _ ((hd _ _).2 ⟨hy, rfl⟩)), ?_⟩
        rintro (⟨-, h0⟩ | hp)
        · omega
        · rcases List.mem_append.1 hp with hp | hp
          · exact ((hd _ _).1 hp).1
          · have := (h.le _ hp).2
            simp only at this
            omega
      · rintro ⟨y, k⟩ hp
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨hy, rfl⟩ := (hd y k).1 hp
          obtain ⟨⟨s, hs, ha, hu⟩, -⟩ := (hnew y).1 hy
          exact ⟨s, hs, hu, d, hup _ _ ha, rfl⟩
        · obtain ⟨s, hs, hu, e, ha, hk⟩ := h.step _ hp
          exact ⟨s, hs, hu, e, hup _ _ ha, hk⟩
      · intro s hs e he ha
        have ha : At x found s.file e := by
          refine ha.imp_right fun hp => (List.mem_append.1 hp).resolve_left fun hp => ?_
          have := ((hd _ _).1 hp).2
          omega
        rcases hclosed s hs e (Nat.le_of_lt_succ he) ha with ⟨k, hk, hm⟩ | ⟨rfl, hm⟩
        · exact ⟨k, hk, List.mem_append_right _ hm⟩
        · exact ⟨e + 1, Nat.le_refl _, List.mem_append_left _ ((hd _ _).2 ⟨hm, rfl⟩)⟩

variable [Hashable α]

theorem reach_done (ss : List (Step α)) (x : α) : Done ss x (reach ss x).reverse := by
  rw [reach_eq, List.reverse_reverse]
  refine roundsIn_done (d := 0) (fun y z => ?_) ⟨by simp, by simp, by simp, fun y => ?_, by simp, ?_⟩ ?_
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
  · simp [At]
  · intro s hs e he; omega
  · simp

/-! ## Impact -/

variable {ss : List (Step α)} {x : α}

theorem impactBy_nodes (counts : Step α → Bool) :
    (impactBy counts ss x).map (·.node) = (reach ss x).map (·.1) := by
  simp [impactBy, Function.comp_def]

theorem impactBy_certified (counts : Step α → Bool) :
    Certified (counts · = true) ss x (impactBy counts ss x) := by
  have h := reach_done ss x
  have hat : ∀ y e, At x (reach ss x).reverse y e ↔ y = x ∧ e = 0 ∨ (y, e) ∈ reach ss x := by
    simp [At]
  have hu : ∀ {y j k}, (y, j) ∈ reach ss x → (y, k) ∈ reach ss x → j = k := fun hj hk => by
    have := List.inj_on_of_nodup_map h.nodup (List.mem_reverse.2 hj) (List.mem_reverse.2 hk) rfl
    simpa using this
  have hm : ∀ m ∈ impactBy counts ss x, (m.node, m.distance) ∈ reach ss x := fun m hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact hp
  have hm' : ∀ y k, (y, k) ∈ reach ss x → ∃ m ∈ impactBy counts ss x, m.node = y ∧ m.distance = k :=
    fun y k hp => ⟨_, List.mem_map.2 ⟨_, hp, rfl⟩, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, fun m hml => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [impactBy_nodes, ← List.nodup_reverse, ← List.map_reverse]; exact h.nodup
  · have : (impactBy counts ss x).map (·.distance) = (reach ss x).map (·.2) := by
      simp [impactBy, Function.comp_def]
    rw [this, ← List.pairwise_reverse, ← List.map_reverse]
    exact h.sorted
  · intro s hs hf
    rw [impactBy_nodes] at hf ⊢
    obtain ⟨e, ha⟩ : ∃ e, At x (reach ss x).reverse s.file e := by
      rcases hf with hf | hf
      · exact ⟨0, .inl ⟨hf, rfl⟩⟩
      · obtain ⟨p, hp, he⟩ := List.mem_map.1 hf
        exact ⟨p.2, .inr (List.mem_reverse.2 (he ▸ hp))⟩
    obtain ⟨k, -, hk⟩ := h.closed s hs e ha
    exact List.mem_map.2 ⟨_, List.mem_reverse.1 hk, rfl⟩
  · obtain ⟨s, hs, hu, e, ha, hd⟩ := h.step _ (List.mem_reverse.2 (hm m hml))
    refine ⟨s, hs, hu, ?_⟩
    rcases (hat _ _).1 ha with ⟨hf, rfl⟩ | hp
    · exact .inl ⟨hf, hd⟩
    · obtain ⟨n, hn, h1, h2⟩ := hm' _ _ hp
      exact .inr ⟨n, hn, h1.symm, by rw [h2]; exact hd⟩
  · intro s hs hsu
    have key : ∀ e, At x (reach ss x).reverse s.file e → m.distance ≤ e + 1 := fun e ha => by
      obtain ⟨k, hk, hp⟩ := h.closed s hs e ha
      rw [hsu] at hp
      exact hu (hm m hml) (List.mem_reverse.1 hp) ▸ hk
    exact ⟨fun hf => key 0 (.inl ⟨hf, rfl⟩), fun n hn hf =>
      key _ (.inr (List.mem_reverse.2 (hf ▸ hm n hn)))⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hml
    exact nodup_distinct _
  · have hi : ∀ s, (s.file == x || counts s && (setOf ((reach ss x).map (·.1))).get s.file) = true ↔
        Into (counts · = true) x (impactBy counts ss x) s := fun s => by
      simp only [Into, impactBy_nodes, setOf_eq, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
        List.contains_iff_mem]
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hml
    simp only [group_eq, mem_distinct, List.mem_map, List.mem_filter, decide_eq_true_eq, hi]
    exact ⟨fun i ⟨s, ⟨⟨hs, hu⟩, hf⟩, he⟩ => ⟨s, hs, he, hu, hf⟩,
      fun s hs hu hf => ⟨s, ⟨⟨hs, hu⟩, hf⟩, rfl⟩⟩

theorem mem_reach {y : α} : y ∈ (reach ss x).map (·.1) ↔ Affects ss x y := by
  rw [← impactBy_nodes fun _ => true]
  exact (impactBy_certified _).isImpact.2.2.1 y

/-- The number beside a node is the length of its shortest way to `x`. -/
theorem reach_least {y : α} {k : Nat} (h : (y, k) ∈ reach ss x) :
    (∃ r, r.length = k ∧ (∀ s ∈ r, s ∈ ss) ∧ Chain r y x) ∧
      ∀ r, (∀ s ∈ r, s ∈ ss) → Chain r y x → k ≤ r.length := by
  have hm : _ ∈ impactBy (fun _ => true) ss x := List.mem_map.2 ⟨_, h, rfl⟩
  have := (impactBy_certified _).isImpact.2.2.2 _ hm
  exact ⟨this.1, this.2.1⟩

theorem impactBy_status (counts : Step α → Bool) : StatusExact ss x (impactBy counts ss x) := by
  intro m hm
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hm
  simp only [setOf_eq]
  rw [← mem_reach, ← List.contains_iff_mem]
  split <;> simp_all

end

theorem impact_exact : Mitos.Modules.ImpactExact impact := fun _ _ _ ss x => by
  have h := (impactBy_certified (ss := ss) (x := x) fun _ => true).isImpact
  simpa only [impact] using h

theorem impact_status : Mitos.Modules.ImpactStatus impact := fun _ _ _ _ _ => impactBy_status _

theorem repositories_exact : Mitos.Modules.RepositoriesExact repositories := fun ss x => by
  have h := (impactBy_certified (ss := Mitos.Modules.ofRepos ss) (x := x)
    fun s => s.file != s.user).isImpact
  simp only [bne_iff_ne] at h
  exact ⟨h, impactBy_status _⟩

end Mitos.Proofs.Modules
