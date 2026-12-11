module

@[expose] public section

/-!
The reorder buffer behind `Hooks.onReady`: results arrive in the order jobs end, and it releases
them in input order, each as soon as every result before it has arrived. It holds a `next` index
and the results that arrived early.
-/

namespace MitosGate.Parallel

structure Reorder (γ : Type) where
  next : Nat
  held : List (Nat × γ)

namespace Reorder

variable {γ : Type}

def init : Reorder γ := ⟨0, []⟩

/-- Releases `next`, `next + 1`, … while the buffer holds them. Each release removes one held
entry, so `fuel = held.length` is enough (`drain_spec`). -/
def drain : Nat → Reorder γ → Reorder γ × List (Nat × γ)
  | 0, r => (r, [])
  | f + 1, r =>
    match r.held.lookup r.next with
    | none => (r, [])
    | some v =>
      let (r', out) := drain f ⟨r.next + 1, r.held.filter fun p => p.1 != r.next⟩
      (r', (r.next, v) :: out)

/-- The result of job `i` arrives. Returns the new buffer and what it releases, in order. -/
def push (r : Reorder γ) (i : Nat) (v : γ) : Reorder γ × List (Nat × γ) :=
  drain (r.held.length + 1) ⟨r.next, (i, v) :: r.held⟩

structure Ok (r : Reorder γ) : Prop where
  nodup : (r.held.map Prod.fst).Nodup
  ge : ∀ p ∈ r.held, r.next ≤ p.1

theorem mem_of_lookup {k : Nat} {b : γ} : ∀ {l : List (Nat × γ)}, l.lookup k = some b → (k, b) ∈ l
  | [], h => by simp [List.lookup] at h
  | (a, c) :: t, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk
      cases h
      simp only [beq_iff_eq] at hk
      subst hk
      simp
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem key_inj {l : List (Nat × γ)} (hnd : (l.map Prod.fst).Nodup) {p q : Nat × γ} (hp : p ∈ l)
    (hq : q ∈ l) (h : p.1 = q.1) : p = q := by
  induction l with
  | nil => cases hp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp (show (a.1 :: t.map Prod.fst).Nodup from hnd)
    rcases List.mem_cons.mp hp with hpa | hp' <;> rcases List.mem_cons.mp hq with hqa | hq'
    · rw [hpa, hqa]
    · exact absurd (by rw [← hpa, h]; exact List.mem_map_of_mem hq') hnd'.1
    · exact absurd (by rw [← hqa, ← h]; exact List.mem_map_of_mem hp') hnd'.1
    · exact ih hnd'.2 hp' hq'

theorem drain_spec : ∀ (f : Nat) (r : Reorder γ), Ok r → r.held.length ≤ f →
    ∃ m, (drain f r).1.next = r.next + m ∧ (drain f r).2.map Prod.fst = List.range' r.next m ∧
      (∀ p, p ∈ r.held ↔ p ∈ (drain f r).2 ∨ p ∈ (drain f r).1.held) ∧ Ok (drain f r).1 ∧
      ∀ p ∈ (drain f r).1.held, (drain f r).1.next < p.1
  | 0, r, hok, hf => by
    have : r.held = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf)
    refine ⟨0, ?_⟩
    simp [drain, this, hok]
  | f + 1, r, hok, hf => by
    unfold drain
    split
    · rename_i hnone
      refine ⟨0, by simp, by simp, by simp, hok, ?_⟩
      intro p hp
      have h1 := hok.ge p hp
      have h2 := (List.lookup_eq_none_iff.mp hnone) p hp
      simp only [bne_iff_ne, ne_eq] at h2
      show r.next < p.1
      omega
    · rename_i v hsome
      have hmem : (r.next, v) ∈ r.held := mem_of_lookup hsome
      have hok' : Ok (⟨r.next + 1, r.held.filter fun p => p.1 != r.next⟩ : Reorder γ) := by
        refine ⟨?_, ?_⟩
        · refine (List.Sublist.nodup ?_ hok.nodup)
          exact List.Sublist.map _ (List.filter_sublist)
        · intro p hp
          have hp' := List.mem_filter.mp hp
          have := hok.ge p hp'.1
          have h2 := hp'.2
          simp only [bne_iff_ne, ne_eq] at h2
          show r.next + 1 ≤ p.1
          omega
      have hlen : (r.held.filter fun p => p.1 != r.next).length ≤ f := by
        have : (r.held.filter fun p => p.1 != r.next).length < r.held.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨(r.next, v), hmem, by simp⟩
        omega
      obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ := drain_spec f _ hok' hlen
      refine ⟨m + 1, ?_, ?_, ?_, hm4, hm5⟩
      · simp only at hm1 ⊢
        omega
      · simp only [List.map_cons, List.range'_succ]
        simp only at hm2
        rw [hm2]
      · intro p
        simp only [List.mem_cons]
        rw [or_assoc]
        have := hm3 p
        simp only [List.mem_filter, bne_iff_ne, ne_eq] at this
        constructor
        · intro hp
          by_cases hpk : p.1 = r.next
          · left
            exact key_inj hok.nodup hp hmem hpk
          · right
            exact this.mp ⟨hp, hpk⟩
        · rintro (rfl | h)
          · exact hmem
          · exact (this.mpr h).1

/-- `ys` is everything that was pushed, in order, and `r` is the buffer after it. -/
structure Good (r : Reorder γ) (ys : List (Nat × γ)) : Prop where
  nodup : (ys.map Prod.fst).Nodup
  ok : Ok r
  gt : ∀ p ∈ r.held, r.next < p.1
  sub : ∀ p ∈ r.held, p ∈ ys
  mem : ∀ k, k ∈ ys.map Prod.fst ↔ k < r.next ∨ k ∈ r.held.map Prod.fst

theorem good_init : Good (init : Reorder γ) [] where
  nodup := List.nodup_nil
  ok := ⟨List.nodup_nil, by simp [init]⟩
  gt := by simp [init]
  sub := by simp [init]
  mem := by simp [init]

theorem push_spec {r : Reorder γ} {ys : List (Nat × γ)} (hg : Good r ys) {i : Nat} (hi : i ∉ ys.map Prod.fst)
    (v : γ) :
    ∃ m, (push r i v).1.next = r.next + m ∧ (push r i v).2.map Prod.fst = List.range' r.next m ∧
      (∀ p ∈ (push r i v).2, p ∈ ys ++ [(i, v)]) ∧ Good (push r i v).1 (ys ++ [(i, v)]) := by
  have hge : r.next ≤ i := by
    refine Classical.byContradiction fun h => ?_
    exact hi ((hg.mem i).mpr (Or.inl (by omega)))
  have hik : i ∉ r.held.map Prod.fst := fun h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact hi (List.mem_map_of_mem (hg.sub p hp))
  have hok0 : Ok (⟨r.next, (i, v) :: r.held⟩ : Reorder γ) := by
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨hik, hg.ok.nodup⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hge
      · exact hg.ok.ge p hp
  obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ :=
    drain_spec (r.held.length + 1) ⟨r.next, (i, v) :: r.held⟩ hok0 (by simp)
  simp only at hm1 hm2
  have hsub0 : ∀ p, p ∈ (⟨r.next, (i, v) :: r.held⟩ : Reorder γ).held →
      p ∈ ys ++ [(i, v)] := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · exact List.mem_append_left _ (hg.sub p hp)
  have hp : push r i v = drain (r.held.length + 1) ⟨r.next, (i, v) :: r.held⟩ := rfl
  rw [hp]
  have hout : ∀ p ∈ (drain (r.held.length + 1) ⟨r.next, (i, v) :: r.held⟩).2, p ∈ ys ++ [(i, v)] :=
    fun p hp => hsub0 p ((hm3 p).mpr (Or.inl hp))
  refine ⟨m, hm1, hm2, hout, ?_, hm4, hm5, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hg.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb hab => by
      rw [List.mem_singleton] at hb
      subst hb
      subst hab
      exact hi ha⟩
  · intro p hp
    exact hsub0 p ((hm3 p).mpr (Or.inr hp))
  · intro k
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    rw [hm1]
    constructor
    · intro hk
      have hk' : k < r.next ∨ k ∈ (⟨r.next, (i, v) :: r.held⟩ : Reorder γ).held.map Prod.fst := by
        rcases hk with hk | rfl
        · rcases (hg.mem k).mp hk with h | h
          · exact Or.inl h
          · exact Or.inr (by simp [h])
        · exact Or.inr (by simp)
      rcases hk' with h | h
      · exact Or.inl (by omega)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        rcases (hm3 p).mp hp with ho | hh
        · have : p.1 ∈ List.range' r.next m := hm2 ▸ List.mem_map_of_mem ho
          have := List.mem_range'_1.mp this
          exact Or.inl (by omega)
        · exact Or.inr (List.mem_map_of_mem hh)
    · rintro (h | h)
      · by_cases hk : k < r.next
        · exact Or.inl ((hg.mem k).mpr (Or.inl hk))
        · have : k ∈ List.range' r.next m := List.mem_range'_1.mpr ⟨by omega, by omega⟩
          rw [← hm2] at this
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
          have := hsub0 p ((hm3 p).mpr (Or.inl hp))
          rcases List.mem_append.mp this with h | h
          · exact Or.inl (List.mem_map_of_mem h)
          · simp at h; subst h; exact Or.inr rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        have := hsub0 p ((hm3 p).mpr (Or.inr hp))
        rcases List.mem_append.mp this with h | h
        · exact Or.inl (List.mem_map_of_mem h)
        · simp at h; subst h; exact Or.inr rfl

theorem good_complete {r : Reorder γ} {ys : List (Nat × γ)} (hg : Good r ys) {len : Nat}
    (hp : (ys.map Prod.fst).Perm (List.range len)) : r.next = len ∧ r.held = [] := by
  have hmem : ∀ k, k < len ↔ k ∈ ys.map Prod.fst := fun k => by
    rw [hp.mem_iff, List.mem_range]
  have hle : r.next ≤ len := by
    refine Classical.byContradiction fun h => ?_
    have := (hmem len).mpr ((hg.mem len).mpr (Or.inl (by omega)))
    omega
  have hge : len ≤ r.next := by
    refine Classical.byContradiction fun h => ?_
    have h2 : r.next ∈ ys.map Prod.fst := (hmem r.next).mp (by omega)
    rcases (hg.mem r.next).mp h2 with h3 | h3
    · omega
    · obtain ⟨p, hpm, hpk⟩ := List.mem_map.mp h3
      have := hg.gt p hpm
      omega
  refine ⟨by omega, ?_⟩
  cases hh : r.held with
  | nil => rfl
  | cons p t =>
    have hpm : p ∈ r.held := by rw [hh]; simp
    have h1 := hg.gt p hpm
    have h2 := (hmem p.1).mpr (List.mem_map_of_mem (hg.sub p hpm))
    omega

end Reorder

namespace Fixture

theorem reorderHoldsUntilNext :
    ((Reorder.init : Reorder Nat).push 2 20).2 = [] ∧
    (((Reorder.init : Reorder Nat).push 2 20).1.push 0 0).2 = [(0, 0)] ∧
    ((((Reorder.init : Reorder Nat).push 2 20).1.push 0 0).1.push 1 10).2 = [(1, 10), (2, 20)] := by
  decide

end Fixture

end MitosGate.Parallel
