module

public import Mitos.Impl.Modules.Routes
public import Mitos.Proofs.Modules.Reach

@[expose] public section

/-! Which steps lie between two nodes, and how far a node is from the end of a route. -/

namespace Mitos.Proofs.Modules

open Mitos.Impl.Modules
open Mitos.Modules (Step Uses Affects Chain IsRoute cut routesUpTo mem_routesUpTo affects_iff_route)

variable {α : Type}

theorem Affects.mono {ss tt : List (Step α)} (h : ss ⊆ tt) {x y : α} (ha : Affects ss x y) :
    Affects tt x y :=
  Relation.TransGen.mono (fun _ _ ⟨s, hs, k⟩ => ⟨s, h hs, k⟩) _ _ ha

/-- A chain is no shorter than some route. -/
theorem exists_route_le {ss : List (Step α)} {a b : α} {r : List (Step α)} (hs : ∀ s ∈ r, s ∈ ss)
    (hc : Chain r a b) : ∃ q, IsRoute ss a b q ∧ q.length ≤ r.length := by
  classical
  induction r generalizing a with
  | nil => exact hc.elim
  | cons s r ih =>
    have hsm := hs s (by simp)
    have one : s.file = b → ∃ q, IsRoute ss a b q ∧ q.length ≤ (s :: r).length := fun hf =>
      ⟨[s], ⟨by simpa using hsm, ⟨hc.head, hf⟩, by simp, by simp⟩, by simp⟩
    cases r with
    | nil => exact one hc.2
    | cons t r =>
      by_cases hf : s.file = b
      · exact one hf
      obtain ⟨q, ⟨h1, h2, h3, h4⟩, hl⟩ := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)) hc.2
      have hl' : q.length ≤ (s :: t :: r).length := Nat.le_succ_of_le hl
      by_cases hu : a ∈ q.map (·.user)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        obtain ⟨p, w, rfl⟩ := List.append_of_mem hv
        refine ⟨v :: w, ⟨fun u hu => h1 u (List.mem_append_right _ hu), h2.drop, ?_, fun hm => h4 ?_⟩, ?_⟩
        · rw [List.map_append] at h3; exact (List.nodup_append.1 h3).2.1
        · cases p with
          | nil => exact hm
          | cons u p =>
            simp only [List.cons_append, List.tail_cons, List.map_append, List.map_cons] at hm ⊢
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
        · simp only [List.length_append] at hl'; omega
      · cases q with
        | nil => exact h2.elim
        | cons v w =>
          refine ⟨s :: v :: w, ⟨List.forall_mem_cons.2 ⟨hsm, h1⟩, ⟨hc.1, h2⟩,
            List.nodup_cons.2 ⟨by have := hc.1; subst this; exact hu, h3⟩, fun hm => ?_⟩, Nat.succ_le_succ hl⟩
          rcases List.mem_cons.1 hm with he | hm
          · exact hf (h2.head.symm.trans he.symm)
          · exact h4 hm

/-- Each step of a chain but the first starts at a node that the start needs. -/
theorem affects_of_mem_tail {ss : List (Step α)} {a b : α} {r : List (Step α)}
    (hs : ∀ s ∈ r, s ∈ ss) (hc : Chain r a b) : ∀ s ∈ r.tail, Affects ss s.user a := by
  induction r generalizing a with
  | nil => exact hc.elim
  | cons s r ih =>
    cases r with
    | nil => simp
    | cons t r =>
      have h1 : Affects ss t.user a := .single ⟨s, hs s (by simp), hc.2.head.symm, hc.1⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact h1
      · have := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hc.2 u hu
        rw [← hc.2.head] at this
        exact this.trans h1

variable [DecidableEq α]

/-! ## What the search says of a node -/

theorem lookup_eq_none {β : Type} {l : List (α × β)} {y : α} :
    l.lookup y = none ↔ y ∉ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨x, k⟩ := e
    by_cases h : y = x
    · subst h; simp
    · simp [List.lookup_cons, show (y == x) = false by simpa using h, ih, h]

theorem mem_of_lookup {β : Type} {l : List (α × β)} {y : α} {k : β} (h : l.lookup y = some k) :
    (y, k) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨x, j⟩ := e
    by_cases hx : y = x
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      simp [h]
    · simp only [List.lookup_cons, show (y == x) = false by simpa using hx] at h
      exact List.mem_cons_of_mem _ (ih h)

variable [Hashable α]

theorem lookup_reach_none {ss : List (Step α)} {b y : α} :
    (reach ss b).lookup y = none ↔ ¬ Affects ss b y := by
  rw [lookup_eq_none, mem_reach]

/-! ## Between -/

omit [DecidableEq α] [Hashable α] in
theorem affects_reversed {ss : List (Step α)} {x y : α} :
    Affects (ss.map reversed) x y ↔ Affects ss y x := by
  have : Uses (ss.map reversed) = Function.swap (Uses ss) := by
    funext x y
    simp only [Uses, Function.swap, List.mem_map, eq_iff_iff]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, h1, h2⟩; exact ⟨s, hs, h2, h1⟩
    · rintro ⟨s, hs, h1, h2⟩; exact ⟨_, ⟨s, hs, rfl⟩, h2, h1⟩
  rw [Affects, this, Relation.transGen_swap]
  rfl

variable {ss : List (Step α)} {a b : α}

theorem mem_between {s : Step α} : s ∈ between ss a b ↔
    s ∈ ss ∧ (s.user = a ∨ Affects ss s.user a) ∧ (s.file = b ∨ Affects ss b s.file) := by
  simp only [between, setOf_eq, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, mem_reach, affects_reversed]

theorem between_subset : between ss a b ⊆ ss := fun _ h => (mem_between.1 h).1

theorem chain_between {r : List (Step α)} (hs : ∀ s ∈ r, s ∈ ss) (hc : Chain r a b) :
    ∀ s ∈ r, s ∈ between ss a b := by
  suffices ∀ u, u = a ∨ Affects ss u a → Chain r u b → ∀ s ∈ r, s ∈ between ss a b from
    this a (.inl rfl) hc
  clear hc
  induction r with
  | nil => simp
  | cons s r ih =>
    intro u hu hc
    have hsm := hs s (by simp)
    have hsu : s.user = a ∨ Affects ss s.user a := hc.head ▸ hu
    cases r with
    | nil => simpa using mem_between.2 ⟨hsm, hsu, .inl hc.2⟩
    | cons t r =>
      have hr := fun v hv => hs v (List.mem_cons_of_mem s hv)
      have hf : Affects ss s.file s.user := .single ⟨s, hsm, rfl, rfl⟩
      refine List.forall_mem_cons.2 ⟨mem_between.2 ⟨hsm, hsu, .inr (hc.2.affects hr)⟩,
        ih hr s.file ?_ hc.2⟩
      exact .inr (hsu.elim (fun h => h ▸ hf) fun h => hf.trans h)

theorem route_between {r : List (Step α)} : IsRoute (between ss a b) a b r ↔ IsRoute ss a b r :=
  ⟨fun h => ⟨fun s hs => between_subset (h.1 s hs), h.2⟩, fun h => ⟨chain_between h.1 h.2.1, h.2⟩⟩

theorem affects_cut_between (ids : List Nat) :
    Affects (cut ids (between ss a b)) b a ↔ Affects (cut ids ss) b a := by
  constructor
  · exact Affects.mono fun s hs =>
      List.mem_filter.2 ⟨between_subset (List.mem_filter.1 hs).1, (List.mem_filter.1 hs).2⟩
  · intro h
    obtain ⟨r, hr, hc, -⟩ := affects_iff_route.1 h
    have := chain_between (fun s hs => (List.mem_filter.1 (hr s hs)).1) hc
    exact hc.affects fun s hs => List.mem_filter.2 ⟨this s hs, (List.mem_filter.1 (hr s hs)).2⟩

theorem affects_between : Affects (between ss a b) b a ↔ Affects ss b a := by
  simpa [cut] using affects_cut_between (ss := ss) (a := a) (b := b) []

/-! ## The length of the way left -/

/-- A route from `u` that goes through no node of `seen` after its start. -/
def Way (ss : List (Step α)) (b : α) (seen : List α) (u : α) (r : List (Step α)) : Prop :=
  IsRoute ss u b r ∧ ∀ s ∈ r.tail, s.user ∉ seen

omit [Hashable α] in
/-- The first step of a way, and the rest of it. -/
theorem way_iff {seen : List α} {u : α} {r : List (Step α)} : Way ss b seen u r ↔
    ∃ s ∈ ss, s.user = u ∧ (s.file = b ∧ r = [s] ∨ s.file ≠ b ∧ s.file ∉ u :: seen ∧
      ∃ q, r = s :: q ∧ Way ss b (u :: seen) s.file q) := by
  have hr : ∀ {seen u r}, Way ss b seen u r ↔ r ∈ routesUpTo ss b (r.length + 1) seen u := by
    simp [mem_routesUpTo, Way]
  rw [hr]
  simp only [routesUpTo, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases hf : s.file = b
  · simp [hf]
  by_cases hu : s.file ∈ u :: seen
  · simp only [hf, hu, ite_true, ite_false]; simp
  · simp only [hf, hu, ite_false, false_and, not_false_eq_true, true_and, false_or, List.mem_map, ne_eq]
    refine exists_congr fun q => ⟨?_, ?_⟩
    · rintro ⟨hq, rfl⟩
      exact ⟨rfl, hr.2 (by
        have := mem_routesUpTo.1 hq
        exact mem_routesUpTo.2 ⟨this.1, by omega, this.2.2⟩)⟩
    · rintro ⟨rfl, hq⟩
      exact ⟨mem_routesUpTo.2 ⟨hq.1, by simp, hq.2⟩, rfl⟩

/-- `d` is the least length of a way. -/
def IsLeft (ss : List (Step α)) (b : α) (seen : List α) (u : α) : Option Nat → Prop
  | none => ∀ r, ¬ Way ss b seen u r
  | some d => (∃ r, Way ss b seen u r ∧ r.length = d) ∧ ∀ r, Way ss b seen u r → d ≤ r.length

/-- What the search asks for: where it stands, and that each node on the way there needs that place. -/
def Behind (ss : List (Step α)) (seen : List α) (u : α) : Prop := u ∉ seen ∧ ∀ v ∈ seen, Affects ss u v

/-- The steps of a cycle all stay. -/
theorem not_affects_self {n : Nat} {ss : List (Step α)} (h : acyclic n ss = true) (y : α) :
    ¬ Affects ss y y := by
  have files : ∀ {r : List (Step α)} {a b : α}, Chain r a b →
      ∀ s ∈ r, s.file = b ∨ s.file ∈ r.map (·.user) := by
    intro r
    induction r with
    | nil => exact fun h => h.elim
    | cons s r ih =>
      intro a b hc
      cases r with
      | nil => simpa using .inl hc.2
      | cons t r =>
        refine List.forall_mem_cons.2 ⟨.inr (by simp [hc.2.head]), fun v hv => ?_⟩
        exact (ih hc.2 v hv).imp_right (List.mem_cons_of_mem _)
  have keep : ∀ {ss : List (Step α)}, Affects ss y y →
      Affects (ss.filter fun s => (ss.map (·.user)).contains s.file) y y := by
    intro ss h
    obtain ⟨r, hr, hc, -⟩ := affects_iff_route.1 h
    refine hc.affects fun s hs => List.mem_filter.2 ⟨hr s hs, List.contains_iff_mem.2 ?_⟩
    have hy : y ∈ r.map (·.user) := by
      cases r with
      | nil => exact hc.elim
      | cons t r => simp [hc.head]
    have : s.file ∈ r.map (·.user) := (files hc s hs).elim (fun h => h ▸ hy) id
    exact List.map_subset _ (fun v hv => hr v hv) this
  have some_step : ∀ {ss : List (Step α)}, Affects ss y y → ss ≠ [] := by
    intro ss h
    obtain ⟨r, hr, hc, -⟩ := affects_iff_route.1 h
    cases r with
    | nil => exact hc.elim
    | cons t r => exact List.ne_nil_of_mem (hr t (by simp))
  induction n generalizing ss with
  | zero => exact fun ha => some_step ha (List.isEmpty_iff.1 h)
  | succ n ih =>
    intro ha
    simp only [acyclic, setOf_eq, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.elim (some_step (keep ha)) fun h => ih h.2 (keep ha)

theorem left_isLeft {seen : List α} {u : α} (h : Behind ss seen u) :
    IsLeft ss b seen u (((left ss b).get seen).get u) := by
  -- A shortest chain is as long as some route.
  have least : ∀ {tt : List (Step α)} {d : Nat}, (u, d) ∈ reach tt b →
      ∃ r, IsRoute tt u b r ∧ r.length = d := fun hd => by
    obtain ⟨⟨r, rfl, hr, hc⟩, hl⟩ := reach_least hd
    obtain ⟨q, hq, hql⟩ := exists_route_le hr hc
    exact ⟨q, hq, Nat.le_antisymm hql (hl q hq.1 hq.2.1)⟩
  unfold left
  split
  · next hac =>
    have hn := not_affects_self hac
    have way : ∀ r, IsRoute ss u b r → Way ss b seen u r := fun r hr =>
      ⟨hr, fun s hs hm => hn u ((h.2 _ hm).trans (affects_of_mem_tail hr.1 hr.2.1 s hs))⟩
    simp only [dict_eq]
    cases hd : (reach ss b).lookup u with
    | none => exact fun r hr => lookup_reach_none.1 hd (hr.1.2.1.affects hr.1.1)
    | some d =>
      have hd := mem_of_lookup hd
      obtain ⟨r, hr, hl⟩ := least hd
      exact ⟨⟨r, way r hr, hl⟩, fun r hr => (reach_least hd).2 r hr.1.1 hr.1.2.1⟩
  · have hsub : ∀ {r}, Way ss b seen u r → ∀ s ∈ r, s ∈ ss.filter (·.user ∉ seen) := by
      intro r hr s hs
      refine List.mem_filter.2 ⟨hr.1.1 s hs, decide_eq_true ?_⟩
      cases r with
      | nil => simp at hs
      | cons t r =>
        rcases List.mem_cons.1 hs with rfl | hs
        · rw [hr.1.2.1.head]; exact h.1
        · exact hr.2 s hs
    simp only [dict_eq]
    cases hd : (reach (ss.filter (·.user ∉ seen)) b).lookup u with
    | none => exact fun r hr => lookup_reach_none.1 hd (hr.1.2.1.affects (hsub hr))
    | some d =>
      have hd := mem_of_lookup hd
      obtain ⟨r, hr, hl⟩ := least hd
      refine ⟨⟨r, ⟨⟨fun s hs => (List.mem_filter.1 (hr.1 s hs)).1, hr.2⟩, fun s hs => ?_⟩, hl⟩,
        fun r hr => (reach_least hd).2 r (hsub hr) hr.1.2.1⟩
      simpa using (List.mem_filter.1 (hr.1 s (List.mem_of_mem_tail hs))).2

end Mitos.Proofs.Modules
