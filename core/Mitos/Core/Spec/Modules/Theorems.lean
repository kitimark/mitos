module

public import Mathlib.Data.List.Perm.Subperm
public import Mitos.Core.Spec.Modules.Obligation
public import Mitos.Core.Spec.Rules.LeanImport.Theorems

@[expose] public section

/-!
What follows from the statements of `Mitos.Core.Spec.Modules`, for any programs that meet them. No
program owes these.
-/

namespace Mitos.Modules

open Run (Placed)
open LeanProvider (Loc Context Reason)
open Rules (Scan derivations)
open Rules.LeanImport

section
variable {α : Type} {ss : List (Step α)}

/-! ## Routes and reachability -/

/-- **Withdrawing imports takes away exactly the routes that used one.** A route that is left was there
before, with the same imports. -/
theorem route_cut {a b : α} {ids : List Nat} {r : List (Step α)} :
    IsRoute (cut ids ss) a b r ↔ IsRoute ss a b r ∧ ∀ s ∈ r, s.imp ∉ ids := by
  simp only [IsRoute, cut, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨h, k⟩; exact ⟨⟨fun s hs => (h s hs).1, k⟩, fun s hs => (h s hs).2⟩
  · rintro ⟨⟨h, k⟩, h'⟩; exact ⟨fun s hs => ⟨h s hs, h' s hs⟩, k⟩

/-- Less evidence never adds an affected node. -/
theorem affects_cut {ids : List Nat} {x y : α} (h : Affects (cut ids ss) x y) : Affects ss x y := by
  have step {a b} : Uses (cut ids ss) a b → Uses ss a b :=
    fun ⟨s, hs, k⟩ => ⟨s, (List.mem_filter.1 hs).1, k⟩
  induction h with
  | single h => exact .single (step h)
  | tail _ h ih => exact .tail ih (step h)

theorem Chain.affects {r : List (Step α)} {a b : α} (hs : ∀ s ∈ r, s ∈ ss) (h : Chain r a b) :
    Affects ss b a := by
  induction r generalizing a with
  | nil => exact h.elim
  | cons s r ih =>
    cases r with
    | nil => exact .single ⟨s, hs s (by simp), h.2, h.1⟩
    | cons t r =>
      exact .tail (ih (fun u hu => hs u (by simp [hu])) h.2) ⟨s, hs s (by simp), rfl, h.1⟩

theorem Chain.head {s : Step α} {r : List (Step α)} {a b : α} (h : Chain (s :: r) a b) :
    s.user = a := by
  cases r <;> exact h.1

/-- The end of a chain is a chain from where it starts. -/
theorem Chain.drop {p : List (Step α)} {s : Step α} {r : List (Step α)} {a b : α}
    (h : Chain (p ++ s :: r) a b) : Chain (s :: r) s.user b := by
  induction p generalizing a with
  | nil =>
    have := h.head
    subst this
    exact h
  | cons t p ih =>
    cases p with
    | nil => exact ih h.2
    | cons u p => exact ih h.2

/-- **A node is affected exactly when a route leads from it.** So a list of routes and an impact never
disagree on whether there is a connection. -/
theorem affects_iff_route {a b : α} : Affects ss b a ↔ ∃ r, IsRoute ss a b r := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, hs, hc, _⟩ => hc.affects hs⟩
  have one {s : Step α} (hs : s ∈ ss) (hf : s.file = b) : IsRoute ss s.user b [s] :=
    ⟨by simpa using hs, ⟨rfl, hf⟩, by simp, by simp⟩
  induction h with
  | single h =>
    obtain ⟨s, hs, hf, rfl⟩ := h
    exact ⟨[s], one hs hf⟩
  | @tail c a _ h ih =>
    obtain ⟨s, hs, rfl, rfl⟩ := h
    obtain ⟨r, hr, hc, hn, hb⟩ := ih
    by_cases hu : s.user ∈ r.map (·.user)
    · -- The route comes back to the start, so it is shorter from there.
      obtain ⟨t, ht, he⟩ := List.mem_map.1 hu
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ht
      refine ⟨t :: q, fun u hu => hr u (List.mem_append_right _ hu), he ▸ hc.drop, ?_, fun hm => hb ?_⟩
      · rw [List.map_append] at hn
        exact (List.nodup_append.1 hn).2.1
      · cases p with
        | nil => exact hm
        | cons u p =>
          simp only [List.cons_append, List.tail_cons, List.map_append, List.map_cons] at hm ⊢
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
    · by_cases hf : s.file = b
      · exact ⟨[s], one hs hf⟩
      · obtain ⟨t, q, rfl⟩ : ∃ t q, r = t :: q := by
          cases r with
          | nil => exact hc.elim
          | cons t q => exact ⟨t, q, rfl⟩
        refine ⟨s :: t :: q, ?_, ⟨rfl, hc⟩, List.nodup_cons.2 ⟨hu, hn⟩, fun hm => ?_⟩
        · exact List.forall_mem_cons.2 ⟨hs, hr⟩
        · rcases List.mem_cons.1 hm with he | hm
          · exact hf (hc.head.symm.trans he.symm)
          · exact hb hm

/-- An import is on every route when none is left without it. -/
theorem sole_on_every_route {a b : α} {i : Nat} (h : ¬ Affects (cut [i] ss) b a)
    {r : List (Step α)} (hr : IsRoute ss a b r) : i ∈ r.map (·.imp) := by
  by_contra hi
  refine h (affects_iff_route.2 ⟨r, route_cut.2 ⟨hr, fun s hs hm => hi ?_⟩⟩)
  rw [← List.mem_singleton.1 hm]
  exact List.mem_map_of_mem hs

/-- A set that holds every node one step from `x`, and every node one step from its own members, holds all
that `x` affects. -/
theorem Affects.within {x y : α} (h : Affects ss x y) {P : α → Prop}
    (hP : ∀ s ∈ ss, s.file = x ∨ P s.file → P s.user) : P y := by
  induction h with
  | single h => obtain ⟨s, hs, hf, rfl⟩ := h; exact hP s hs (.inl hf)
  | tail _ h ih => obtain ⟨s, hs, rfl, rfl⟩ := h; exact hP s hs (.inr ih)

/-! ## What decides an impact

`IsImpact` speaks of every chain. `Certified` looks at single steps alone, and a list that passes it is an
impact. -/

/-- The step leads into the answer. -/
def Into (counts : Step α → Prop) (x : α) (l : List (Affected α)) (s : Step α) : Prop :=
  s.file = x ∨ counts s ∧ s.file ∈ l.map (·.node)

instance [DecidableEq α] (counts : Step α → Prop) [DecidablePred counts] (x : α)
    (l : List (Affected α)) : DecidablePred (Into counts x l) := by unfold Into; infer_instance

/-- What each entry owes. Its distance is one more than the least of those that its own steps lead to, and
its supports are those of its steps into the answer. -/
def CertifiedAt (counts : Step α → Prop) (ss : List (Step α)) (x : α) (l : List (Affected α))
    (m : Affected α) : Prop :=
  (∃ s ∈ ss, s.user = m.node ∧ (s.file = x ∧ m.distance = 1 ∨
    ∃ n ∈ l, s.file = n.node ∧ m.distance = n.distance + 1)) ∧
  (∀ s ∈ ss, s.user = m.node → (s.file = x → m.distance ≤ 1) ∧
    ∀ n ∈ l, s.file = n.node → m.distance ≤ n.distance + 1) ∧
  m.supports.Nodup ∧ (∀ i ∈ m.supports, ∃ s ∈ ss, s.imp = i ∧ s.user = m.node ∧ Into counts x l s) ∧
    ∀ s ∈ ss, s.user = m.node → Into counts x l s → s.imp ∈ m.supports

/-- The nodes are closed under one more step, and each entry is right by its own steps. -/
def Certified (counts : Step α → Prop) (ss : List (Step α)) (x : α) (l : List (Affected α)) : Prop :=
  (l.map (·.node)).Nodup ∧ (l.map (·.distance)).Pairwise (· ≤ ·) ∧
    (∀ s ∈ ss, s.file = x ∨ s.file ∈ l.map (·.node) → s.user ∈ l.map (·.node)) ∧
    ∀ m ∈ l, CertifiedAt counts ss x l m

instance [DecidableEq α] (counts : Step α → Prop) [DecidablePred counts] (ss : List (Step α)) (x : α)
    (l : List (Affected α)) (m : Affected α) : Decidable (CertifiedAt counts ss x l m) := by
  unfold CertifiedAt
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

instance [DecidableEq α] (counts : Step α → Prop) [DecidablePred counts] (ss : List (Step α)) (x : α)
    (l : List (Affected α)) : Decidable (Certified counts ss x l) := by
  unfold Certified; infer_instance

theorem Certified.isImpact {counts : Step α → Prop} {x : α} {l : List (Affected α)}
    (h : Certified counts ss x l) : IsImpact counts ss x l := by
  obtain ⟨hn, hd, hc, hm⟩ := h
  have chain : ∀ k, ∀ m ∈ l, m.distance = k →
      ∃ r, r.length = m.distance ∧ (∀ s ∈ r, s ∈ ss) ∧ Chain r m.node x := by
    intro k
    induction k with
    | zero =>
      intro m hml h0
      obtain ⟨⟨s, -, -, ⟨-, h1⟩ | ⟨n, -, -, h1⟩⟩, -⟩ := hm m hml <;> omega
    | succ k ih =>
      intro m hml hk
      obtain ⟨⟨s, hs, hu, ⟨hf, h1⟩ | ⟨n, hnl, hf, h1⟩⟩, -⟩ := hm m hml
      · exact ⟨[s], h1.symm, by simpa using hs, hu, hf⟩
      · obtain ⟨r, hr, hrs, hrc⟩ := ih n hnl (by omega)
        cases r with
        | nil => exact hrc.elim
        | cons t r =>
          exact ⟨s :: t :: r, by simpa [h1] using hr, List.forall_mem_cons.2 ⟨hs, hrs⟩, hu, hf ▸ hrc⟩
  have mem : ∀ y, y ∈ l.map (·.node) ↔ Affects ss x y := by
    refine fun y => ⟨fun hy => ?_, fun hy => hy.within hc⟩
    obtain ⟨m, hml, rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, -, hrs, hrc⟩ := chain _ m hml rfl
    exact hrc.affects hrs
  have least : ∀ r, (∀ s ∈ r, s ∈ ss) → ∀ m ∈ l, Chain r m.node x → m.distance ≤ r.length := by
    intro r
    induction r with
    | nil => exact fun _ _ _ h => h.elim
    | cons s r ih =>
      intro hrs m hml hrc
      have hs := (hm m hml).2.1 s (hrs s (by simp)) hrc.head
      cases r with
      | nil => exact hs.1 hrc.2
      | cons t r =>
        have hrs' : ∀ u ∈ t :: r, u ∈ ss := fun u hu => hrs u (List.mem_cons_of_mem _ hu)
        obtain ⟨n, hnl, hne⟩ := List.mem_map.1 ((mem s.file).2 (hrc.2.affects hrs'))
        exact Nat.le_trans (hs.2 n hnl hne.symm) (Nat.succ_le_succ (ih hrs' n hnl (hne ▸ hrc.2)))
  refine ⟨hn, hd, mem, fun m hml => ⟨chain _ m hml rfl, fun r hr => least r hr m hml, ?_⟩⟩
  obtain ⟨-, -, h1, h2, h3⟩ := hm m hml
  refine ⟨h1, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · simpa only [Into, mem] using h2 i hi
  · rintro ⟨s, hs, rfl, hu, hx⟩
    exact h3 s hs hu (by simpa only [Into, mem] using hx)

/-- The status of a list, against the impact over the confirmed steps alone. -/
theorem statusExact_of {counts : Step α → Prop} {x : α} {l l' : List (Affected α)}
    (h : IsImpact counts (sure ss) x l')
    (hs : ∀ m ∈ l, m.status = .confirmed ↔ m.node ∈ l'.map (·.node)) : StatusExact ss x l :=
  fun m hm => (hs m hm).trans (h.2.2.1 m.node)

/-! ## What decides a list of routes -/

variable [DecidableEq α]

/-- The routes from `u` to `b` of at most `n` steps that go through no file of `seen`. -/
def routesUpTo (ss : List (Step α)) (b : α) : Nat → List α → α → List (List (Step α))
  | 0, _, _ => []
  | n + 1, seen, u => (ss.filter (·.user = u)).flatMap fun s =>
    if s.file = b then [[s]]
    else if s.file ∈ u :: seen then []
    else (routesUpTo ss b n (u :: seen) s.file).map (s :: ·)

theorem mem_routesUpTo {b : α} {n : Nat} {seen : List α} {u : α} {r : List (Step α)} :
    r ∈ routesUpTo ss b n seen u ↔
      IsRoute ss u b r ∧ r.length ≤ n ∧ ∀ s ∈ r.tail, s.user ∉ seen := by
  induction n generalizing seen u r with
  | zero =>
    simp only [routesUpTo, List.not_mem_nil, Nat.le_zero, List.length_eq_zero_iff, false_iff]
    rintro ⟨h, rfl, -⟩
    exact h.2.1
  | succ n ih =>
    simp only [routesUpTo, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨s, ⟨hs, rfl⟩, hr⟩
      split at hr
      · next hf =>
        obtain rfl := List.mem_singleton.1 hr
        exact ⟨⟨by simpa using hs, ⟨rfl, hf⟩, by simp, by simp⟩, by simp, by simp⟩
      · next hf =>
        split at hr
        · simp at hr
        · next hu =>
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
          obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := ih.1 hq
          cases q with
          | nil => exact h2.elim
          | cons t q =>
            have ht := h2.head
            simp only [List.mem_cons, not_or] at hu
            have hq' : ∀ v ∈ t :: q, v.user ≠ s.user ∧ v.user ∉ seen := by
              refine List.forall_mem_cons.2 ⟨ht ▸ hu, fun v hv => ?_⟩
              simpa using h6 v hv
            refine ⟨⟨List.forall_mem_cons.2 ⟨hs, h1⟩, ⟨rfl, h2⟩, List.nodup_cons.2 ⟨?_, h3⟩, ?_⟩,
              by simpa using h5, fun v hv => (hq' v hv).2⟩
            · intro hm
              obtain ⟨v, hv, he⟩ := List.mem_map.1 hm
              exact (hq' v hv).1 he
            · intro hm
              rcases List.mem_cons.1 hm with he | hm
              · exact hf (ht.symm.trans he.symm)
              · exact h4 hm
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
      cases r with
      | nil => exact h2.elim
      | cons s q =>
        obtain rfl := h2.head
        refine ⟨s, ⟨h1 s (by simp), rfl⟩, ?_⟩
        cases q with
        | nil => simp [show s.file = b from h2.2]
        | cons t q =>
          have ht := h2.2.head
          have hf : s.file ≠ b := fun he => h4 (by simp [ht, he])
          have hn := List.nodup_cons.1 h3
          have hu : s.file ∉ s.user :: seen := by
            simp only [List.mem_cons, not_or]
            exact ⟨fun he => hn.1 (by simp [ht, he]), ht ▸ h6 t (by simp)⟩
          simp only [hf, hu, ite_false, List.mem_map, List.cons.injEq, true_and, exists_eq_right]
          refine ih.2 ⟨⟨fun v hv => h1 v (by simp [List.mem_cons.1 hv]), h2.2, hn.2, fun hm => ?_⟩,
            by simpa using h5, fun v hv => ?_⟩
          · exact h4 (List.mem_cons_of_mem _ hm)
          · simp only [List.mem_cons, not_or]
            refine ⟨fun he => hn.1 ?_, h6 v (List.mem_cons_of_mem _ hv)⟩
            exact List.mem_map.2 ⟨v, List.mem_cons_of_mem _ hv, he⟩

/-- Every route from `a` to `b`. A route takes no more than one step from each file. -/
def allRoutes (ss : List (Step α)) (a b : α) : List (List (Step α)) :=
  routesUpTo ss b ss.length [] a

theorem mem_allRoutes {a b : α} {r : List (Step α)} : r ∈ allRoutes ss a b ↔ IsRoute ss a b r := by
  refine mem_routesUpTo.trans ⟨fun h => h.1, fun h => ⟨h, ?_, by simp⟩⟩
  have hs : r.map (·.user) ⊆ ss.map (·.user) := List.map_subset _ h.1
  simpa using (List.Nodup.subperm h.2.2.1 hs).length_le

instance (ss : List (Step α)) (x y : α) : Decidable (Affects ss x y) :=
  decidable_of_iff (allRoutes ss y x ≠ []) (by
    rw [affects_iff_route]
    exact ⟨fun h => (List.exists_mem_of_ne_nil _ h).imp fun _ => mem_allRoutes.1,
      fun ⟨_, hr⟩ => List.ne_nil_of_mem (mem_allRoutes.2 hr)⟩)

/-- **There is a right list for every question**, and this is it. It is the reference and no program, since
it first finds every route. -/
def listed (ss : List (Step α)) (a b : α) (n limit : Nat) : Option (Listed α) :=
  let all := (allRoutes ss a b).dedup
  let short := all.filter (·.length ≤ n)
  if limit < short.length then none else some ⟨short, all.any (n < ·.length)⟩

theorem isListed_listed {a b : α} {n limit : Nat} :
    IsListed ss a b n limit (listed ss a b n limit) := by
  have hmem {r : List (Step α)} : r ∈ ((allRoutes ss a b).dedup.filter (·.length ≤ n)) ↔
      IsRoute ss a b r ∧ r.length ≤ n := by simp [mem_allRoutes]
  have hnd := (List.nodup_dedup (allRoutes ss a b)).filter (·.length ≤ n)
  unfold listed
  dsimp only
  split
  · next h => exact ⟨⟨fun _ => ⟨_, hnd, h, fun r hr => hmem.1 hr⟩, fun _ => rfl⟩, by simp⟩
  · next h =>
    refine ⟨⟨fun he => by simp at he, fun ⟨rs, h1, h2, h3⟩ => ?_⟩, ?_⟩
    · exact absurd (List.Nodup.subperm h1 fun r hr => hmem.2 (h3 r hr)).length_le (by omega)
    · rintro l ⟨⟩
      exact ⟨hnd, fun r => hmem, by simp [mem_allRoutes]⟩

/-- The imports without which no route is left, by trying each. -/
def sole (ss : List (Step α)) (a b : α) : List Nat :=
  (ss.map (·.imp)).dedup.filter fun i => Affects ss b a ∧ ¬ Affects (cut [i] ss) b a

theorem areSole_sole {a b : α} : AreSole ss a b (sole ss a b) := by
  refine ⟨(List.nodup_dedup _).filter _, fun i => ?_⟩
  simp only [sole, List.mem_filter, List.mem_dedup, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨h, hn⟩
  by_contra hi
  refine hn ?_
  rwa [cut, List.filter_eq_self.2 fun s hs => ?_]
  have : s.imp ≠ i := fun he => hi (he ▸ List.mem_map_of_mem hs)
  simp [this]

end

/-! ## Steps -/

private theorem fromToolchain_of_mem {c : Context} {m : LeanProvider.Module}
    (h : .toolchain ∈ c.reasons m) : LeanProvider.fromToolchain m = true := by
  by_contra hn
  unfold LeanProvider.Context.reasons at h
  simp only [hn] at h
  split at h
  · simp at h
  · cases c.complete <;> simp at h <;> split at h <;> simp at h <;> split at h <;> simp at h

private theorem status_eq {a b : Status} {P : Prop} (ha : a = .confirmed ↔ P)
    (hb : b = .confirmed ↔ P) : a = b := by
  cases a <;> cases b <;> simp_all

section
variable {F : Stepper} (hF : StepsExact F) {cs : List Context} (h : Valid cs) {S : Scan}
  (wf : S.WellFormed) {c : Context} (hc : c ∈ cs)
include hF h wf hc

/-- **The steps are the witnesses of the provider rule.** Each import of a file that the context builds
gives a step to each known file that a library maps its module to, and no other. A step is confirmed
exactly when the rule calls the provider unique and no AI reported the import. -/
theorem mem_steps_iff (hr : Reported cs S) {i : Nat} {u f : Loc} {st : Status} {k : Rules.Key} :
    (∃ s ∈ F cs S c, s.imp = i ∧ s.user = u ∧ s.file = f ∧ s.status = st ∧ k ∈ s.via.map (·.key)) ↔
      ∃ p ∈ S.placed, p.id = i ∧ fileOf p = u ∧ isImport p = true ∧ c.builds u = true ∧
        ∃ m, moduleOf p = some m ∧
          (∃ t, (t, f) ∈ c.witnesses m ∧ k = ⟨"lean.import", [c.name, t.package, t.name], [p.id]⟩) ∧
          (st = .confirmed ↔ p.origin.isAI = false ∧ (c.answer m).unique = true) := by
  obtain ⟨-, hof, hall⟩ := hF cs S c h wf hc
  -- A status that agrees with the rules agrees with the provider rule.
  have conf {p : Placed} (ha : (table cs).asks (.provider c.name) p = true) {m : LeanProvider.Module}
      (hm : moduleOf p = some m)
      (hd : derivations (table cs) S.placed (.provider c.name) p ≠ []) :
      Rules.Supported (table cs) S (.provider c.name) p ↔ (c.answer m).unique = true := by
    have := supported_iff h hr hc ha
    simpa [hd, hm] using this
  constructor
  · rintro ⟨s, hs, rfl, rfl, rfl, rfl, hk⟩
    obtain ⟨p, hp, hi, hu, hf, -, -, hkeys, -, hst⟩ := hof s hs
    obtain ⟨d, hd, hdk⟩ := List.mem_map.1 ((hkeys k).1 hk)
    obtain ⟨hd, hdv⟩ := List.mem_filter.1 hd
    rw [decide_eq_true_eq] at hdv
    have ha := (Rules.mem_derivations.1 hd).1
    obtain ⟨m, t, g, hm, hw, hk', hv⟩ := (witness_iff h hc ha).1 ⟨d, hd, hdk, hdv⟩
    have hg := (LeanProvider.Context.mem_witnesses.1 hw).2.2.1
    obtain rfl := fileValue_inj (h.files c hc _ hf) (h.files c hc _ hg) hv
    obtain ⟨hi', hb⟩ := (asks_iff h hc).1 ha
    exact ⟨p, hp, hi.symm, hu.symm, hi', hu ▸ hb, m, hm, ⟨t, hw, hk'⟩,
      hst.trans (and_congr_right' (conf ha hm (List.ne_nil_of_mem hd)))⟩
  · rintro ⟨p, hp, rfl, rfl, hi, hb, m, hm, ⟨t, hw, hk⟩, hst⟩
    have ha := (asks_iff h hc).2 ⟨hi, hb⟩
    obtain ⟨d, hd, hdk, hdv⟩ := (witness_iff (ps := S.placed) h hc ha).2 ⟨m, t, f, hm, hw, hk, rfl⟩
    obtain ⟨s, hs, hsi, hsv⟩ := hall p hp d hd
    obtain ⟨p', hp', hi', hu, hf, -, -, hkeys, -, hst'⟩ := hof s hs
    obtain rfl : p' = p := List.inj_on_of_nodup_map wf hp' hp (hi'.symm.trans hsi)
    have hg := (LeanProvider.Context.mem_witnesses.1 hw).2.2.1
    refine ⟨s, hs, hsi, hu, fileValue_inj (h.files c hc _ hf) (h.files c hc _ hg) (hsv.trans hdv),
      status_eq (hst'.trans (and_congr_right' (conf ha hm (List.ne_nil_of_mem hd)))) hst, ?_⟩
    exact (hkeys k).2 (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by simp [hsv]⟩, hdk⟩)

/-- Both files of a step are files that the context builds. So a file that is not `known` affects
nothing, and nothing is known to affect it. -/
theorem step_known (hr : Reported cs S) {s : Step Loc} (hs : s ∈ F cs S c) :
    known c s.user = true ∧ known c s.file = true := by
  obtain ⟨p, -, -, -, -, hv, -⟩ := (hF cs S c h wf hc).2.1 s hs
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hv
  obtain ⟨-, -, -, -, -, hb, m, -, ⟨t, hw, -⟩, -⟩ :=
    (mem_steps_iff hF h wf hc hr).1 ⟨s, hs, rfl, rfl, rfl, rfl, List.mem_map_of_mem ha⟩
  exact ⟨hb, LeanProvider.Context.builds_iff.2
    ⟨t, m, LeanProvider.Context.mem_providers_of_mem_witnesses hw⟩⟩

/-- **Without some imports, the steps are those of the other imports**, with the same files, keys and
status. With `route_cut` and `affects_cut`, no route and no affected file is new. -/
theorem steps_withdraw (hr : Reported cs S) {del : List Nat} {i : Nat} {u f : Loc} {st : Status}
    {k : Rules.Key} :
    (∃ s ∈ F cs (S.withdraw del) c,
        s.imp = i ∧ s.user = u ∧ s.file = f ∧ s.status = st ∧ k ∈ s.via.map (·.key)) ↔
      (∃ s ∈ F cs S c, s.imp = i ∧ s.user = u ∧ s.file = f ∧ s.status = st ∧ k ∈ s.via.map (·.key)) ∧
        i ∉ del := by
  have wf' : (S.withdraw del).WellFormed := wf.sublist (List.filter_sublist.map _)
  rw [mem_steps_iff hF h wf hc hr, mem_steps_iff hF h wf' hc hr]
  simp only [Scan.withdraw, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨p, ⟨hp, hn⟩, rfl, hx⟩; exact ⟨⟨p, hp, rfl, hx⟩, hn⟩
  · rintro ⟨⟨p, hp, rfl, hx⟩, hn⟩; exact ⟨p, ⟨hp, hn⟩, rfl, hx⟩

/-- **When an answer has no gap, no import of the context was left out.** The context is closed, every
file that it builds had its header read, every Lean file with a path is in some context, no path is
missing, and each import has a step or names a module that can come with Lean. -/
theorem covered {files : List Loc} (hg : gapsOf cs S files c = []) :
    c.closed = true ∧ (∀ f ∈ c.files, known c f = true → headerRead S f = true) ∧
      (∀ f ∈ files, ∃ c' ∈ cs, c'.builds f = true) ∧ (∀ k ∈ S.skipped, k.path.isSome = true) ∧
      ∀ p ∈ S.placed, isImport p = true → known c (fileOf p) = true →
        (∃ s ∈ F cs S c, s.imp = p.id) ∨
          ∃ m, moduleOf p = some m ∧ LeanProvider.fromToolchain m = true := by
  simp only [gapsOf, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', not_and,
    Bool.not_eq_false, bne_iff_ne, ne_eq, not_not, List.any_eq_true] at hg
  obtain ⟨⟨⟨⟨ho, hu⟩, hi⟩, hf⟩, hn⟩ := hg
  refine ⟨openings_eq_nil_iff.1 ho, hu, hf, by simpa [Option.isSome_iff_ne_none] using hn, fun p hp hip hk => ?_⟩
  have ha := (asks_iff h hc).2 ⟨hip, hk⟩
  by_cases hd : derivations (table cs) S.placed (.provider c.name) p = []
  · right
    obtain ⟨hm, hn⟩ := reasons_iff (ps := S.placed) h hc ha
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (hn hd)
    obtain rfl := hi p ⟨hp, hip, hk⟩ r hr
    cases hp' : moduleOf p with
    | none => simp [reasons, hp'] at hr
    | some m => exact ⟨m, rfl, fromToolchain_of_mem (hm m hp' ▸ hr)⟩
  · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hd
    obtain ⟨s, hs, he, -⟩ := (hF cs S c h wf hc).2.2 p hp d hd
    exact .inl ⟨s, hs, he⟩

end

end Mitos.Modules
