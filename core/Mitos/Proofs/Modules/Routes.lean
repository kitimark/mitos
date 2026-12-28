module

public import Mitos.Proofs.Modules.Ways

@[expose] public section

/-! The search lists each route within the bound once, and knows when it left one out. -/

namespace Mitos.Proofs.Modules

open Mitos.Impl.Modules
open Mitos.Modules (Step Listed Affects Chain IsRoute IsListed AreSole cut routesUpTo mem_routesUpTo
  affects_iff_route)

variable {α : Type} [DecidableEq α]

section
variable {ss : List (Step α)} {b : α}

theorem nodup_routesUpTo (h : ss.Nodup) {n : Nat} {seen : List α} {u : α} :
    (routesUpTo ss b n seen u).Nodup := by
  induction n generalizing seen u with
  | zero => simp [routesUpTo]
  | succ n ih =>
    have hd : ∀ (s : Step α) r, r ∈ (if s.file = b then [[s]] else if s.file ∈ u :: seen then []
        else (routesUpTo ss b n (u :: seen) s.file).map (s :: ·)) → r.head? = some s := by
      intro s r hr
      split at hr
      · simp_all
      · split at hr
        · simp at hr
        · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr; rfl
    refine List.nodup_flatMap.2 ⟨fun s _ => ?_, (h.filter _).imp fun {s t} hne => ?_⟩
    · split
      · simp
      · split
        · simp
        · exact ih.map fun _ _ he => (List.cons.inj he).2
    · exact List.disjoint_left.2 fun r h1 h2 =>
        hne (Option.some.inj ((hd s r h1).symm.trans (hd t r h2)))

/-- What a part of the search adds: the routes `rs`, each after `pre`, unless that makes too many. `more`
says whether that part has a route past the bound. -/
def Adds (limit : Nat) (pre : List (Step α)) (rs : List (List (Step α))) (more : Prop)
    (f g : Found α) : Prop :=
  limit < g.count ∧ limit < f.count + rs.length ∨
    g.count ≤ limit ∧ g.count = f.count + rs.length ∧
      g.routes = (rs.map (pre.reverse ++ ·)).reverse ++ f.routes ∧
      (g.longer = true ↔ f.longer = true ∨ more)

omit [DecidableEq α] in
theorem Adds.trans {limit : Nat} {pre : List (Step α)} {rs qs : List (List (Step α))} {m k : Prop}
    {f g h : Found α} (h1 : Adds limit pre rs m f g) (h2 : Adds limit pre qs k g h) :
    Adds limit pre (rs ++ qs) (m ∨ k) f h := by
  unfold Adds at *
  rw [List.length_append]
  rcases h1 with ⟨h1, h1'⟩ | ⟨-, hc, hr, hl⟩
  · left; omega
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2, hc', hr', hl'⟩
    · left; omega
    · exact .inr ⟨h2, by omega, by simp [hr', hr], by rw [hl', hl, or_assoc]⟩

omit [DecidableEq α] in
theorem Adds.none {limit : Nat} {pre : List (Step α)} {m : Prop} (hm : ¬ m) (f : Found α) :
    Adds limit pre [] m f f :=
  (Nat.lt_or_ge limit f.count).imp (fun h => ⟨h, h⟩) fun h => ⟨h, by simp, by simp, by simp [hm]⟩

omit [DecidableEq α] in
theorem Adds.full {limit : Nat} {pre : List (Step α)} {rs : List (List (Step α))} {m : Prop}
    {f : Found α} (h : limit < f.count) : Adds limit pre rs m f f :=
  .inl ⟨h, Nat.lt_of_lt_of_le h (Nat.le_add_right ..)⟩

omit [DecidableEq α] in
theorem Adds.foldl {limit : Nat} {pre : List (Step α)} {step : Found α → Step α → Found α}
    {rs : Step α → List (List (Step α))} {more : Step α → Prop} {l : List (Step α)}
    (h : ∀ s ∈ l, ∀ f, Adds limit pre (rs s) (more s) f (step f s)) (f : Found α) :
    Adds limit pre (l.flatMap rs) (∃ s ∈ l, more s) f (l.foldl step f) := by
  induction l generalizing f with
  | nil => exact Adds.none (by simp) f
  | cons s l ih =>
    simpa using (h s (by simp) f).trans (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (step f s))

omit [DecidableEq α] in
/-- A part that is one step and then another part. -/
theorem Adds.step {limit : Nat} {pre : List (Step α)} {s : Step α} {rs : List (List (Step α))}
    {m : Prop} {f g : Found α} (h : Adds limit (s :: pre) rs m f g) :
    Adds limit pre (rs.map (s :: ·)) m f g := by
  simpa [Adds, Function.comp_def] using h

omit [DecidableEq α] in
theorem Adds.congr {limit : Nat} {pre : List (Step α)} {rs : List (List (Step α))} {m k : Prop}
    {f g : Found α} (h : Adds limit pre rs m f g) (hk : m ↔ k) : Adds limit pre rs k f g := by
  rwa [Adds, ← hk]

variable [Hashable α]

theorem search_adds {limit n : Nat} {pre : List (Step α)} {seen : List α} {u : α} {f : Found α}
    (hb : Behind ss seen u) (hw : ∃ r, Way ss b seen u r ∧ r.length ≤ n) :
    Adds limit pre (routesUpTo ss b n seen u) (∃ r, Way ss b seen u r ∧ n < r.length) f
      (search (fun k => ss.filter (·.user = k)) b (left ss b).get limit n pre seen u f) := by
  induction n generalizing pre seen u f with
  | zero =>
    obtain ⟨r, hr, hl⟩ := hw
    have : r = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    subst this
    exact hr.1.2.1.elim
  | succ n ih =>
    clear hw
    unfold search routesUpTo
    refine (Adds.foldl (more := fun s => ∃ r, n + 1 < r.length ∧ (s.file = b ∧ r = [s] ∨
      s.file ≠ b ∧ s.file ∉ u :: seen ∧ ∃ q, r = s :: q ∧ Way ss b (u :: seen) s.file q))
      (fun s hs f => ?_) f).congr ?_
    · obtain ⟨hs, hu⟩ := List.mem_filter.1 hs
      have hu : s.user = u := of_decide_eq_true hu
      by_cases h : limit < f.count
      · rw [ite_eq_left h]; exact Adds.full h
      · rw [ite_eq_right h]
        clear h
        by_cases hf : s.file = b
        · rw [ite_eq_left hf, ite_eq_left hf]
          have hm : ¬ ∃ r : List (Step α), n + 1 < r.length ∧ (s.file = b ∧ r = [s] ∨
              s.file ≠ b ∧ s.file ∉ u :: seen ∧ ∃ q, r = s :: q ∧ Way ss b (u :: seen) s.file q) := by
            rintro ⟨r, hl, ⟨-, rfl⟩ | ⟨hn, -⟩⟩
            · simp at hl
            · exact hn hf
          rcases Nat.lt_or_ge limit (f.count + 1) with h | h
          · exact .inl ⟨h, by simpa using h⟩
          · exact .inr ⟨h, by simp, by simp, by simp only [hm, or_false]⟩
        · rw [ite_eq_right hf, ite_eq_right hf]
          by_cases hm : s.file ∈ u :: seen
          · rw [ite_eq_left hm, ite_eq_left hm]
            exact Adds.none (by rintro ⟨r, -, ⟨h, -⟩ | ⟨-, h, -⟩⟩; exacts [hf h, h hm]) f
          · rw [ite_eq_right hm, ite_eq_right hm]
            have hb' : Behind ss (u :: seen) s.file := ⟨hm, fun v hv => by
              have h1 : Affects ss s.file u := .single ⟨s, hs, rfl, hu⟩
              rcases List.mem_cons.1 hv with rfl | hv
              · exact h1
              · exact h1.trans (hb.2 v hv)⟩
            have hl := left_isLeft (b := b) hb'
            split
            · next h0 =>
              rw [h0] at hl
              have : routesUpTo ss b n (u :: seen) s.file = [] :=
                List.eq_nil_iff_forall_not_mem.2 fun r hr =>
                  hl r ⟨(mem_routesUpTo.1 hr).1, (mem_routesUpTo.1 hr).2.2⟩
              rw [this]
              refine Adds.none ?_ f
              rintro ⟨r, -, ⟨h, -⟩ | ⟨-, -, q, -, h⟩⟩
              exacts [hf h, hl q h]
            · next d h0 =>
              rw [h0] at hl
              obtain ⟨⟨r, hr, rfl⟩, hleast⟩ := hl
              split
              · next hd =>
                refine (ih (pre := s :: pre) hb' ⟨r, hr, hd⟩).step.congr ⟨?_, ?_⟩
                · rintro ⟨q, hq, hlq⟩
                  exact ⟨s :: q, Nat.succ_lt_succ hlq, .inr ⟨hf, hm, q, rfl, hq⟩⟩
                · rintro ⟨r, hlr, ⟨h, -⟩ | ⟨-, -, q, rfl, hq⟩⟩
                  · exact absurd h hf
                  · exact ⟨q, hq, Nat.lt_of_succ_lt_succ hlr⟩
              · next hd =>
                have : routesUpTo ss b n (u :: seen) s.file = [] :=
                  List.eq_nil_iff_forall_not_mem.2 fun q hq => by
                    have hq := mem_routesUpTo.1 hq
                    have := hleast q ⟨hq.1, hq.2.2⟩
                    omega
                rw [this]
                rcases Nat.lt_or_ge limit f.count with h | h
                · exact .inl ⟨h, Nat.lt_of_lt_of_le h (Nat.le_add_right ..)⟩
                · refine .inr ⟨h, by simp, by simp, ?_⟩
                  simp only [true_iff]
                  exact .inr ⟨s :: r, by simp only [List.length_cons]; omega,
                    .inr ⟨hf, hm, r, rfl, hr⟩⟩
    · constructor
      · rintro ⟨s, hs, r, hl, hr⟩
        obtain ⟨hs, hu⟩ := List.mem_filter.1 hs
        exact ⟨r, way_iff.2 ⟨s, hs, of_decide_eq_true hu, hr⟩, hl⟩
      · rintro ⟨r, hr, hl⟩
        obtain ⟨s, hs, hu, hr⟩ := way_iff.1 hr
        exact ⟨s, List.mem_filter.2 ⟨hs, decide_eq_true hu⟩, r, hl, hr⟩

omit [DecidableEq α] [Hashable α] in
theorem way_nil {u : α} {r : List (Step α)} : Way ss b [] u r ↔ IsRoute ss u b r := by simp [Way]

theorem listed_exact {a : α} {n limit : Nat} (hnd : ss.Nodup) :
    IsListed ss a b n limit (Mitos.Impl.Modules.listed ss a b n limit) := by
  have hb : Behind ss [] a := ⟨by simp, by simp⟩
  have hl := left_isLeft (b := b) hb
  have few : (∀ r, ¬ (IsRoute ss a b r ∧ r.length ≤ n)) → ¬ ∃ rs : List (List (Step α)), rs.Nodup ∧
      limit < rs.length ∧ ∀ r ∈ rs, IsRoute ss a b r ∧ r.length ≤ n := by
    rintro h ⟨rs, -, h2, h3⟩
    cases rs with
    | nil => simp at h2
    | cons r rs => exact h r (h3 r (by simp))
  unfold Mitos.Impl.Modules.listed
  dsimp only
  split
  · next h0 =>
    rw [h0] at hl
    have hn : ∀ r, ¬ IsRoute ss a b r := fun r hr => hl r (way_nil.2 hr)
    refine ⟨iff_of_false (by simp) (few fun r hr => hn r hr.1), ?_⟩
    rintro l ⟨⟩
    simp [hn]
  · next d h0 =>
    rw [h0] at hl
    obtain ⟨⟨r, hr, rfl⟩, hleast⟩ := hl
    split
    · next hd =>
      have hn : ∀ r, ¬ (IsRoute ss a b r ∧ r.length ≤ n) := fun q hq => by
        have := hleast q (way_nil.2 hq.1); omega
      refine ⟨iff_of_false (by simp) (few hn), ?_⟩
      rintro l ⟨⟩
      exact ⟨by simp, fun q => iff_of_false (by simp) (hn q),
        iff_of_true rfl ⟨r, way_nil.1 hr, hd⟩⟩
    · next hd =>
      have hs := search_adds (limit := limit) (pre := []) (f := {}) hb ⟨r, hr, Nat.le_of_not_lt hd⟩
      have hmem {q : List (Step α)} : q ∈ routesUpTo ss b n [] a ↔ IsRoute ss a b q ∧ q.length ≤ n := by
        simp [mem_routesUpTo]
      have hrs : (routesUpTo ss b n [] a).Nodup := nodup_routesUpTo hnd
      rw [group_eq]
      split
      · next h =>
        rcases hs with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact ⟨iff_of_true rfl ⟨_, hrs, by simpa using h2, fun q hq => hmem.1 hq⟩, by simp⟩
        · exact absurd h (Nat.not_lt.2 h1)
      · next h =>
        rcases hs with ⟨h1, -⟩ | ⟨h1, h2, h3, h4⟩
        · exact absurd h1 h
        · rw [h2] at h1
          simp only [Nat.zero_add] at h1
          refine ⟨iff_of_false (by simp) ?_, ?_⟩
          · rintro ⟨rs, g1, g2, g3⟩
            exact absurd (List.Nodup.subperm g1 fun q hq => hmem.2 (g3 q hq)).length_le (by omega)
          · rintro l ⟨⟩
            have he : (search (fun k => ss.filter (·.user = k)) b (left ss b).get limit n [] [] a
                {}).routes.reverse = routesUpTo ss b n [] a := by rw [h3]; simp
            refine ⟨he ▸ hrs, fun q => he ▸ hmem, h4.trans ?_⟩
            simp [way_nil]

/-! ## The imports that every route needs -/

omit [Hashable α] in
theorem walk_chain {dist : α → Option Nat} {n : Nat} {u : α} {r : List (Step α)}
    (h : walk (fun k => ss.filter (·.user = k)) b dist n u = some r) :
    Chain r u b ∧ ∀ s ∈ r, s ∈ ss := by
  induction n generalizing u r with
  | zero => simp [walk] at h
  | succ n ih =>
    simp only [walk] at h
    split at h
    · next s hs =>
      obtain rfl := Option.some.inj h
      have h1 := List.mem_filter.1 (List.mem_of_find?_eq_some hs)
      exact ⟨⟨of_decide_eq_true h1.2, by simpa using List.find?_some hs⟩, by simpa using h1.1⟩
    · split at h
      · next s hs =>
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
        have h1 := List.mem_filter.1 (List.mem_of_find?_eq_some hs)
        obtain ⟨hc, hm⟩ := ih hq
        cases q with
        | nil => exact hc.elim
        | cons t q => exact ⟨⟨of_decide_eq_true h1.2, hc⟩, List.forall_mem_cons.2 ⟨h1.1, hm⟩⟩
      · simp at h

omit [DecidableEq α] [Hashable α] in
/-- A chain that misses an import is still there without it. -/
theorem affects_cut_of_chain {a : α} {r : List (Step α)} {i : Nat} (hc : Chain r a b)
    (hs : ∀ s ∈ r, s ∈ ss) (hi : i ∉ r.map (·.imp)) : Affects (cut [i] ss) b a :=
  hc.affects fun s h => List.mem_filter.2 ⟨hs s h, by
    simpa using fun he : s.imp = i => hi (he ▸ List.mem_map_of_mem h)⟩

theorem sole_exact {a : α} : AreSole ss a b (Mitos.Impl.Modules.sole ss a b) := by
  unfold Mitos.Impl.Modules.sole
  simp only [dict_eq, group_eq]
  split
  · next h =>
    have := lookup_reach_none.1 (Option.isNone_iff_eq_none.1 h)
    exact ⟨List.nodup_nil, fun i => iff_of_false (by simp) fun hi => this hi.1⟩
  · next h =>
    have ha : Affects ss b a := by
      by_contra hn
      exact h (Option.isNone_iff_eq_none.2 (lookup_reach_none.2 hn))
    refine ⟨(nodup_distinct _).filter _, fun i => ?_⟩
    simp only [needed, List.mem_filter, mem_distinct, Option.isNone_iff_eq_none, lookup_reach_none, ha,
      true_and, and_iff_right_iff_imp]
    intro hn
    by_contra hi
    cases hw : walk (fun k => ss.filter (·.user = k)) b (fun k => (reach ss b).lookup k)
        (reach ss b).length a with
    | some r =>
      rw [hw] at hi
      exact hn (affects_cut_of_chain (walk_chain hw).1 (walk_chain hw).2 hi)
    | none =>
      rw [hw] at hi
      obtain ⟨r, hr, hc, -⟩ := affects_iff_route.1 ha
      exact hn (affects_cut_of_chain hc hr fun h => hi (List.map_subset _ (fun s hs => hr s hs) h))

end

theorem routes_exact : Mitos.Modules.RoutesExact routes := fun _ _ _ ss a b n limit h => by
  have := listed_exact (ss := between ss a b) (a := a) (b := b) (n := n) (limit := limit) (h.filter _)
  simp only [IsListed, route_between] at this
  exact this

theorem routes_between : Mitos.Modules.RoutesBetween routes := fun _ _ _ _ _ _ _ _ =>
  ⟨fun h => h.filter _, fun _ => mem_between⟩

theorem routes_sole : Mitos.Modules.RoutesSole routes := fun _ _ _ ss a b _ _ => by
  have := sole_exact (ss := between ss a b) (a := a) (b := b)
  simp only [AreSole, affects_cut_between, affects_between] at this
  exact this

end Mitos.Proofs.Modules
