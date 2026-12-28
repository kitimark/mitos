module

public import Batteries.Data.List.Pairwise
public import Mitos.Core.Respond.Unique
public import Mitos.Impl.Respond.Sort
public import Std.Data.TreeSet.Lemmas

@[expose] public section

/-! `sortBy` keeps the members and puts them in order, and `group` splits the derivations by value. -/

namespace Mitos.Proofs.Respond

open Mitos.Impl.Respond
open Mitos.Query (Increasing Key.order Gap.order Reason.order Excluded.order)
open Mitos.Rules (Value Derivation)

/-! ## `sortBy` -/

section
variable {α : Type} {o : α → α → Ordering}

theorem sortBy_spec [Std.TransCmp o] (l : List α) :
    Increasing o (sortBy o l) ∧ (∀ x ∈ sortBy o l, x ∈ l) ∧
      ∀ x ∈ l, ∃ y ∈ sortBy o l, o x y = .eq := by
  let _ : BEq α := ⟨fun a b => o a b == .eq⟩
  have beq {a b : α} : o a b = .eq ↔ (a == b) = true := beq_iff_eq.symm
  have _ : Std.LawfulBEqCmp o := ⟨beq⟩
  have all : ∀ (l : List α) (t : Std.TreeSet α o),
      (∀ x ∈ (l.foldl (·.insert ·) t).toList, x ∈ t.toList ∨ x ∈ l) ∧
        ∀ x, x ∈ t.toList ∨ x ∈ l → ∃ y ∈ (l.foldl (·.insert ·) t).toList, o x y = .eq := by
    intro l
    induction l with
    | nil => exact fun t => ⟨by simp, fun x hx => ⟨x, by simpa using hx, Std.ReflCmp.compare_self⟩⟩
    | cons a l ih =>
      intro t
      obtain ⟨h1, h2⟩ := ih (t.insert a)
      have hp := t.toList_insert_perm (k := a)
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases h1 x hx with hx | hx
        · have := hp.mem_iff.1 hx
          split at this
          · exact .inl this
          · simp only [List.mem_cons] at this ⊢
            exact this.elim (.inr ∘ .inl) .inl
        · exact .inr (List.mem_cons_of_mem _ hx)
      · have old {x} (hx : x ∈ t.toList) : x ∈ (t.insert a).toList := by
          refine hp.mem_iff.2 ?_
          split
          · exact hx
          · exact List.mem_cons_of_mem _ hx
        rcases hx with hx | hx
        · exact h2 x (.inl (old hx))
        rcases List.mem_cons.1 hx with rfl | hx
        · by_cases hm : x ∈ t
          · obtain ⟨y, hy, he⟩ := List.contains_iff_exists_mem_beq.1
              (Std.TreeSet.contains_toList.trans (Std.TreeSet.mem_iff_contains.1 hm))
            obtain ⟨z, hz, hyz⟩ := h2 y (.inl (old hy))
            exact ⟨z, hz, Std.TransCmp.eq_trans (beq.2 he) hyz⟩
          · refine h2 x (.inl (hp.mem_iff.2 ?_))
            rw [ite_eq_right (by simpa using hm)]
            exact List.mem_cons_self
        · exact h2 x (.inr hx)
  obtain ⟨h1, h2⟩ := all l ∅
  exact ⟨Std.TreeSet.ordered_toList, fun x hx => (h1 x hx).resolve_left List.not_mem_nil,
    fun x hx => h2 x (.inr hx)⟩

theorem sortBy_increasing [Std.TransCmp o] (l : List α) : Increasing o (sortBy o l) :=
  (sortBy_spec l).1

/-- Nothing is lost when `o` tells the members apart. -/
theorem mem_sortBy [Std.TransCmp o] {l : List α} (inj : ∀ a ∈ l, ∀ b ∈ l, o a b = .eq → a = b)
    {x : α} : x ∈ sortBy o l ↔ x ∈ l := by
  obtain ⟨-, h2, h3⟩ := sortBy_spec (o := o) l
  refine ⟨h2 x, fun h => ?_⟩
  obtain ⟨y, hy, he⟩ := h3 x h
  exact inj x h y (h2 y hy) he ▸ hy

end

/-! ## The orders of a result -/

instance : Std.TransCmp Key.order :=
  inferInstanceAs (Std.TransCmp (compareLex (compareOn Rules.Key.support)
    (compareLex (compareOn Rules.Key.rule) (compareOn Rules.Key.param))))

instance : Std.TransCmp Excluded.order :=
  inferInstanceAs (Std.TransCmp (compareOn Query.Excluded.extractor))

/-- What `Gap.order` compares, one after the other. -/
def gapRank : Query.Gap → Nat × List String × Nat
  | .file r p e o w => (0, [r, p] ++ e.toList, 7 * w.index + Query.roleIndex o)
  | .form i => (1, [], i)
  | .question t e w => (2, w :: e.toList, t.index)
  | .unnamed _ => (3, [], 0)

def reasonRank : Query.Reason → Nat × List String × List Nat × List String
  | .noRule => (0, [], [], [])
  | .noEnvironment _ => (1, [], [], [])
  | .unknownEnvironment _ => (2, [], [], [])
  | .stopped r p s ws => (3, r :: p, s, ws)
  | .unlinked s ws => (4, [], s, ws)
  | .restsOn t _ => (5, [], [t.index], [])

theorem gap_order : Gap.order = compareLex (compareOn (gapRank · |>.1))
    (compareLex (compareOn (gapRank · |>.2.1)) (compareOn (gapRank · |>.2.2))) := by
  funext a b; cases a <;> cases b <;> rfl

theorem reason_order : Reason.order = compareLex (compareOn (reasonRank · |>.1))
    (compareLex (compareOn (reasonRank · |>.2.1))
      (compareLex (compareOn (reasonRank · |>.2.2.1)) (compareOn (reasonRank · |>.2.2.2)))) := by
  funext a b; cases a <;> cases b <;> rfl

instance : Std.TransCmp Gap.order := by rw [gap_order]; infer_instance
instance : Std.TransCmp Reason.order := by rw [reason_order]; infer_instance

theorem key_order_eq {a b : Rules.Key} (h : Key.order a b = .eq) : a = b := by
  simp only [Key.order, Ordering.then_eq_eq, Std.compare_eq_iff_eq] at h
  cases a; cases b; simp_all

theorem gap_order_eq {a b : Query.Gap} (h : Gap.order a b = .eq) : gapRank a = gapRank b := by
  simp only [gap_order, compareLex, compareOn, Ordering.then_eq_eq, Std.compare_eq_iff_eq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem reason_order_eq {a b : Query.Reason} (h : Reason.order a b = .eq) :
    reasonRank a = reasonRank b := by
  simp only [reason_order, compareLex, compareOn, Ordering.then_eq_eq,
    Std.compare_eq_iff_eq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

theorem fileGap_index_inj {a b : Query.FileGap} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem roleIndex_lt (o : Option Role) : Query.roleIndex o < 7 := by
  rcases o with _ | _ | _ <;> decide

theorem roleIndex_inj {a b : Option Role} (h : Query.roleIndex a = Query.roleIndex b) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b <;> (try cases a) <;> (try cases b) <;>
    first | rfl | cases h

/-- The last number of a file's rank gives both parts back. -/
theorem fileRank_inj {w w' : Query.FileGap} {o o' : Option Role}
    (h : 7 * w.index + Query.roleIndex o = 7 * w'.index + Query.roleIndex o') : w = w' ∧ o = o' := by
  have := roleIndex_lt o
  have := roleIndex_lt o'
  exact ⟨fileGap_index_inj (by omega), roleIndex_inj (by omega)⟩

theorem topic_index_inj {a b : Query.Topic} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-! ## `group` -/

/-- The groups, for derivations in some order `R`: each holds all the derivations of its value, in
that order, and the first ones of the groups are in it too. -/
structure Grouped (R : Derivation → Derivation → Prop) (ds : List Derivation)
    (gs : List (Value × List Derivation)) : Prop where
  whole : ∀ g ∈ gs, g.2 = ds.filter (·.value == g.1) ∧ g.2 ≠ []
  every : ∀ d ∈ ds, ∃ g ∈ gs, g.1 = d.value
  nodup : (gs.map (·.1)).Nodup
  heads : gs.Pairwise fun g h => ∀ a ∈ g.2.head?, ∀ b ∈ h.2.head?, R a b

theorem group_spec {R : Derivation → Derivation → Prop} {ds : List Derivation} (h : ds.Pairwise R) :
    Grouped R ds (group ds) := by
  induction ds with
  | nil => exact ⟨by simp [group], by simp, by simp [group], by simp [group]⟩
  | cons d ds ih =>
    obtain ⟨hd, h⟩ := List.pairwise_cons.1 h
    obtain ⟨w, e, n, p⟩ := ih h
    have hg : group (d :: ds) = (d.value, d :: ((group ds).filter (·.1 == d.value)).flatMap (·.2)) ::
      (group ds).filter (·.1 != d.value) := rfl
    have same : ((group ds).filter (·.1 == d.value)).flatMap (·.2) =
        ds.filter (·.value == d.value) := by
      revert w e n
      generalize group ds = gs
      intro w e n
      by_cases hv : ∃ g ∈ gs, g.1 = d.value
      · obtain ⟨g, hg, hv⟩ := hv
        have : gs.filter (·.1 == d.value) = [g] := by
          clear w e p ih
          induction gs with
          | nil => cases hg
          | cons x gs ih =>
            obtain ⟨hx, n⟩ := List.nodup_cons.1 n
            rcases List.mem_cons.1 hg with rfl | hg
            · have : gs.filter (·.1 == d.value) = [] := List.filter_eq_nil_iff.2 fun y hy hc =>
                hx (List.mem_map.2 ⟨y, hy, (by simpa using hc : y.1 = d.value).trans hv.symm⟩)
              simp [hv, this]
            · have : x.1 ≠ d.value := fun hc => hx (List.mem_map.2 ⟨g, hg, hv.trans hc.symm⟩)
              simp [this, ih n hg]
        rw [this]; simp [(w g hg).1, hv]
      · have h1 : gs.filter (·.1 == d.value) = [] := List.filter_eq_nil_iff.2 fun y hy hc =>
          hv ⟨y, hy, by simpa using hc⟩
        rw [h1]
        refine (List.filter_eq_nil_iff.2 fun y hy hc => ?_).symm
        obtain ⟨g, hg, he⟩ := e y hy
        exact hv ⟨g, hg, he.trans (by simpa using hc)⟩
    rw [hg, same]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · simp
      · obtain ⟨hg, hne⟩ := List.mem_filter.1 hg
        have : d.value ≠ g.1 := fun hc => by simp [hc] at hne
        simpa [this] using w g hg
    · intro x hx
      by_cases hc : x.value = d.value
      · exact ⟨_, List.mem_cons_self, hc.symm⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd rfl hc
        · obtain ⟨g, hg, he⟩ := e x hx
          exact ⟨g, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hg, by simp [he, hc]⟩), he⟩
    · refine List.nodup_cons.2 ⟨?_, (List.filter_sublist.map _).nodup n⟩
      simp
    · refine List.pairwise_cons.2 ⟨fun g hg a ha b hb => ?_, p.sublist List.filter_sublist⟩
      cases ha
      have := (w g (List.mem_filter.1 hg).1).1
      exact hd b (List.mem_of_mem_filter (this ▸ List.mem_of_mem_head? hb))

end Mitos.Proofs.Respond
