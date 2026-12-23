module

public import Batteries.Data.List.Pairwise
public import Mitos.Impl.Rules.Resolve
public import Mitos.Proofs.Rules.Plain

@[expose] public section

/-! The resolver that runs gives the lists that the spec's definitions give, in the same order, for any
table and any scan. -/

namespace Mitos.Proofs.Rules

open Mitos.Rules Mitos.Impl.Rules
open Run (Placed)

/-! ## Lookups -/

theorem bucket_getD {κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] [LawfulHashable κ]
    (key : Placed → Option κ) (ps : List Placed) (k : κ) :
    (bucket key ps).getD k [] = ps.filter fun p => key p == some k := by
  induction ps with
  | nil => simp [bucket]
  | cons p ps ih =>
    simp only [bucket, List.foldr_cons] at ih ⊢
    cases h : key p with
    | none => simpa [h] using ih
    | some k' =>
      by_cases hk : k' = k
      · subst hk; simp [h, ih]
      · simp [h, hk, ih, Std.HashMap.getD_insert]

theorem next_eq (ps : List Placed) (st : Rules.Step) (c : List Placed) :
    (index ps).next st c = ps.filter (st.takes c) := by
  have sub : ∀ q : Placed → Bool, (∀ p, st.takes c p = true → q p = true) →
      (ps.filter q).filter (st.takes c) = ps.filter (st.takes c) := fun q h => by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    cases ht : st.takes c p with
    | false => simp
    | true => simp [h p ht]
  unfold Index.next index
  dsimp only
  split
  · rename_i t f ht hj
    split
    · rename_i i hi
      rw [bucket_getD]
      refine sub _ fun p hp => ?_
      simp only [Rules.Step.takes, Rules.Step.joins, hj, hi, ht, Bool.and_eq_true] at hp
      obtain ⟨⟨⟨⟨hg, h1⟩, -⟩, h2⟩, -⟩ := hp
      simp_all [identKey]
    · rename_i hi
      refine (List.filter_eq_nil_iff.2 fun p _ hp => ?_).symm
      simp [Rules.Step.takes, Rules.Step.joins, hj, hi] at hp
  · rename_i t ht hj
    rw [bucket_getD]
    refine sub _ fun p hp => ?_
    simp only [Rules.Step.takes, ht, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨hg, h1⟩, -⟩, -⟩, -⟩ := hp
    simp_all [typeKey]
  · rfl

/-! ## Chains -/

theorem extend_eq (ps : List Placed) (steps : List Rules.Step) (c : List Placed) :
    (index ps).extend steps c = Mitos.Rules.extend ps steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih => simp only [Index.extend, Mitos.Rules.extend, next_eq, ih]

theorem chainsAt_eq (ps : List Placed) (steps : List Rules.Step) (s : Placed) :
    (index ps).chainsAt steps s = Mitos.Rules.chainsAt ps steps s := by
  cases steps <;> simp only [Index.chainsAt, Mitos.Rules.chainsAt, extend_eq]

theorem stuck_eq (ps : List Placed) (steps : List Rules.Step) (c : List Placed) :
    (index ps).stuck steps c = Mitos.Rules.stuck ps steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [Index.stuck, Mitos.Rules.stuck, next_eq, ih]
    cases ps.filter (st.takes c) <;> rfl

theorem stuckAt_eq (ps : List Placed) (steps : List Rules.Step) (s : Placed) :
    (index ps).stuckAt steps s = Mitos.Rules.stuckAt ps steps s := by
  cases steps <;> simp only [Index.stuckAt, Mitos.Rules.stuckAt, stuck_eq]

/-! ## Gaps -/

/-- The gap with every observation of its id. -/
def hold (ps : List Placed) (g : Gap) : Held :=
  (g, match g with | .form i => ps.filter (·.id == i) | _ => [])

theorem held_eq (S : Scan) : held S = S.gaps.map (hold S.placed) := by
  refine List.map_congr_left fun g _ => ?_
  cases g <;> simp [hold, bucket_getD]

theorem stands_eq (ps : List Placed) (st : Rules.Step) (c : List Placed) (g : Gap) :
    stands st c (hold ps g) = g.stands ps st c := by
  cases g <;> simp [stands, hold, Gap.stands, List.any_filter]

/-- A gap that stands for a step was not left out before its chain was known. -/
theorem could_of_stands {st : Rules.Step} {c : List Placed} {h : Held}
    (hs : stands st c h = true) : could st h = true := by
  obtain ⟨g, ps⟩ := h
  cases g with
  | form i =>
    simp only [stands, could, List.any_eq_true, Rules.Step.gapped, Bool.and_eq_true] at hs ⊢
    obtain ⟨p, hp, h, -⟩ := hs
    exact ⟨p, hp, h⟩
  | file k =>
    simp only [stands, could, Rules.Step.skipped, List.any_append, Bool.or_eq_true,
      Bool.and_eq_true] at hs ⊢
    exact hs.imp_right (·.1)
  | question b => exact hs

theorem reaches_eq (ps : List Placed) (g : Gap) (steps : List Rules.Step) (c : List Placed) :
    (index ps).reaches (hold ps g) steps c = Mitos.Rules.reaches ps g steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [Index.reaches, Mitos.Rules.reaches, next_eq, ih, stands_eq]

theorem reachesAt_eq (ps : List Placed) (g : Gap) (steps : List Rules.Step) (s : Placed) :
    (index ps).reachesAt (hold ps g) steps s = Mitos.Rules.reachesAt ps g steps s := by
  cases steps <;> simp only [Index.reachesAt, Mitos.Rules.reachesAt, reaches_eq]

theorem could_of_reaches {ps : List Placed} {h : Held} {steps : List Rules.Step} {c : List Placed}
    (hr : (index ps).reaches h steps c = true) : steps.any (could · h) = true := by
  induction steps generalizing c with
  | nil => simp [Index.reaches] at hr
  | cons st rest ih =>
    simp only [Index.reaches, Bool.or_eq_true, List.any_eq_true] at hr
    simp only [List.any_cons, Bool.or_eq_true]
    exact hr.imp could_of_stands fun ⟨_, _, h⟩ => ih h

theorem could_of_reachesAt {ps : List Placed} {h : Held} {steps : List Rules.Step} {s : Placed}
    (hr : (index ps).reachesAt h steps s = true) : steps.tail.any (could · h) = true := by
  cases steps with
  | nil => simp [Index.reachesAt] at hr
  | cons st rest =>
    simp only [Index.reachesAt, Bool.and_eq_true] at hr
    exact could_of_reaches hr.2

/-! ## The question's parts -/

variable (T : Table) (S : Scan) (q : Question) (s : Placed)

theorem known_ix : (known S).ix = index S.placed := rfl

theorem known_noAI : (known S).noAI = index (S.placed.filter (!·.origin.isAI)) := by
  simp only [known]
  split
  · rfl
  · rename_i h
    rw [List.filter_eq_self.2]
    simpa using h

theorem asked_derivations : (asked T (known S) q).derivations (known S) s =
    Rules.derivations T S.placed q s := by
  simp only [Asked.derivations, asked, known_ix, chainsAt_eq, Rules.derivations]

theorem asked_stops : (asked T (known S) q).stops (known S) s = stopsAt T S.placed q s := by
  simp only [Asked.stops, asked, known_ix, stuckAt_eq, stopsAt]

theorem asked_unlinked : (asked T (known S) q).unlinked (known S) s =
    unlinkedAt T S.placed q s := by
  simp only [Asked.unlinked, asked, known_ix, known_noAI, unlinkedBy, chainsAt_eq, extend_eq,
    stuck_eq, unlinkedAt, Debt.unlinked]

theorem dedup_filter {α : Type} [DecidableEq α] (k : α → Bool) (l : List α) :
    (l.filter k).dedup = l.dedup.filter k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hk : k a = true <;> by_cases ha : a ∈ l <;> simp [hk, ha, ih]

/-- The question's gaps, held: those that could matter, each once. -/
theorem asked_gaps : (asked T (known S) q).gaps = ((S.gaps.filter fun g =>
    names q g || (T.paths q).any fun steps =>
      steps.tail.any (could · (hold S.placed g))).dedup).map (hold S.placed) := by
  simp only [asked, known, held_eq, List.filter_map]
  exact List.pwFilter_map (hold S.placed) _

theorem asked_gapsAt :
    (asked T (known S) q).gapsAt (known S) s = (gapsAt T S q s).dedup := by
  have hf : (Prod.fst ∘ hold S.placed) = id := rfl
  have ha : (asked T (known S) q).asks s = T.asks q s := rfl
  have hq : (asked T (known S) q).question = q := rfl
  have hp : (asked T (known S) q).paths = T.paths q := rfl
  simp only [Asked.gapsAt, asked_gaps, known_ix, gapsAt, ha, hq, hp]
  split
  · rw [List.filter_map, List.map_map, hf, List.map_id, ← dedup_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun g _ => ?_
    have hc : ((T.paths q).any fun steps => Mitos.Rules.reachesAt S.placed g steps s) = true →
        ((T.paths q).any fun steps => steps.tail.any (could · (hold S.placed g))) = true := by
      simp only [List.any_eq_true (l := T.paths q)]
      rintro ⟨steps, h, hr⟩
      exact ⟨steps, h, could_of_reachesAt (reachesAt_eq .. ▸ hr)⟩
    simp only [Function.comp_apply, reachesAt_eq]
    cases g <;> simp only [names, hold] at hc ⊢ <;> grind
  · rfl

/-- It does not matter whether a gap is listed twice. -/
theorem clear_dedup (ds : List Rules.Derivation) (gs : List Gap) (us : List Unlinked) :
    clear ds gs.dedup us = Plain.clear ds gs us := by
  have : gs.dedup.isEmpty = gs.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.dedup_eq_nil]
  simp only [clear, Plain.clear, this]
  rfl

theorem settled_eq : settled (known S) s (asked T (known S) q) = Plain.settled T S s q := by
  simp only [settled, Plain.settled, asked_derivations, asked_gapsAt, asked_unlinked, clear_dedup]

theorem findingOf_eq : findingOf (known S) (asked T (known S) q)
    ((T.restsOn q).map (asked T (known S))) s = Plain.findingOf T S q s := by
  simp only [findingOf, Plain.findingOf, asked_derivations, asked_gapsAt, asked_unlinked,
    asked_stops, List.all_map, Function.comp_def, settled_eq, clear_dedup]
  rfl

/-! ## The two resolvers -/

theorem resolve_eq : resolve = Plain.resolve := by
  funext T S q
  exact List.map_congr_left fun s _ => findingOf_eq T S q s

theorem edgeBy_eq (ps : List Placed) : edgeBy (bucket (some ·.id) ps) = edgeOf ps := by
  funext a
  simp [edgeBy, edgeOf, chainOf, bucket_getD, List.head?_filter]

theorem edges_eq : edges = Plain.edges := by
  funext T S
  simp only [edges, edgesOf, Plain.edges, edgeBy_eq, resolve_eq]

end Mitos.Proofs.Rules
