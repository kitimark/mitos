module

public import Mitos.Core.Respond.Theorems
public import Mitos.Impl.Respond
public import Mitos.Proofs.Rules.Indexed

@[expose] public section

/-! What `Asking.said` gives is what `Mitos.Rules` says of the question, and its gaps are the positions
that `Mitos.Respond.FindingExact` asks for. -/

namespace Mitos.Proofs.Respond

open Mitos.Impl.Respond
open Mitos.Impl.Rules (Held could index lookup lookup_eq)
open Mitos.Proofs.Rules (hold)
open Mitos.Query (Gap)
open Mitos.Respond (gapsOf fileGap meaning seen seen_sub unnamed cut)
open Mitos.Rules (Table Scan Question)
open Run (Placed)

variable (T : Table) (S : Scan) (hs : List (Nat × List Held)) (q : Question) (p : Placed)
  (ts : List (List String))

theorem known_ix : (known S ts).ix = index S.placed ts := rfl

theorem known_noAI : (known S ts).noAI = index (S.placed.filter (!·.origin.isAI)) ts := by
  simp only [known]
  split
  · rfl
  · rename_i h
    rw [List.filter_eq_self.2]
    simpa using h

theorem asked_derivations : (asking T hs q).asked.derivations (known S ts) p =
    Rules.derivations T S.placed q p := by
  simp only [Impl.Rules.Asked.derivations, asking, known_ix, Rules.chainsAt_eq, Rules.derivations]

theorem said_derivations : ((asking T hs q).said (known S ts) p).derivations =
    Rules.derivations T S.placed q p := by
  by_cases ha : T.asks q p = true
  · simp only [Asking.said, asking, Rules.derivations, ha, ite_true,
      List.flatMap_map, Rules.walkAt_chains, known_ix, Rules.chainsAt_eq]
  · simp [Asking.said, asking, Rules.derivations, ha]

theorem said_stops : ((asking T hs q).said (known S ts) p).stops =
    Rules.stopsAt T S.placed q p := by
  by_cases ha : T.asks q p = true
  · simp only [Asking.said, asking, Rules.stopsAt, ha, ite_true,
      List.flatMap_map, Rules.walkAt_stuck, known_ix, Rules.stuckAt_eq]
  · simp [Asking.said, asking, Rules.stopsAt, ha]

theorem said_unlinked : ((asking T hs q).said (known S ts) p).unlinked =
    Rules.unlinkedAt T S.placed q p := by
  by_cases ha : T.asks q p = true
  · simp only [Asking.said, asking, Rules.unlinkedAt, ha, ite_true, List.flatMap_map,
      Rules.walkAt_chains, known_ix, known_noAI, Impl.Rules.unlinkedOf, Rules.chainsAt_eq,
      Rules.extend_eq, Rules.stuck_eq, Rules.Debt.unlinked]
  · simp [Asking.said, asking, Rules.unlinkedAt, ha]

/-- What the index keeps by file changes nothing that the rules say. -/
theorem said_wanted : (asking T hs q).said (known S ts) p = (asking T hs q).said (known S []) p := by
  simp only [Asking.said, known_ix, known_noAI, Rules.walkAt_wanted (ts := ts),
    Impl.Rules.unlinkedOf, Rules.extend_eq, Rules.stuck_eq]

/-! ## Gaps -/

theorem held_eq (s : Snapshot) (G : List Gap) : held s S G =
    G.zipIdx.map fun g => (g.2, (meaning s g.1).map (hold S.placed)) := by
  refine List.map_congr_left fun g _ => ?_
  simp only [Prod.mk.injEq, true_and]
  refine List.map_congr_left fun m _ => ?_
  cases m <;> simp [hold, lookup_eq]

variable {T S q p ts}

theorem form_of_reaches {i : Nat} {steps : List Rules.Step} {c : List Placed}
    (h : Rules.reaches S.placed (.form i) steps c = true) :
    ∃ x ∈ S.placed, x.id = i ∧ x.gap = true := by
  induction steps generalizing c with
  | nil => simp [Rules.reaches] at h
  | cons st rest ih =>
    simp only [Rules.reaches, Rules.Gap.stands, Rules.Step.gapped, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨x, hx, hi, ⟨⟨hg, -⟩, -⟩, -⟩ | ⟨x, -, h⟩
    · exact ⟨x, hx, hi, hg⟩
    · exact ih h

/-- A gap of the snapshot is one that the rules can meet, if it is a file. -/
theorem meaning_mem {s : Snapshot} {scopes : Option (List Scope)} {g : Gap} (hg : g ∈ gapsOf s)
    {m : Rules.Gap} (hm : m ∈ meaning s g) :
    (∃ i, m = .form i) ∨ ∃ k, m = .file k ∧ k ∈ (seen s scopes).skipped := by
  have hk : (seen s scopes).skipped = s.unread := by cases scopes <;> rfl
  simp only [gapsOf, List.mem_append, List.mem_map, List.mem_filterMap] at hg
  rcases hg with (⟨f, hf, hg⟩ | ⟨x, -, rfl⟩) | hg
  · obtain ⟨x, r, pa, o⟩ := f
    refine .inr ?_
    rw [hk]
    cases o <;> simp only [fileGap, Option.some.injEq, reduceCtorEq] at hg <;> subst hg <;>
      simp only [meaning, List.mem_singleton] at hm <;> subst hm <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [Snapshot.unread, List.mem_append, List.mem_map, List.mem_filter]
    · exact .inl (.inr ⟨_, ⟨hf, rfl⟩, rfl⟩)
    · exact .inl (.inr ⟨_, ⟨hf, rfl⟩, rfl⟩)
    · exact .inl (.inl ⟨_, ⟨hf, rfl⟩, rfl⟩)
  · exact .inl ⟨_, by simpa [meaning] using hm⟩
  · split at hg
    · cases hg
    · next hn =>
      simp only [List.mem_singleton] at hg
      subst hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      refine .inr ⟨_, rfl, ?_⟩
      rw [hk, Snapshot.unread, ite_eq_right (show ¬ (s.repos.map (·.unnamed)).sum = 0 from hn)]
      exact List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩)

theorem mem_gapsAt {s : Snapshot} {scopes : Option (List Scope)} {g : Gap} (hg : g ∈ gapsOf s)
    {m : Rules.Gap} (hm : m ∈ meaning s g) : m ∈ Rules.gapsAt T (seen s scopes) q p ↔
      T.asks q p = true ∧
        ((T.paths q).any fun steps => Rules.reachesAt (seen s scopes).placed m steps p) = true := by
  unfold Rules.gapsAt
  split
  · next ha =>
    simp only [List.mem_filter, ha, true_and, Bool.or_eq_true]
    rcases meaning_mem (scopes := scopes) hg hm with ⟨i, rfl⟩ | ⟨k, rfl, hk⟩
    · simp only [Bool.false_eq_true, false_or, and_iff_right_iff_imp]
      intro h
      obtain ⟨steps, -, h⟩ := List.any_eq_true.1 h
      cases steps with
      | nil => simp [Rules.reachesAt] at h
      | cons st rest =>
        simp only [Rules.reachesAt, Bool.and_eq_true] at h
        obtain ⟨x, hx, rfl, hg⟩ := form_of_reaches h.2
        simp only [Scan.gaps, List.mem_append, List.mem_map, List.mem_filter]
        exact .inl (.inl ⟨x, ⟨hx, hg⟩, rfl⟩)
    · simp only [Bool.false_eq_true, false_or, and_iff_right_iff_imp]
      intro _
      simp only [Scan.gaps, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨k, hk, rfl⟩)
  · next ha => simp [ha]

/-- The gaps of a finding, as `FindingExact` states them. -/
theorem said_gaps {s : Snapshot} {scopes : Option (List Scope)} {G : List Gap}
    (hG : ∀ g ∈ G, g ∈ gapsOf s) :
    ((asking T (held s (seen s scopes) G) q).said (known (seen s scopes) ts) p).gaps =
      (G.zipIdx.filter fun g => (meaning s g.1).any
        (Rules.gapsAt T (seen s scopes) q p).contains).map (·.2) := by
  have hw (g : Held) : ((((T.rules q).map fun r => (r, (index (seen s scopes).placed ts).walkAt
      r.steps p)).map (·.2) ++ ((T.debts q).map fun d => (d, (index (seen s scopes).placed ts).walkAt
      d.upto p)).map (·.2)).any (·.any (·.stands g))) =
      (T.paths q).any ((index (seen s scopes).placed ts).reachesAt g · p) := by
    simp only [Rules.Table.paths, List.any_append, List.any_map, Function.comp_def,
      Rules.walkAt_stands]
  simp only [Asking.said, asking, held_eq, known_ix]
  split
  · next ha =>
    simp only [hw]
    rw [List.filter_filter, List.filter_map, List.map_map]
    refine congrArg _ (List.filter_congr fun g hg => ?_)
    have hg := hG g.1 (List.fst_mem_of_mem_zipIdx hg)
    simp only [Function.comp_apply, List.any_map]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.any_eq_true (l := meaning s g.1), Function.comp_apply,
      List.contains_iff_mem]
    constructor
    · rintro ⟨⟨m, hm, h⟩, -⟩
      simp only [Rules.reachesAt_eq] at h
      exact ⟨m, hm, (mem_gapsAt hg hm).2 ⟨ha, h⟩⟩
    · rintro ⟨m, hm, h⟩
      have h := ((mem_gapsAt hg hm).1 h).2
      refine ⟨⟨m, hm, by simpa only [Rules.reachesAt_eq] using h⟩, m, hm, ?_⟩
      obtain ⟨steps, hs, h⟩ := List.any_eq_true.1 h
      exact List.any_eq_true.2 ⟨steps, hs, Rules.could_of_reachesAt (ts := []) (Rules.reachesAt_eq .. ▸ h)⟩
  · next ha =>
    refine (List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun g hg h => ?_)).symm
    obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
    exact ha ((mem_gapsAt (hG g.1 (List.fst_mem_of_mem_zipIdx hg)) hm).1
      (List.contains_iff_mem.1 h)).1

end Mitos.Proofs.Respond
