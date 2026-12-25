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

theorem putFirst_ps (p : Placed) (rs : List FileRun) :
    (putFirst p rs).flatMap (·.ps) = p :: rs.flatMap (·.ps) := by
  cases rs with
  | nil => rfl
  | cons r rest => simp only [putFirst]; split <;> simp

theorem fileRuns_ps (ps : List Placed) : (fileRuns ps).flatMap (·.ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [fileRuns, List.foldr_cons, putFirst_ps]; exact congrArg _ ih

theorem mem_fileRuns {ps : List Placed} {r : FileRun} (hr : r ∈ fileRuns ps) :
    ∀ p ∈ r.ps, p.repo = r.repo ∧ p.path = r.path := by
  induction ps generalizing r with
  | nil => simp [fileRuns] at hr
  | cons p ps ih =>
    rw [fileRuns, List.foldr_cons] at hr
    change r ∈ putFirst p (fileRuns ps) at hr
    generalize fileRuns ps = rs at ih hr
    cases rs with
    | nil => simp_all [putFirst]
    | cons r' rest =>
      simp only [putFirst] at hr
      split at hr <;> rcases List.mem_cons.1 hr with rfl | hr
      · next h =>
        have := ih (List.mem_cons_self (a := r'))
        simp_all
      · exact ih (List.mem_cons_of_mem _ hr)
      · simp
      · exact ih hr

/-- A step takes the same from its types by file as from all observations. -/
theorem byFile_eq (ps : List Placed) {st : Rules.Step} (hj : st.join = none) (c : List Placed) :
    ((fileRuns (ps.filter fun p => !p.gap && st.types.contains p.obs.type)).flatMap fun r =>
      if st.near c r.repo r.path then r.ps.filter (st.ok c) else []) = ps.filter (st.takes c) := by
  have h : ∀ r ∈ fileRuns (ps.filter fun p => !p.gap && st.types.contains p.obs.type),
      (if st.near c r.repo r.path then r.ps.filter (st.ok c) else []) =
        r.ps.filter fun p => st.near c p.repo p.path && st.ok c p := fun r hr => by
    have hm := mem_fileRuns hr
    split
    · next hn =>
      exact List.filter_congr fun p hp => by rw [(hm p hp).1, (hm p hp).2, hn, Bool.true_and]
    · next hn =>
      refine (List.filter_eq_nil_iff.2 fun p hp h => hn ?_).symm
      rw [(hm p hp).1, (hm p hp).2, Bool.and_eq_true] at h
      exact h.1
  rw [List.flatMap_congr h, ← List.filter_flatMap, fileRuns_ps, List.filter_filter]
  refine List.filter_congr fun p _ => ?_
  simp only [Rules.Step.takes, Rules.Step.joins, hj, Bool.and_true]
  grind

theorem lookup_map {f : List String → List FileRun} {l : List (List String)} {ts : List String}
    {rs : List FileRun} (h : (l.map fun ts => (ts, f ts)).lookup ts = some rs) : rs = f ts := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · next ha => simp_all
    · exact ih h

theorem next_eq (ps : List Placed) {ts : List (List String)} (st : Rules.Step) (c : List Placed) :
    (index ps ts).next st c = ps.filter (st.takes c) := by
  have sub : ∀ q : Placed → Bool, (∀ p, st.takes c p = true → q p = true) →
      (ps.filter q).filter (st.takes c) = ps.filter (st.takes c) := fun q h => by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    cases ht : st.takes c p with
    | false => simp
    | true => simp [h p ht]
  simp only [Index.next, index, lookup_eq]
  split
  · rename_i rs hj hl
    rw [lookup_map hl, ← byFile_eq ps hj c]
    congr 2
    split
    · rename_i t ht
      refine List.filter_congr fun p _ => ?_
      grind [typeKey]
    · rfl
  split
  · rename_i t f ht hj
    split
    · rename_i i hi
      refine sub _ fun p hp => ?_
      simp only [Rules.Step.takes, Rules.Step.joins, hj, hi, ht, Bool.and_eq_true] at hp
      obtain ⟨⟨⟨⟨hg, h1⟩, -⟩, h2⟩, -⟩ := hp
      simp_all [identKey]
    · rename_i hi
      refine (List.filter_eq_nil_iff.2 fun p _ hp => ?_).symm
      simp [Rules.Step.takes, Rules.Step.joins, hj, hi] at hp
  · rename_i t ht hj
    refine sub _ fun p hp => ?_
    simp only [Rules.Step.takes, ht, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨hg, h1⟩, -⟩, -⟩, -⟩ := hp
    simp_all [typeKey]
  · rfl

/-! ## Chains -/

theorem extend_eq (ps : List Placed) {ts : List (List String)} (steps : List Rules.Step) (c : List Placed) :
    (index ps ts).extend steps c = Mitos.Rules.extend ps steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih => simp only [Index.extend, Mitos.Rules.extend, next_eq, ih]

theorem chainsAt_eq (ps : List Placed) {ts : List (List String)} (steps : List Rules.Step) (s : Placed) :
    (index ps ts).chainsAt steps s = Mitos.Rules.chainsAt ps steps s := by
  cases steps <;> simp only [Index.chainsAt, Mitos.Rules.chainsAt, extend_eq]

theorem stuck_eq (ps : List Placed) {ts : List (List String)} (steps : List Rules.Step) (c : List Placed) :
    (index ps ts).stuck steps c = Mitos.Rules.stuck ps steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [Index.stuck, Mitos.Rules.stuck, next_eq, ih]
    cases ps.filter (st.takes c) <;> rfl

theorem stuckAt_eq (ps : List Placed) {ts : List (List String)} (steps : List Rules.Step) (s : Placed) :
    (index ps ts).stuckAt steps s = Mitos.Rules.stuckAt ps steps s := by
  cases steps <;> simp only [Index.stuckAt, Mitos.Rules.stuckAt, stuck_eq]

/-! ## Gaps -/

/-- The gap with every observation of its id. -/
def hold (ps : List Placed) (g : Gap) : Held :=
  (g, match g with | .form i => ps.filter (·.id == i) | _ => [])

theorem held_eq (S : Scan) : held S = S.gaps.map (hold S.placed) := by
  refine List.map_congr_left fun g _ => ?_
  cases g <;> simp [hold, lookup_eq]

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
    obtain ⟨p, hp, ⟨h, -⟩, -⟩ := hs
    exact ⟨p, hp, h⟩
  | file k =>
    simp only [stands, could, Rules.Step.skipped, List.any_append, Bool.or_eq_true,
      Bool.and_eq_true] at hs ⊢
    exact hs.2.imp (·.1) (·.1)
  | question b => exact hs

theorem reaches_eq (ps : List Placed) {ts : List (List String)} (g : Gap) (steps : List Rules.Step) (c : List Placed) :
    (index ps ts).reaches (hold ps g) steps c = Mitos.Rules.reaches ps g steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [Index.reaches, Mitos.Rules.reaches, next_eq, ih, stands_eq]

theorem reachesAt_eq (ps : List Placed) {ts : List (List String)} (g : Gap) (steps : List Rules.Step) (s : Placed) :
    (index ps ts).reachesAt (hold ps g) steps s = Mitos.Rules.reachesAt ps g steps s := by
  cases steps <;> simp only [Index.reachesAt, Mitos.Rules.reachesAt, reaches_eq]

theorem could_of_reaches {ps : List Placed} {ts : List (List String)} {h : Held} {steps : List Rules.Step} {c : List Placed}
    (hr : (index ps ts).reaches h steps c = true) : steps.any (could · h) = true := by
  induction steps generalizing c with
  | nil => simp [Index.reaches] at hr
  | cons st rest ih =>
    simp only [Index.reaches, Bool.or_eq_true, List.any_eq_true] at hr
    simp only [List.any_cons, Bool.or_eq_true]
    exact hr.imp could_of_stands fun ⟨_, _, h⟩ => ih h

theorem could_of_reachesAt {ps : List Placed} {ts : List (List String)} {h : Held} {steps : List Rules.Step} {s : Placed}
    (hr : (index ps ts).reachesAt h steps s = true) : steps.tail.any (could · h) = true := by
  cases steps with
  | nil => simp [Index.reachesAt] at hr
  | cons st rest =>
    simp only [Index.reachesAt, Bool.and_eq_true] at hr
    exact could_of_reaches hr.2

/-! ## Walks -/

theorem walk_chains (ix : Index) (steps : List Rules.Step) (c : List Placed) :
    (ix.walk steps c).filterMap (·.chain?) = ix.extend steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [Index.walk, Index.extend]
    split
    · next h => simp [h, Visit.chain?]
    · rw [List.filterMap_cons_none rfl, List.filterMap_flatMap]; simp only [ih]

theorem walk_stuck (ix : Index) (steps : List Rules.Step) (c : List Placed) :
    (ix.walk steps c).filterMap (·.stuck?) = ix.stuck steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [Index.walk, Index.stuck]
    split
    · simp [Visit.stuck?]
    · rw [List.filterMap_cons_none rfl, List.filterMap_flatMap]; simp only [ih]

theorem walk_stands (ix : Index) (h : Held) (steps : List Rules.Step) (c : List Placed) :
    (ix.walk steps c).any (·.stands h) = ix.reaches h steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [Index.walk, Index.reaches]
    split
    · next hn => simp [hn, Visit.stands]
    · rw [List.any_cons, List.any_flatMap]; simp only [ih]; rfl

theorem walkAt_chains (ix : Index) (steps : List Rules.Step) (s : Placed) :
    (ix.walkAt steps s).filterMap (·.chain?) = ix.chainsAt steps s := by
  cases steps with
  | nil => rfl
  | cons st rest => simp only [Index.walkAt, Index.chainsAt]; split <;> simp [walk_chains]

theorem walkAt_stuck (ix : Index) (steps : List Rules.Step) (s : Placed) :
    (ix.walkAt steps s).filterMap (·.stuck?) = ix.stuckAt steps s := by
  cases steps with
  | nil => rfl
  | cons st rest => simp only [Index.walkAt, Index.stuckAt]; split <;> simp [walk_stuck]

theorem walkAt_stands (ix : Index) (h : Held) (steps : List Rules.Step) (s : Placed) :
    (ix.walkAt steps s).any (·.stands h) = ix.reachesAt h steps s := by
  cases steps with
  | nil => rfl
  | cons st rest => simp only [Index.walkAt, Index.reachesAt]; split <;> simp_all [walk_stands]

/-- What the index keeps by file changes no walk. -/
theorem walkAt_wanted (ps : List Placed) (ts : List (List String)) (steps : List Rules.Step)
    (s : Placed) : (index ps ts).walkAt steps s = (index ps).walkAt steps s := by
  have h (rest : List Rules.Step) : ∀ c, (index ps ts).walk rest c = (index ps).walk rest c := by
    induction rest with
    | nil => intro c; rfl
    | cons st rest ih => intro c; simp only [Index.walk, next_eq, ih]
  cases steps with
  | nil => rfl
  | cons st rest => simp only [Index.walkAt, h]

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
  simp only [Asked.unlinked, asked, known_ix, known_noAI, unlinkedBy, unlinkedOf, chainsAt_eq, extend_eq,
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
      exact ⟨steps, h, could_of_reachesAt (ts := []) (reachesAt_eq .. ▸ hr)⟩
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

theorem edgeBy_eq (ps : List Placed) : edgeBy (lookup (some ·.id) ps) = edgeOf ps := by
  funext a
  simp [edgeBy, edgeOf, chainOf, lookup_eq, List.head?_filter]

theorem edges_eq : edges = Plain.edges := by
  funext T S
  simp only [edges, edgesOf, Plain.edges, edgeBy_eq, resolve_eq]

end Mitos.Proofs.Rules
