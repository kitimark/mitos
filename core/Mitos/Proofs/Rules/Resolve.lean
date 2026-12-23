module

public import Mitos.Impl.Rules.Resolve
public import Mitos.Core.Spec.Rules.Theorems

@[expose] public section

namespace Mitos.Proofs.Rules

open Mitos.Rules Mitos.Impl.Rules
open Run (Placed)

variable {T : Table} {S : Scan} {q : Question} {s : Placed}

/-! ## Status -/

theorem clear_iff : clear (Rules.derivations T S.placed q s) (gapsAt T S q s)
    (unlinkedAt T S.placed q s) = true ↔ Clear T S q s := by
  rw [Clear, one_value_iff]
  cases Rules.derivations T S.placed q s <;> simp [clear, and_comm, and_assoc]

theorem settled_iff : settled T S s q = true ↔ Settled T S q s := by
  simp only [settled, Bool.and_eq_true, clear_iff, Settled]
  rw [and_comm]
  simp [Rules.Derivation.origins]

theorem supported_iff : (clear (Rules.derivations T S.placed q s) (gapsAt T S q s)
      (unlinkedAt T S.placed q s) && (T.restsOn q).all (settled T S s)) = true ↔
    Supported T S q s := by
  simp [Supported, clear_iff, settled_iff]

/-! ## Findings -/

theorem subjects_exact : SubjectsExact resolve := by
  intro T S q _ _
  simp [resolve, findingOf, ids, Function.comp_def]

/-- With distinct ids, the finding about `s` is the one made for it. -/
theorem finding_eq (wf : S.WellFormed) {f : Finding} (hf : f ∈ resolve T S q) (h : f.About S s) :
    f = findingOf T S q s := by
  simp only [resolve, List.mem_map, List.mem_filter] at hf
  obtain ⟨s', ⟨hs', -⟩, rfl⟩ := hf
  rw [wf.eq_of_id h.1 hs' h.2]

/-- What holds of each finding as it is made holds of the resolver. -/
theorem each {P : Table → Scan → Question → Placed → Finding → Prop}
    (h : ∀ T S q s, T.Ok → S.WellFormed → s ∈ S.placed → P T S q s (findingOf T S q s)) :
    Each resolve P := fun T S q hT wf _ hf s hs =>
  finding_eq wf hf hs ▸ h T S q s hT wf hs.1

theorem sound : Sound resolve := each fun T S q s _ _ _ a ha => by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
  exact ⟨d, hd, rfl, rfl⟩

theorem complete : Complete resolve := each fun _ _ _ _ _ _ _ _ hd =>
  ⟨_, List.mem_map_of_mem hd, rfl⟩

theorem assumptions_exact : AssumptionsExact resolve :=
  each fun T S q s hT wf hs a ha d hd hk x => by
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 ha
    rw [(key_inj hT wf hs hs hd hd' hk).2]
    simp [answerOf]

theorem status_honest : StatusHonest resolve := each fun T S q s _ _ _ a ha => by
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
  rw [← supported_iff]
  simp only [answerOf]
  split <;> simp_all

theorem gaps_exact : GapsExact resolve := each fun _ _ _ _ _ _ _ _ => List.mem_dedup

theorem stops_exact : StopsExact resolve := each fun _ _ _ _ _ _ _ _ => List.mem_dedup

theorem unlinked_exact : UnlinkedExact resolve := each fun _ _ _ _ _ _ _ _ => List.mem_dedup

/-! ## Uniqueness -/

theorem extend_nodup {ps : List Placed} (h : ps.Nodup) (steps : List Rules.Step) (c : List Placed) :
    (extend ps steps c).Nodup := by
  induction steps generalizing c with
  | nil => simp [extend]
  | cons st rest ih =>
    simp only [extend, List.nodup_flatMap]
    refine ⟨fun p _ => ih _, (h.filter _).imp fun {a b} hab x hx hy => hab ?_⟩
    obtain ⟨e, rfl, -⟩ := extend_prefix hx
    obtain ⟨e', he, -⟩ := extend_prefix hy
    simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
      List.cons.injEq] at he
    exact he.1

theorem derivations_nodup (hT : T.Ok) (wf : S.WellFormed) :
    (Rules.derivations T S.placed q s).Nodup := by
  unfold Rules.derivations
  split
  · rw [List.nodup_flatMap]
    refine ⟨fun r _ => List.Nodup.map (fun a b h => by simpa using h) ?_, ?_⟩
    · cases r.steps with
      | nil => simp [chainsAt]
      | cons st rest =>
        simp only [chainsAt]
        split
        · exact extend_nodup (List.Nodup.of_map _ wf) _ _
        · exact List.nodup_nil
    · refine (List.pairwise_map.1 (hT.rule_unique q)).imp fun {a b} hab x hx hy => hab ?_
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, -, h⟩ := List.mem_map.1 hy
      have hr : b = a := congrArg Rules.Derivation.rule h
      rw [hr]
  · exact List.nodup_nil

theorem keys_nodup (hT : T.Ok) (wf : S.WellFormed) (hs : s ∈ S.placed) :
    ((Rules.derivations T S.placed q s).map (·.key)).Nodup :=
  (derivations_nodup hT wf).map_on fun _ hd _ hd' h => (key_inj hT wf hs hs hd hd' h).2

theorem answers_nodup : AnswersNodup resolve := each fun T S q s hT wf hs => by
  simpa [findingOf, answerOf, Function.comp_def] using keys_nodup hT wf hs

theorem assumptions_nodup : AssumptionsNodup resolve := each fun T S q s _ _ _ a ha => by
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
  exact List.nodup_dedup _

theorem reasons_nodup : ReasonsNodup resolve := each fun _ _ _ _ _ _ _ =>
  ⟨List.nodup_dedup _, List.nodup_dedup _, List.nodup_dedup _⟩

/-! ## Edges -/

theorem edges_exact : EdgesExact resolve edges := by
  intro T S _ _ e
  simp [edges, List.mem_flatMap, List.mem_filterMap]

theorem edgeOf_key {ps : List Placed} {a : Answer} {e : Rules.Edge} (h : edgeOf ps a = some e) :
    e.key = a.key := by
  simp only [edgeOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
  rfl

/-- The edges of some answers have the keys of those answers, in their order. -/
theorem edge_keys_sublist (ps : List Placed) (as : List Answer) :
    ((as.filterMap (edgeOf ps)).map Rules.Edge.key).Sublist (as.map (·.key)) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    cases he : edgeOf ps a with
    | none => rw [List.filterMap_cons_none he]; exact ih.cons _
    | some e =>
      rw [List.filterMap_cons_some he, List.map_cons, edgeOf_key he]
      exact ih.cons_cons _

theorem edges_nodup : EdgesNodup edges := by
  intro T S hT wf
  have mem : ∀ {s k}, k ∈ (((findingOf T S .dependency s).answers.filterMap
      (edgeOf S.placed)).map Rules.Edge.key) →
      ∃ d ∈ Rules.derivations T S.placed .dependency s, d.key = k := by
    intro s k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((edge_keys_sublist _ _).mem hk)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
    exact ⟨d, hd, rfl⟩
  simp only [edges, resolve, List.map_flatMap, List.flatMap_map]
  rw [List.nodup_flatMap]
  refine ⟨fun s hs => (edge_keys_sublist _ _).nodup ?_, ?_⟩
  · simpa [findingOf, answerOf, Function.comp_def] using keys_nodup hT wf (List.mem_filter.1 hs).1
  · refine List.Pairwise.imp_of_mem ?_ ((List.Nodup.of_map _ wf).filter _)
    intro a b ha hb hab k hk hk'
    obtain ⟨d, hd, h1⟩ := mem hk
    obtain ⟨d', hd', h2⟩ := mem hk'
    exact hab (key_inj hT wf (List.mem_filter.1 ha).1 (List.mem_filter.1 hb).1 hd hd'
      (h1.trans h2.symm)).1

end Mitos.Proofs.Rules
