module

public import Mitos.Core.Spec.Modules.Theorems
public import Mitos.Impl.Modules.Coverage
public import Mitos.Proofs.Modules.Reach
public import Mitos.Proofs.Rules.LeanImport

@[expose] public section

/-! The steps are those of the rules, and the coverage is that of the spec. -/

namespace Mitos.Proofs.Modules

open Mitos.Impl.Modules
open Mitos.LeanProvider (Loc Context Target Module supported)
open Mitos.Modules (Step AreSteps)
open Mitos.Rules (Scan derivations gapsAt unlinkedAt Supported Clear)
open Mitos.Rules.LeanImport (Valid table isImport moduleOf fileOf fileValue libs reasons)
open Mitos.Run (Placed)

theorem built_get (c : Context) (f : Loc) : (built c).get f = c.builds f := by
  rw [Bool.eq_iff_iff]
  simp only [built, setOf_eq, List.contains_iff_mem, List.mem_filter, Impl.Rules.LeanImport.builds_eq,
    and_iff_right_iff_imp]
  intro h
  simp only [Context.builds, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.1

/-! ## What decides a status -/

section
variable {cs : List Context} (h : Valid cs) {S : Scan} {c : Context} (hc : c ∈ cs) {p : Placed}
  (ha : (table cs).asks (.provider c.name) p = true)
include ha

/-- No gap observation and no skipped file reaches a question about an import. -/
theorem gapsAt_eq_nil_iff :
    gapsAt (table cs) S (.provider c.name) p = [] ↔ whole S c = true := by
  have hp : ∀ g, ((table cs).paths (.provider c.name)).any
      (fun steps => Mitos.Rules.reachesAt S.placed g steps p) = false := by
    intro g
    simp only [List.any_eq_false, Mitos.Rules.Table.paths, table, List.mem_append, List.mem_map,
      List.mem_flatMap]
    rintro _ (⟨_, ⟨c', -, t, -, rfl⟩, rfl⟩ | ⟨_, ⟨c', -, rfl⟩, rfl⟩) <;>
      simp [Mitos.Rules.reachesAt, Mitos.Rules.reaches, Mitos.Rules.LeanImport.rule,
        Mitos.Rules.LeanImport.unsettled]
  simp only [gapsAt, ha, ite_true, hp, Bool.or_false, List.filter_eq_nil_iff, whole, List.all_eq_true,
    bne_iff_ne, Scan.gaps, List.mem_append, List.mem_map]
  constructor
  · intro hg i hi he
    exact hg (.question i) (.inr ⟨i, hi, rfl⟩) (by simp [he])
  · rintro hi _ ((⟨q, -, rfl⟩ | ⟨k, -, rfl⟩) | ⟨i, hm, rfl⟩) <;> simp_all

include h hc in
theorem unlinkedAt_eq_nil_iff :
    unlinkedAt (table cs) S.placed (.provider c.name) p = [] ↔ reasons c p = [] := by
  have hi := ((Mitos.Rules.LeanImport.asks_iff h hc).1 ha).1
  simp only [isImport, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hi
  have key : (Mitos.Rules.LeanImport.unsettled c).unlinked S.placed p = [] ↔ reasons c p = [] := by
    by_cases hr : reasons c p = [] <;>
      simp [Mitos.Rules.Debt.unlinked, Mitos.Rules.LeanImport.unsettled, Mitos.Rules.chainsAt,
        Mitos.Rules.extend, Mitos.Rules.Step.takes, Mitos.Rules.Step.joins, hi, hr]
  have hd : (table cs).debts (.provider c.name) =
      (cs.filter (·.name == c.name)).map Mitos.Rules.LeanImport.unsettled := rfl
  rw [← key]
  simp only [unlinkedAt, ha, ite_true, List.flatMap_eq_nil_iff, hd, List.mem_map, List.mem_filter,
    beq_iff_eq]
  constructor
  · exact fun hu => hu _ ⟨c, ⟨hc, rfl⟩, rfl⟩
  · rintro hu _ ⟨c', ⟨hc', hn⟩, rfl⟩
    rwa [List.inj_on_of_nodup_map h.names hc' hc hn]

end

/-! ## Steps -/

/-- A library that maps the module to a known file is a witness of the provider rule. -/
theorem mem_found {c : Context} {m : Module} (hm : supported m = true) {t : Target} :
    t ∈ (libs c).filter (fun t => t.maps m && (Impl.Rules.LeanImport.known c).file (t.file m)) ↔
      (t, t.file m) ∈ c.witnesses m := by
  simp only [Impl.Rules.LeanImport.known_eq, List.mem_filter, libs, Bool.and_eq_true,
    List.contains_iff_mem, Context.mem_witnesses, Target.moduleOf_eq_some, hm]
  tauto

theorem witness_file {c : Context} {m : Module} {t : Target} {g : Loc} (h : (t, g) ∈ c.witnesses m) :
    supported m = true ∧ g = t.file m := by
  have := Target.moduleOf_eq_some.1 (Context.mem_witnesses.1 h).2.2.2
  exact ⟨this.1, this.2.2⟩

theorem mem_stepsOf {k : Impl.Rules.LeanImport.Known} {ls : List Target} {w : Bool} {p : Placed}
    {s : Step Loc} : s ∈ stepsOf k ls w p ↔ ∃ m, moduleOf p = some m ∧ supported m = true ∧
      ∃ t ∈ ls.filter (fun t => t.maps m && k.file (t.file m)),
        let files := ((ls.filter fun t => t.maps m && k.file (t.file m)).map (·.file m)).dedup
        let st : Status :=
          if w && !p.origin.isAI && files.length == 1 && (k.reasons p).isEmpty then .confirmed
          else .inferred
        s = { imp := p.id, user := fileOf p, file := t.file m, status := st
              via := ((ls.filter fun t => t.maps m && k.file (t.file m)).filter
                (·.file m = t.file m)).map (answerOf k.context p st (t.file m)) } := by
  unfold stepsOf
  split
  · next h => simp [h]
  · next m h =>
    by_cases hm : supported m = true
    · simp only [hm, ite_true, List.mem_map, List.mem_dedup, h, Option.some.injEq]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨m, rfl, hm, t, ht, rfl⟩
      · rintro ⟨_, rfl, -, t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    · simp only [hm, h, Option.some.injEq]
      simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_iff]
      rintro ⟨_, rfl, hm', -⟩
      exact hm hm'

theorem dedup_length_one {β : Type} [DecidableEq β] {l : List β} {b : β} (hb : b ∈ l) :
    l.dedup.length = 1 ↔ ∀ x ∈ l, x = b := by
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 h
    have h1 := List.mem_dedup.2 hx
    have h2 := List.mem_dedup.2 hb
    simp only [hy, List.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  · intro h
    have hs : l.dedup ⊆ [b] := fun x hx => List.mem_singleton.2 (h x (List.mem_dedup.1 hx))
    have h1 := (List.Nodup.subperm (List.nodup_dedup l) hs).length_le
    have h2 := List.length_pos_of_mem (List.mem_dedup.2 hb)
    simp only [List.length_singleton] at h1
    omega

theorem steps_exact : Mitos.Modules.StepsExact steps := by
  intro cs S c h wf hc
  have asks {p : Placed} : (isImport p && (built c).get (fileOf p)) = true ↔
      (table cs).asks (.provider c.name) p = true := by
    rw [built_get, Mitos.Rules.LeanImport.asks_iff h hc, Bool.and_eq_true]
  have hof : ∀ p ∈ S.placed, (table cs).asks (.provider c.name) p = true →
      ∀ s ∈ stepsOf (Impl.Rules.LeanImport.known c) (libs c) (whole S c) p, s.Of cs S c p := by
    intro p hp ha s hs
    obtain ⟨m, hm, hsup, t, ht, rfl⟩ := mem_stepsOf.1 hs
    have hw := (mem_found hsup).1 ht
    have wit {k v} : (∃ d ∈ derivations (table cs) S.placed (.provider c.name) p,
        d.key = k ∧ d.value = v) ↔ ∃ t, (t, t.file m) ∈ c.witnesses m ∧
          k = ⟨"lean.import", [c.name, t.package, t.name], [p.id]⟩ ∧ v = fileValue (t.file m) := by
      rw [Mitos.Rules.LeanImport.witness_iff h hc ha]
      constructor
      · rintro ⟨m', u, g, hm', hu, hk, hv⟩
        obtain rfl : m' = m := Option.some.inj (hm'.symm.trans hm)
        obtain ⟨-, rfl⟩ := witness_file hu
        exact ⟨u, hu, hk, hv⟩
      · rintro ⟨t, hw, hk, hv⟩; exact ⟨m, t, _, hm, hw, hk, hv⟩
    have plain {t : Target} (hw : (t, t.file m) ∈ c.witnesses m) :
        Mitos.Rules.LeanImport.Plain (t.file m) :=
      h.files c hc _ (Context.mem_witnesses.1 hw).2.2.1
    have inj {t t' : Target} (hw : (t, t.file m) ∈ c.witnesses m)
        (hw' : (t', t'.file m) ∈ c.witnesses m) (he : fileValue (t.file m) = fileValue (t'.file m)) :
        t.file m = t'.file m :=
      Mitos.Rules.LeanImport.fileValue_inj (plain hw) (plain hw') he
    refine ⟨rfl, rfl, (Context.mem_witnesses.1 hw).2.2.1, ?_, ?_, fun k => ?_, ?_, ?_⟩
    · exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp⟩))
    · have hn := ((h.targets c hc).sublist ((List.filter_sublist.trans List.filter_sublist).map _) :
        ((((libs c).filter fun t => t.maps m && (Impl.Rules.LeanImport.known c).file (t.file m)).filter
          (·.file m = t.file m)).map fun t => (t.package, t.name)).Nodup)
      have := hn.map (f := fun x : String × String =>
        (⟨"lean.import", [c.name, x.1, x.2], [p.id]⟩ : Mitos.Rules.Key)) fun x y he => by
          simpa [Prod.ext_iff] using he
      simpa [List.map_map, Function.comp_def, answerOf, Impl.Rules.LeanImport.known_eq] using this
    · simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_def, answerOf,
        decide_eq_true_eq]
      constructor
      · rintro ⟨u, ⟨hu, he⟩, rfl⟩
        have hu := (mem_found hsup).1 (List.mem_filter.2 hu)
        obtain ⟨d, hd, hk, hv⟩ := wit.2 ⟨u, hu, rfl, rfl⟩
        exact ⟨d, ⟨hd, by rw [hv, he]⟩, hk⟩
      · rintro ⟨d, ⟨hd, hv⟩, rfl⟩
        obtain ⟨u, hu, hk, hv'⟩ := wit.1 ⟨d, hd, rfl, rfl⟩
        exact ⟨u, ⟨List.mem_filter.1 ((mem_found hsup).2 hu), inj hu hw (hv'.symm.trans hv)⟩, hk.symm⟩
    · intro a ha'
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha'
      exact ⟨rfl, rfl, rfl⟩
    · have hone : (∃ v, ∀ d ∈ derivations (table cs) S.placed (.provider c.name) p, d.value = v) ↔
          (((libs c).filter fun t => t.maps m && (Impl.Rules.LeanImport.known c).file (t.file m)).map
            (·.file m)).dedup.length = 1 := by
        rw [dedup_length_one (List.mem_map_of_mem ht)]
        constructor
        · rintro ⟨v, hv⟩ _ hx
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
          have hu := (mem_found hsup).1 hu
          obtain ⟨d, hd, -, hd'⟩ := wit.2 ⟨u, hu, rfl, rfl⟩
          obtain ⟨e, he, -, he'⟩ := wit.2 ⟨t, hw, rfl, rfl⟩
          exact inj hu hw (hd'.symm.trans ((hv d hd).trans ((hv e he).symm.trans he')))
        · intro hx
          refine ⟨fileValue (t.file m), fun d hd => ?_⟩
          obtain ⟨u, hu, -, hv⟩ := wit.1 ⟨d, hd, rfl, rfl⟩
          rw [hv, hx _ (List.mem_map_of_mem ((mem_found hsup).2 hu))]
      have hrest : (table cs).restsOn (.provider c.name) = [] := rfl
      simp only [Supported, Clear, hone, gapsAt_eq_nil_iff ha, unlinkedAt_eq_nil_iff h hc ha, hrest,
        List.not_mem_nil, false_implies, implies_true, and_true, Impl.Rules.LeanImport.reasons_eq]
      simp only [ite_eq_left_iff, reduceCtorEq, imp_false, not_not, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff]
      tauto
  refine ⟨?_, fun s hs => ?_, fun p hp d hd => ?_⟩
  · simp only [steps, List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun p hp => ?_, ?_⟩
    · refine List.Nodup.of_map (·.2) ?_
      unfold stepsOf
      split
      · simp
      · split
        · simpa [List.map_map, Function.comp_def] using List.nodup_dedup _
        · simp
    · refine ((List.pairwise_map.1 wf).filter _).imp fun {p q} hne => ?_
      refine List.disjoint_left.2 fun x hx hy => hne ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨u, hu, he⟩ := List.mem_map.1 hy
      obtain ⟨_, -, -, _, -, rfl⟩ := mem_stepsOf.1 hs
      obtain ⟨_, -, -, _, -, rfl⟩ := mem_stepsOf.1 hu
      exact (congrArg Prod.fst he).symm
  · obtain ⟨p, hp, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨hp, ha⟩ := List.mem_filter.1 hp
    exact ⟨p, hp, hof p hp (asks.1 ha) s hs⟩
  · have ha := (Mitos.Rules.mem_derivations.1 hd).1
    obtain ⟨m, t, g, hm, hw, -, hv⟩ :=
      (Mitos.Rules.LeanImport.witness_iff h hc ha).1 ⟨d, hd, rfl, rfl⟩
    obtain ⟨hsup, rfl⟩ := witness_file hw
    exact ⟨_, List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨hp, asks.2 ha⟩,
      mem_stepsOf.2 ⟨m, hm, hsup, t, (mem_found hsup).2 hw, rfl⟩⟩, rfl, hv.symm⟩

/-! ## Coverage -/

theorem headerRead_get (S : Scan) (f : Loc) :
    (headerRead S).get f = Mitos.Modules.headerRead S f := by
  simp only [headerRead, setOf_eq, Mitos.Modules.headerRead]
  congr 1
  · rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    exact exists_congr fun p => by tauto
  · congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_filterMap, List.any_eq_true, Bool.and_eq_true]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    cases k.path <;> cases ht : k.types.all (·.any Mitos.Modules.needs.contains) <;> simp

theorem gaps_eq (cs : List Context) (S : Scan) (files : List Loc) (c : Context) :
    gaps (cs.map Impl.Rules.LeanImport.known) S files c = Mitos.Modules.gapsOf cs S files c := by
  simp only [gaps, Mitos.Modules.gapsOf, built_get, headerRead_get, Impl.Rules.LeanImport.reasons_eq,
    List.any_map, Function.comp_def, Impl.Rules.LeanImport.builds_eq]

theorem likely_eq (cs : List Context) (S : Scan) (c : Context) (about : List Loc) :
    likely (cs.map Impl.Rules.LeanImport.known) S c about = Mitos.Modules.likely cs S c about := by
  simp only [likely, Mitos.Modules.likely, Mitos.Rules.LeanImport.noContext, List.filter_filter,
    List.any_map, Function.comp_def, Impl.Rules.LeanImport.builds_eq, setOf_eq]
  congr 1
  refine List.filter_congr fun p _ => ?_
  rw [Bool.eq_iff_iff]
  have hm : ∀ m : Module, (supported m && (libs c).any fun t => t.maps m &&
      (Impl.Rules.LeanImport.known c).file (t.file m) && about.contains (t.file m)) = true ↔
      ((c.witnesses m).any fun w => about.contains w.2) = true := fun m => by
    simp only [Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨hs, t, ht, ⟨h1, h2⟩, h3⟩
      exact ⟨_, (mem_found hs).1 (List.mem_filter.2 ⟨ht, by simp [h1, h2]⟩), h3⟩
    · rintro ⟨⟨t, g⟩, hw, h3⟩
      obtain ⟨hs, rfl⟩ := witness_file hw
      obtain ⟨ht, h⟩ := List.mem_filter.1 ((mem_found hs).2 hw)
      exact ⟨hs, t, ht, by simpa using h, h3⟩
  cases moduleOf p with
  | none => simp
  | some m =>
    have := hm m
    simp only [Option.any_some, Bool.and_eq_true] at this ⊢
    tauto

theorem coverage_exact : Mitos.Modules.CoverageExact coverage := fun cs S files c about => by
  simp only [coverage, gaps_eq, likely_eq]
  exact ⟨⟨nodup_distinct _, fun _ => mem_distinct⟩, nodup_distinct _, fun _ => mem_distinct⟩

end Mitos.Proofs.Modules
