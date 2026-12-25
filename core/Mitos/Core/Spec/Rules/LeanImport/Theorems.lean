module

public import Mitos.Core.Spec.Rules.LeanImport
public import Mitos.Core.Spec.Rules.Theorems

@[expose] public section

/-!
What the rules of `Mitos.Core.Spec.Rules.LeanImport` say, against the provider rule of
`Mitos.Core.Spec.LeanProvider`. All of it is about definitions of the spec, so no program owes it and
`mitos-gate core` has no entry for it. `confirmed_iff` holds of any resolver that meets
`Mitos.Rules.Correct`.
-/

namespace Mitos.Rules.LeanImport

open Run (Placed)
open LeanProvider

/-! ## Names -/

private def At.raw : At → List Char
  | .start => []
  | .plain t => t.reverse
  | .escaped t => '«' :: t.reverse
  | .closed t => '«' :: t.reverse ++ ['»']

private def At.Ok : At → Prop
  | .start => True
  | .plain t => (Part.plain t.reverse).Ok
  | .escaped t | .closed t => '»' ∉ t

private theorem rawName_cons {a : Part} {ps : List Part} (h : ps ≠ []) :
    rawName (a :: ps) = a.raw ++ '.' :: rawName ps := by
  cases ps with
  | nil => exact absurd rfl h
  | cons b ps => rfl

private theorem decodeFrom_sound {st : At} {cs : List Char} {m : Module} (hst : st.Ok)
    (h : decodeFrom st cs = some m) :
    ∃ ps, ps ≠ [] ∧ (∀ p ∈ ps, p.Ok) ∧ rawName ps = st.raw ++ cs ∧ ps.map Part.text = m := by
  fun_induction decodeFrom st cs generalizing m with
  | case1 | case2 | case6 | case9 | case14 => simp at h
  | case3 t => exact ⟨[.plain t.reverse], by simp, by simpa using (show (Part.plain t.reverse).Ok from hst), by simp [rawName, Part.raw, At.raw],
      by simpa [Part.text] using h⟩
  | case4 t => exact ⟨[.escaped t.reverse], by simp, by simpa [Part.Ok, At.Ok] using hst,
      by simp [rawName, Part.raw, At.raw], by simpa [Part.text] using h⟩
  | case5 cs ih =>
    obtain ⟨ps, h1, h2, h3, h4⟩ := ih (by simp [At.Ok]) h
    exact ⟨ps, h1, h2, by simpa [At.raw] using h3, h4⟩
  | case7 c cs h1 h2 ih =>
    obtain ⟨ps, a1, a2, a3, a4⟩ := ih (by simp_all [At.Ok, Part.Ok]) h
    exact ⟨ps, a1, a2, by simpa [At.raw] using a3, a4⟩
  | case8 t cs ih =>
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨ps, a1, a2, a3, a4⟩ := ih trivial hn
    refine ⟨.plain t.reverse :: ps, by simp, ?_, ?_, by simp [Part.text, a4]⟩
    · simpa using ⟨hst, a2⟩
    · simp [rawName_cons a1, a3, Part.raw, At.raw]
  | case10 t c cs h1 h2 ih =>
    have hst' : (At.plain (c :: t)).Ok := by
      simp only [At.Ok, Part.Ok, List.mem_reverse, List.mem_cons, not_or] at hst h2 ⊢
      refine ⟨by simp, ?_⟩
      rintro d (rfl | hd)
      · exact ⟨h1, h2⟩
      · exact hst.2 d hd
    obtain ⟨ps, a1, a2, a3, a4⟩ := ih hst' h
    exact ⟨ps, a1, a2, by simpa [At.raw] using a3, a4⟩
  | case11 t cs ih =>
    obtain ⟨ps, a1, a2, a3, a4⟩ := ih hst h
    exact ⟨ps, a1, a2, by simpa [At.raw] using a3, a4⟩
  | case12 t c cs h1 ih =>
    obtain ⟨ps, a1, a2, a3, a4⟩ := ih (by simp_all [At.Ok, eq_comm]) h
    exact ⟨ps, a1, a2, by simpa [At.raw] using a3, a4⟩
  | case13 t cs ih =>
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨ps, a1, a2, a3, a4⟩ := ih trivial hn
    refine ⟨.escaped t.reverse :: ps, by simp, ?_, ?_, by simp [Part.text, a4]⟩
    · simpa [Part.Ok, At.Ok] using ⟨hst, a2⟩
    · simp [rawName_cons a1, a3, Part.raw, At.raw]

private theorem decodeFrom_plain {u t rest : List Char}
    (h : ∀ c ∈ u, c ≠ '.' ∧ c ≠ '«' ∧ c ≠ '»') :
    decodeFrom (.plain t) (u ++ rest) = decodeFrom (.plain (u.reverse ++ t)) rest := by
  induction u generalizing t with
  | nil => rfl
  | cons c u ih =>
    obtain ⟨h1, h2, h3⟩ := h c (by simp)
    simp [decodeFrom, h1, h2, h3, ih fun d hd => h d (by simp [hd])]

private theorem decodeFrom_escaped {u t rest : List Char} (h : '»' ∉ u) :
    decodeFrom (.escaped t) (u ++ rest) = decodeFrom (.escaped (u.reverse ++ t)) rest := by
  induction u generalizing t with
  | nil => rfl
  | cons c u ih =>
    simp only [List.mem_cons, not_or] at h
    simp [decodeFrom, Ne.symm h.1, ih h.2]

private theorem decodeFrom_part {a : Part} (h : a.Ok) (rest : List Char) :
    decodeFrom .start a.raw = some [a.text] ∧
      decodeFrom .start (a.raw ++ '.' :: rest) = (decodeFrom .start rest).map (a.text :: ·) := by
  cases a with
  | plain t =>
    obtain ⟨hne, hc⟩ := h
    cases t with
    | nil => exact absurd rfl hne
    | cons c t =>
      obtain ⟨h1, h2, h3⟩ := hc c (by simp)
      have ht : ∀ d ∈ t, d ≠ '.' ∧ d ≠ '«' ∧ d ≠ '»' := fun d hd => hc d (by simp [hd])
      have e := decodeFrom_plain (t := [c]) (rest := []) ht
      have e' := decodeFrom_plain (t := [c]) (rest := '.' :: rest) ht
      rw [List.append_nil] at e
      simp [Part.raw, Part.text, decodeFrom, h1, h2, h3, e, e']
  | escaped t =>
    have e := decodeFrom_escaped (t := []) (rest := ['»']) h
    have e' := decodeFrom_escaped (t := []) (rest := '»' :: '.' :: rest) h
    simp [Part.raw, Part.text, decodeFrom, e, e']

/-- **The name as written gives its parts**, and `«x.y»` is one part. -/
theorem decode_rawName {ps : List Part} (hne : ps ≠ []) (h : ∀ p ∈ ps, p.Ok) :
    decode (String.ofList (rawName ps)) = some (ps.map Part.text) := by
  rw [decode, String.toList_ofList]
  induction ps with
  | nil => exact absurd rfl hne
  | cons a ps ih =>
    have ha := h a (by simp)
    cases ps with
    | nil => simpa [rawName] using (decodeFrom_part ha []).1
    | cons b ps =>
      rw [rawName_cons (by simp), (decodeFrom_part ha _).2,
        ih (by simp) fun p hp => h p (by simp [hp])]
      rfl

/-- Nothing else decodes. -/
theorem decode_eq_some_iff {s : String} {m : Module} :
    decode s = some m ↔
      ∃ ps, ps ≠ [] ∧ (∀ p ∈ ps, p.Ok) ∧ String.ofList (rawName ps) = s ∧ ps.map Part.text = m := by
  constructor
  · intro h
    obtain ⟨ps, h1, h2, h3, h4⟩ := decodeFrom_sound (st := .start) trivial h
    exact ⟨ps, h1, h2, by simp [h3, At.raw], h4⟩
  · rintro ⟨ps, h1, h2, rfl, rfl⟩
    exact decode_rawName h1 h2

/-! ## Files -/

theorem segments_ne_nil (cs : List Char) : segments cs ≠ [] := by
  cases cs with
  | nil => simp [segments]
  | cons c cs => simp only [segments]; split <;> simp [segments_ne_nil cs]

private theorem segments_append {a rest : List Char} (h : '/' ∉ a) :
    segments a = [a] ∧ segments (a ++ '/' :: rest) = a :: segments rest := by
  induction a with
  | nil => simp [segments]
  | cons c a ih =>
    simp only [List.mem_cons, not_or] at h
    simp [segments, Ne.symm h.1, ih h.2]

theorem segments_joined {ps : List String} (hne : ps ≠ []) (h : ∀ a ∈ ps, '/' ∉ a.toList) :
    (segments (joined ps)).map String.ofList = ps := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons a ps ih =>
    have ha := h a (by simp)
    cases ps with
    | nil => simp [joined, (segments_append (rest := []) ha).1]
    | cons b ps =>
      simp [joined, (segments_append ha).2, ih (by simp) fun p hp => h p (by simp [hp])]

/-- The path in an answer names one file. -/
theorem fileValue_inj {f g : Loc} (hf : Plain f) (hg : Plain g) (h : fileValue f = fileValue g) :
    f = g := by
  obtain ⟨r, p⟩ := f
  obtain ⟨r', p'⟩ := g
  simp only [fileValue, Value.file.injEq] at h
  have hp : joined p = joined p' := by simpa using congrArg String.toList h.2
  have e := segments_joined hf.1 hf.2
  have e' := segments_joined hg.1 hg.2
  dsimp only at e e'
  rw [Loc.mk.injEq]
  exact ⟨h.1, by rw [← e, hp, e']⟩

/-- An observation at the path of an answer is in that file. -/
theorem fileOf_eq {p : Placed} {f : Loc} (hf : Plain f) (h : fileValue f = .file p.repo p.path) :
    fileOf p = f := by
  obtain ⟨r, q⟩ := f
  simp only [fileValue, Value.file.injEq] at h
  rw [fileOf, ← h.1, ← h.2, String.toList_ofList, segments_joined hf.1 hf.2]

/-! ## The table is well formed -/

private theorem mem_rules {cs : List Context} {q : Question} {r : Rule} :
    r ∈ (table cs).rules q ↔ ∃ c ∈ cs, q = .provider c.name ∧ ∃ t ∈ libs c, r = rule c t := by
  cases q
  case provider n =>
    simp only [table, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map,
      Question.provider.injEq]
    exact ⟨fun ⟨c, ⟨h, hn⟩, t, ht, e⟩ => ⟨c, h, hn.symm, t, ht, e.symm⟩,
      fun ⟨c, h, hn, t, ht, e⟩ => ⟨c, ⟨h, hn.symm⟩, t, ht, e.symm⟩⟩
  all_goals simp [table]

private theorem mem_debts {cs : List Context} {q : Question} {d : Debt} :
    d ∈ (table cs).debts q ↔ ∃ c ∈ cs, q = .provider c.name ∧ d = unsettled c := by
  cases q
  case provider n =>
    simp only [table, List.mem_map, List.mem_filter, beq_iff_eq, Question.provider.injEq]
    exact ⟨fun ⟨c, ⟨h, hn⟩, e⟩ => ⟨c, h, hn.symm, e.symm⟩, fun ⟨c, h, hn, e⟩ => ⟨c, ⟨h, hn.symm⟩, e.symm⟩⟩
  all_goals simp [table]

/-- Every rule and every debt has one step, so no step after the subject could be hidden by a gap. -/
private theorem paths_single {cs : List Context} {q : Question} {steps : List Step}
    (h : steps ∈ (table cs).paths q) : ∃ st, steps = [st] := by
  simp only [Table.paths, List.mem_append, List.mem_map] at h
  rcases h with ⟨r, hr, rfl⟩ | ⟨d, hd, rfl⟩
  · obtain ⟨c, -, -, t, -, rfl⟩ := mem_rules.1 hr
    exact ⟨_, rfl⟩
  · obtain ⟨c, -, -, rfl⟩ := mem_debts.1 hd
    exact ⟨_, rfl⟩

/-- **The table is well formed.** Over all contexts, a rule's name and parameters name one rule. -/
theorem table_ok {cs : List Context} (h : Valid cs) : (table cs).Ok where
  rule_unique q := by
    cases q
    case provider n =>
      simp only [table, List.map_flatMap, List.map_map]
      refine List.nodup_flatMap.2 ⟨fun c hc => ?_, ?_⟩
      · refine List.Nodup.of_map (fun x : String × List String => (x.2.getD 1 "", x.2.getD 2 "")) ?_
        simpa [List.map_map, Function.comp_def, rule] using h.targets c (List.mem_filter.1 hc).1
      · refine ((List.pairwise_map.1 h.names).filter _).imp fun {c c'} hne => ?_
        simp only [Function.onFun, List.disjoint_left, List.mem_map, Function.comp_apply]
        rintro x ⟨t, -, rfl⟩ ⟨t', -, e⟩
        simp only [rule, Prod.mk.injEq, List.cons.injEq, true_and] at e
        exact hne e.1.symm
    all_goals simp [table]
  rule_question q q' r hr r' hr' _ hp := by
    obtain ⟨c, -, rfl, t, -, rfl⟩ := mem_rules.1 hr
    obtain ⟨c', -, rfl, t', -, rfl⟩ := mem_rules.1 hr'
    simp only [rule, List.cons.injEq] at hp
    rw [hp.1]
  rests_trans := by simp [table]
  rests_irrefl := by simp [table]
  gaps_named q steps hs st hst := by
    obtain ⟨st', rfl⟩ := paths_single hs
    simp at hst
  roles_right q steps hs st hst := by
    obtain ⟨st', rfl⟩ := paths_single hs
    simp at hst
  dependency_ident s h := by simp [table] at h
  dependency_value r hr := by simp [table] at hr

/-! ## Witnesses -/

theorem asks_iff {cs : List Context} (h : Valid cs) {c : Context} (hc : c ∈ cs) {s : Placed} :
    (table cs).asks (.provider c.name) s = true ↔ isImport s = true ∧ c.builds (fileOf s) = true := by
  simp only [table, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => ⟨fun ⟨c', hc', hn, hb⟩ => ?_, fun hb => ⟨c, hc, rfl, hb⟩⟩
  rwa [← List.inj_on_of_nodup_map h.names hc' hc hn]

private theorem isImport_iff {s : Placed} :
    isImport s = true ↔ s.gap = false ∧ s.obs.type = "lean.import" := by simp [isImport]

private theorem mem_derivations_iff {cs : List Context} (h : Valid cs) {c : Context} (hc : c ∈ cs)
    {ps : List Placed} {s : Placed} {d : Derivation} :
    d ∈ derivations (table cs) ps (.provider c.name) s ↔
      (table cs).asks (.provider c.name) s = true ∧
        ∃ m t, moduleOf s = some m ∧ (t, t.file m) ∈ c.witnesses m ∧ d = ⟨rule c t, [s]⟩ := by
  rw [mem_derivations]
  refine and_congr_right fun ha => ?_
  obtain ⟨hg, ht⟩ := isImport_iff.1 ((asks_iff h hc).1 ha).1
  obtain ⟨r, ch⟩ := d
  constructor
  · rintro ⟨hr, hch⟩
    obtain ⟨c', hc', hn, t, -, rfl⟩ := mem_rules.1 hr
    obtain rfl : c = c' := List.inj_on_of_nodup_map h.names hc hc' (by simpa using hn)
    simp only [rule, chainsAt, extend] at hch
    split at hch
    · next hk =>
      simp only [Step.takes, Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hk
      obtain ⟨m, hm, hw⟩ := hk.2
      exact ⟨m, t, hm, hw, by simpa using hch⟩
    · simp at hch
  · rintro ⟨m, t, hm, hw, he⟩
    obtain ⟨rfl, rfl⟩ := Derivation.mk.inj he
    obtain ⟨h1, h2, -, -⟩ := Context.mem_witnesses.1 hw
    refine ⟨mem_rules.2 ⟨c, hc, rfl, t, List.mem_filter.2 ⟨h1, h2⟩, rfl⟩, ?_⟩
    simp [rule, chainsAt, extend, Step.takes, Step.joins, hg, ht, hm, hw]

private theorem value_rule {c : Context} {t : Target} {s : Placed} {m : Module}
    (hm : moduleOf s = some m) : (rule c t).value [s] = fileValue (t.file m) := by
  simp [rule, hm]

private theorem file_of_witness {c : Context} {m : Module} {t : Target} {g : Loc}
    (h : (t, g) ∈ c.witnesses m) : g = t.file m :=
  (Target.moduleOf_eq_some.1 (Context.mem_witnesses.1 h).2.2.2).2.2

/-- **The answers are the witnesses of the provider rule**, one for each library and its file, and
each rests on the import alone. -/
theorem witness_iff {cs : List Context} (h : Valid cs) {c : Context} (hc : c ∈ cs) {ps : List Placed}
    {s : Placed} (hs : (table cs).asks (.provider c.name) s = true) {k : Key} {v : Value} :
    (∃ d ∈ derivations (table cs) ps (.provider c.name) s, d.key = k ∧ d.value = v) ↔
      ∃ m t g, moduleOf s = some m ∧ (t, g) ∈ c.witnesses m ∧
        k = ⟨"lean.import", [c.name, t.package, t.name], [s.id]⟩ ∧ v = fileValue g := by
  constructor
  · rintro ⟨d, hd, rfl, rfl⟩
    obtain ⟨-, m, t, hm, hw, rfl⟩ := (mem_derivations_iff h hc).1 hd
    exact ⟨m, t, _, hm, hw, rfl, value_rule hm⟩
  · rintro ⟨m, t, g, hm, hw, rfl, rfl⟩
    obtain rfl := file_of_witness hw
    exact ⟨_, (mem_derivations_iff h hc).2 ⟨hs, m, t, hm, hw, rfl⟩, rfl, value_rule hm⟩

/-! ## Confirmed answers -/

private theorem gapsAt_eq_nil_iff {cs : List Context} {S : Scan} (hr : Reported cs S) {c : Context}
    (hc : c ∈ cs) {s : Placed} (hs : (table cs).asks (.provider c.name) s = true) :
    gapsAt (table cs) S (.provider c.name) s = [] ↔ c.closed = true := by
  have hp : ∀ g, ((table cs).paths (.provider c.name)).any
      (fun steps => reachesAt S.placed g steps s) = false := by
    intro g
    refine List.any_eq_false.2 fun steps hst => ?_
    obtain ⟨st, rfl⟩ := paths_single hst
    simp [reachesAt, reaches]
  rw [← Bool.not_eq_false, ← hr c hc]
  simp only [gapsAt, hs, ite_true, hp, Bool.or_false, List.filter_eq_nil_iff, Scan.gaps,
    List.mem_append, List.mem_map, not_exists, not_and]
  constructor
  · intro hn i hi hq
    exact hn (.question i) (.inr ⟨i, hi, rfl⟩) (by simp [hq])
  · rintro hn g ((⟨p, -, rfl⟩ | ⟨k, -, rfl⟩) | ⟨i, hi, rfl⟩)
    · simp
    · simp
    · simpa using hn i hi

private theorem unlinkedAt_eq_nil_iff {cs : List Context} (h : Valid cs) {c : Context} (hc : c ∈ cs)
    {ps : List Placed} {s : Placed} (hs : (table cs).asks (.provider c.name) s = true) :
    unlinkedAt (table cs) ps (.provider c.name) s = [] ↔ reasons c s = [] := by
  obtain ⟨hg, ht⟩ := isImport_iff.1 ((asks_iff h hc).1 hs).1
  have key : (unsettled c).unlinked ps s = [] ↔ reasons c s = [] := by
    by_cases hr : reasons c s = [] <;>
      simp [Debt.unlinked, unsettled, chainsAt, extend, Step.takes, Step.joins, hg, ht, hr]
  simp only [unlinkedAt, hs, ite_true, List.flatMap_eq_nil_iff, mem_debts]
  rw [← key]
  refine ⟨fun hn => hn _ ⟨c, hc, rfl, rfl⟩, ?_⟩
  rintro hn d ⟨c', hc', he, rfl⟩
  rwa [← List.inj_on_of_nodup_map h.names hc hc' (by simpa using he)]

private theorem outcome_eq_one_iff {c : Context} {m : Module} :
    c.outcome m = .one ↔ c.witnesses m ≠ [] ∧ ∃ f, ∀ w ∈ c.witnesses m, w.2 = f := by
  have hd : ∀ x, x ∈ ((c.witnesses m).map (·.2)).dedup ↔ ∃ w ∈ c.witnesses m, w.2 = x := by simp
  have hn := List.nodup_dedup ((c.witnesses m).map (·.2))
  unfold Context.outcome
  split
  · next h => simp_all
  · next f h =>
    simp only [h, List.mem_singleton] at hd
    simp only [true_iff]
    exact ⟨fun h0 => by simpa [h0] using hd f, f, fun w hw => (hd w.2).2 ⟨w, hw, rfl⟩⟩
  · next h1 h2 =>
    simp only [reduceCtorEq, false_iff, not_and]
    rintro _ ⟨f, hf⟩
    match hl : ((c.witnesses m).map (·.2)).dedup with
    | [] => exact h1 hl
    | [a] => exact h2 a hl
    | a :: b :: l =>
      rw [hl] at hd hn
      obtain ⟨w, hw, rfl⟩ := (hd a).1 (by simp)
      obtain ⟨w', hw', rfl⟩ := (hd b).1 (by simp)
      simp [hf w hw, hf w' hw'] at hn

/-- An answer is there and nothing speaks against it, apart from who reported the import, exactly when
the provider rule says that the evidence leaves one file. -/
theorem supported_iff {cs : List Context} (h : Valid cs) {S : Scan} (hr : Reported cs S) {c : Context}
    (hc : c ∈ cs) {s : Placed} (hs : (table cs).asks (.provider c.name) s = true) :
    (derivations (table cs) S.placed (.provider c.name) s ≠ [] ∧
        Supported (table cs) S (.provider c.name) s) ↔
      ∃ m, moduleOf s = some m ∧ (c.answer m).unique = true := by
  have hrest : (table cs).restsOn (.provider c.name) = [] := rfl
  simp only [Supported, Clear, gapsAt_eq_nil_iff hr hc hs, unlinkedAt_eq_nil_iff h hc hs, hrest,
    List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨hne, ⟨v, hv⟩, hcl, hre⟩
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨-, m, t, hm, hw, rfl⟩ := (mem_derivations_iff h hc).1 hd
    refine ⟨m, hm, ?_⟩
    simp only [Context.answer, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff]
    refine ⟨⟨outcome_eq_one_iff.2 ⟨List.ne_nil_of_mem hw, t.file m, ?_⟩, by simpa [reasons, hm] using hre⟩,
      hcl⟩
    rintro ⟨u, g⟩ hg
    obtain rfl := file_of_witness hg
    have e1 := hv _ ((mem_derivations_iff h hc).2 ⟨hs, m, u, hm, hg, rfl⟩)
    have e2 := hv _ hd
    simp only [Derivation.value, value_rule hm] at e1 e2
    exact fileValue_inj (h.files c hc _ (Context.mem_witnesses.1 hg).2.2.1)
      (h.files c hc _ (Context.mem_witnesses.1 hw).2.2.1) (e1.trans e2.symm)
  · rintro ⟨m, hm, hu⟩
    simp only [Context.answer, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hu
    obtain ⟨⟨ho, hre⟩, hcl⟩ := hu
    obtain ⟨hne, f, hf⟩ := outcome_eq_one_iff.1 ho
    obtain ⟨⟨t, g⟩, hw⟩ := List.exists_mem_of_ne_nil _ hne
    obtain rfl := file_of_witness hw
    refine ⟨List.ne_nil_of_mem ((mem_derivations_iff h hc).2 ⟨hs, m, t, hm, hw, rfl⟩),
      ⟨fileValue f, ?_⟩, hcl, by simpa [reasons, hm] using hre⟩
    intro d hd
    obtain ⟨-, m', u, hm', hg, rfl⟩ := (mem_derivations_iff h hc).1 hd
    obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
    rw [Derivation.value, value_rule hm, ← hf _ hg]

/-- **What a confirmed answer means.** For any resolver that meets its obligations, an answer is
confirmed exactly when the provider rule calls it unique and no AI reported the import.
`Context.unique_sound` says what unique means. -/
theorem confirmed_iff {p : Programs} (hp : Correct p) {cs : List Context} (h : Valid cs) {S : Scan}
    (wf : S.WellFormed) (hr : Reported cs S) {c : Context} (hc : c ∈ cs) {f : Finding}
    (hf : f ∈ p.resolve (table cs) S (.provider c.name)) {s : Placed} (hs : f.About S s)
    {a : Answer} (ha : a ∈ f.answers) :
    a.status = .confirmed ↔
      s.origin.isAI = false ∧ ∃ m, moduleOf s = some m ∧ (c.answer m).unique = true := by
  have hT := table_ok h
  obtain ⟨d, hd, hk, -⟩ := hp .resolve_sound _ _ _ hT wf f hf s hs a ha
  have hq := (mem_derivations.1 hd).1
  have has := hp .resolve_assumptions_exact _ _ _ hT wf f hf s hs a ha d hd hk
  have ho : d.origins = [s.origin] := by
    obtain ⟨-, m, t, -, -, rfl⟩ := (mem_derivations_iff h hc).1 hd
    rfl
  rw [hp .resolve_status_honest _ _ _ hT wf f hf s hs a ha, ← supported_iff h hr hc hq]
  simp [has, ho, List.ne_nil_of_mem hd]

/-- `incomplete` is what a scan has to report. -/
theorem openings_eq_nil_iff {c : Context} : openings c = [] ↔ c.closed = true := by
  simp only [openings, Context.closed, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, Bool.and_eq_true, List.all_eq_true]
  cases c.complete <;> cases linked c.packages <;> simp

theorem reported_incomplete {cs : List Context} (h : Valid cs) {S : Scan}
    (hS : S.incomplete = incomplete cs) : Reported cs S := by
  intro c hc
  rw [← Bool.not_eq_true, ← openings_eq_nil_iff, hS]
  simp only [incomplete, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c', hc', w, hw, rfl⟩, hn⟩
    obtain rfl : c' = c := List.inj_on_of_nodup_map h.names hc' hc (by simpa using hn)
    exact List.ne_nil_of_mem hw
  · intro hne
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨_, ⟨c, hc, w, hw, rfl⟩, rfl⟩

/-! ## Reasons and imports without an answer -/

/-- **The reasons are those of the provider rule** for the module that the name spells, and an import
without a witness has one. -/
theorem reasons_iff {cs : List Context} (h : Valid cs) {c : Context} (hc : c ∈ cs) {ps : List Placed}
    {s : Placed} (hs : (table cs).asks (.provider c.name) s = true) :
    (∀ m, moduleOf s = some m → reasons c s = c.reasons m) ∧
      (derivations (table cs) ps (.provider c.name) s = [] → reasons c s ≠ []) := by
  refine ⟨fun m hm => by simp [reasons, hm], fun hn => ?_⟩
  cases hm : moduleOf s with
  | none => simp [reasons, hm]
  | some m =>
    simp only [reasons, hm, Option.map_some, Option.getD_some]
    refine Context.reasons_ne_nil (List.eq_nil_iff_forall_not_mem.2 fun ⟨t, g⟩ hw => ?_)
    obtain rfl := file_of_witness hw
    exact List.eq_nil_iff_forall_not_mem.1 hn _ ((mem_derivations_iff h hc).2 ⟨hs, m, t, hm, hw, rfl⟩)

/-- **No import is dropped.** Each has a question in some context or a `noContext` record, and never
both. -/
theorem no_context {cs : List Context} (h : Valid cs) {ps : List Placed} {s : Placed} (hs : s ∈ ps)
    (hi : isImport s = true) :
    (∃ c ∈ cs, (table cs).asks (.provider c.name) s = true) ↔ s ∉ noContext cs ps := by
  have : (∃ c ∈ cs, (table cs).asks (.provider c.name) s = true) ↔
      ∃ c ∈ cs, c.builds (fileOf s) = true :=
    exists_congr fun c => and_congr_right fun hc => by simp [asks_iff h hc, hi]
  rw [this]
  simp [noContext, hs, hi]

/-- The record holds those imports and nothing else. -/
theorem mem_noContext_iff {cs : List Context} {ps : List Placed} {s : Placed} :
    s ∈ noContext cs ps ↔ s ∈ ps ∧ isImport s = true ∧ ∀ c ∈ cs, c.builds (fileOf s) = false := by
  simp [noContext]

/-- **A file with a header gap has no witness**, when the model keeps its gaps alone. -/
theorem gap_supports_none {cs : List Context} {ps : List Placed} (h : GapsAlone ps) {g s : Placed}
    (hg : g ∈ ps) (hgap : g.obs.type ∈ headerGaps) (hs : s ∈ ps) (hf : fileOf s = fileOf g)
    (q : Question) : derivations (table cs) ps q s = [] := by
  have ht := h g hg hgap s hs hf
  have : (table cs).asks q s = false := by cases q <;> simp [table, isImport, ht]
  simp [derivations, this]

/-! ## A file that disappears -/

private theorem witnesses_without {c : Context} {f : Loc} {m : Module} {t : Target} {g : Loc} :
    (t, g) ∈ (without f c).witnesses m ↔ (t, g) ∈ c.witnesses m ∧ g ≠ f := by
  simp only [Context.mem_witnesses, without, Context.targets, List.mem_filter, bne_iff_ne]
  tauto

theorem valid_without {cs : List Context} (h : Valid cs) (f : Loc) : Valid (cs.map (without f)) where
  names := by simpa [without, Function.comp_def] using h.names
  targets c' h' := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h'
    exact h.targets c hc
  files c' h' g hg := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h'
    exact h.files c hc g (List.mem_filter.1 hg).1

/-- **Without a file, the answers are those that name another file.** None is new. The import itself
is in a file that stays. -/
theorem file_withdrawn {cs : List Context} (h : Valid cs) {f : Loc} (hf : Plain f) {c : Context}
    (hc : c ∈ cs) {ps : List Placed} {s : Placed} (hs : fileOf s ≠ f) {k : Key} {v : Value} :
    (∃ d ∈ derivations (table (cs.map (without f))) ps (.provider c.name) s, d.key = k ∧ d.value = v) ↔
      (∃ d ∈ derivations (table cs) ps (.provider c.name) s, d.key = k ∧ d.value = v) ∧
        v ≠ fileValue f := by
  have h' := valid_without h f
  have hc' : without f c ∈ cs.map (without f) := List.mem_map_of_mem hc
  have hb : (without f c).builds (fileOf s) = c.builds (fileOf s) := by
    simp [Context.builds, without, Context.targets, hs]
  have ha : (table (cs.map (without f))).asks (.provider c.name) s = true ↔
      (table cs).asks (.provider c.name) s = true := by
    rw [asks_iff h hc, ← hb]; exact asks_iff h' hc'
  by_cases hq : (table cs).asks (.provider c.name) s = true
  · rw [witness_iff h hc hq]
    refine (witness_iff h' hc' (ha.2 hq)).trans ?_
    constructor
    · rintro ⟨m, t, g, hm, hw, hk, rfl⟩
      obtain ⟨hw, hne⟩ := witnesses_without.1 hw
      exact ⟨⟨m, t, g, hm, hw, hk, rfl⟩, fun he =>
        hne (fileValue_inj (h.files c hc g (Context.mem_witnesses.1 hw).2.2.1) hf he)⟩
    · rintro ⟨⟨m, t, g, hm, hw, hk, rfl⟩, hne⟩
      exact ⟨m, t, g, hm, witnesses_without.2 ⟨hw, fun he => hne (he ▸ rfl)⟩, hk, rfl⟩
  · have hq' := mt ha.1 hq
    simp [derivations, hq, hq']

end Mitos.Rules.LeanImport
