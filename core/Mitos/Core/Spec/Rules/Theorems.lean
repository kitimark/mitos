module

public import Mitos.Core.Spec.Rules.Obligation

@[expose] public section

/-! What the definitions of `Mitos.Core.Spec.Rules` give, and what follows from the obligations. -/

namespace Mitos.Rules

open Run (Placed)

/-! ## Chains -/

/-- A chain of `steps`, one observation at a time. -/
theorem mem_extend_cons {ps : List Placed} {st : Step} {rest : List Step} {c d : List Placed} :
    d ∈ extend ps (st :: rest) c ↔ ∃ p ∈ ps, st.takes c p = true ∧ d ∈ extend ps rest (c ++ [p]) := by
  simp [extend, and_assoc]

theorem mem_extend_nil {ps c d : List Placed} : d ∈ extend ps [] c ↔ d = c := by simp [extend]

theorem mem_extend_append {ps : List Placed} {xs ys : List Step} {c d : List Placed} :
    d ∈ extend ps (xs ++ ys) c ↔ ∃ m ∈ extend ps xs c, d ∈ extend ps ys m := by
  induction xs generalizing c with
  | nil => simp [extend]
  | cons x xs ih => simp only [List.cons_append, mem_extend_cons, ih]; grind

theorem mem_chainsAt {ps : List Placed} {st : Step} {rest : List Step} {p : Placed}
    {d : List Placed} :
    d ∈ chainsAt ps (st :: rest) p ↔ st.takes [] p = true ∧ d ∈ extend ps rest [p] := by
  simp only [chainsAt]; split <;> simp_all

/-- A chain of a longer rule goes on from one of its first part. -/
theorem mem_chainsAt_append {ps : List Placed} {xs ys : List Step} {p : Placed} {d : List Placed}
    (hx : xs ≠ []) : d ∈ chainsAt ps (xs ++ ys) p ↔ ∃ m ∈ chainsAt ps xs p, d ∈ extend ps ys m := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hx
  simp only [List.cons_append, mem_chainsAt, mem_extend_append]
  grind

theorem extend_length {ps : List Placed} {steps : List Step} {c d : List Placed}
    (h : d ∈ extend ps steps c) : d.length = c.length + steps.length := by
  induction steps generalizing c with
  | nil => simp_all [extend]
  | cons st rest ih =>
    obtain ⟨p, -, -, hp⟩ := mem_extend_cons.1 h
    have := ih hp
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega

theorem extend_prefix {ps : List Placed} {steps : List Step} {c d : List Placed}
    (h : d ∈ extend ps steps c) : ∃ e, d = c ++ e ∧ ∀ p ∈ e, p ∈ ps := by
  induction steps generalizing c with
  | nil => exact ⟨[], by simpa [extend] using h, by simp⟩
  | cons st rest ih =>
    simp only [extend, List.mem_flatMap, List.mem_filter] at h
    obtain ⟨p, ⟨hp, -⟩, h⟩ := h
    obtain ⟨e, rfl, he⟩ := ih h
    exact ⟨p :: e, by simp, by simpa [hp] using he⟩

theorem chainsAt_head {ps : List Placed} {steps : List Step} {s : Placed} {c : List Placed}
    (h : c ∈ chainsAt ps steps s) : ∃ e, c = s :: e ∧ ∀ p ∈ e, p ∈ ps := by
  cases steps with
  | nil => simp [chainsAt] at h
  | cons st rest =>
    simp only [chainsAt] at h
    split at h
    · simpa using extend_prefix h
    · simp at h

theorem mem_derivations {T : Table} {ps : List Placed} {q : Question} {s : Placed}
    {d : Derivation} : d ∈ derivations T ps q s ↔
      T.asks q s = true ∧ d.rule ∈ T.rules q ∧ d.chain ∈ chainsAt ps d.rule.steps s := by
  obtain ⟨r, c⟩ := d
  by_cases h : T.asks q s = true
  · simp only [derivations, h, ite_true, List.mem_flatMap, List.mem_map, Derivation.mk.injEq,
      true_and]
    exact ⟨fun ⟨r', hr, c', hc, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hr, hc⟩, fun ⟨hr, hc⟩ => ⟨r, hr, c, hc, rfl, rfl⟩⟩
  · simp [derivations, h]

/-- The support of an answer starts at its subject. -/
theorem support_head {T : Table} {ps : List Placed} {q : Question} {s : Placed} {d : Derivation}
    (h : d ∈ derivations T ps q s) : ∃ is, d.key.support = s.id :: is := by
  obtain ⟨e, he, -⟩ := chainsAt_head (mem_derivations.1 h).2.2
  exact ⟨ids e, by simp [Derivation.key, Rule.key, ids, he]⟩

theorem chain_mem {T : Table} {ps : List Placed} {q : Question} {s : Placed} {d : Derivation}
    (hs : s ∈ ps) (h : d ∈ derivations T ps q s) : ∀ p ∈ d.chain, p ∈ ps := by
  obtain ⟨e, he, hm⟩ := chainsAt_head (mem_derivations.1 h).2.2
  rw [he]
  simpa [hs] using hm

/-! ### Fewer observations -/

/-- A chain that stays among fewer observations is a chain there, and a chain there was one before.
Each step looks at its own chain only, so nothing new appears. -/
theorem mem_extend_filter {ps : List Placed} {k : Placed → Bool} {steps : List Step}
    {c d : List Placed} (hc : ∀ p ∈ c, k p = true) :
    d ∈ extend (ps.filter k) steps c ↔ d ∈ extend ps steps c ∧ ∀ p ∈ d, k p = true := by
  induction steps generalizing c with
  | nil =>
    simp only [extend, List.mem_singleton]
    exact ⟨fun h => ⟨h, h ▸ hc⟩, And.left⟩
  | cons st rest ih =>
    simp only [extend, List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨p, ⟨⟨hp, hk⟩, ht⟩, h⟩
      obtain ⟨h1, h2⟩ := (ih (by simpa [or_imp, forall_and, hk] using hc)).1 h
      exact ⟨⟨p, ⟨hp, ht⟩, h1⟩, h2⟩
    · rintro ⟨⟨p, ⟨hp, ht⟩, h⟩, hd⟩
      obtain ⟨e, he, -⟩ := extend_prefix h
      have hk : k p = true := hd p (by simp [he])
      exact ⟨p, ⟨⟨hp, hk⟩, ht⟩, (ih (by simpa [or_imp, forall_and, hk] using hc)).2 ⟨h, hd⟩⟩

theorem mem_derivations_filter {T : Table} {ps : List Placed} {k : Placed → Bool} {q : Question}
    {s : Placed} (hs : k s = true) {d : Derivation} :
    d ∈ derivations T (ps.filter k) q s ↔
      d ∈ derivations T ps q s ∧ ∀ p ∈ d.chain, k p = true := by
  simp only [mem_derivations, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases h : d.rule.steps with
  | nil => simp [chainsAt]
  | cons st rest =>
    by_cases ht : st.takes [] s = true
    · simpa [chainsAt, ht] using mem_extend_filter (by simpa using hs)
    · simp [chainsAt, ht]

/-! ### Keys -/

theorem Scan.WellFormed.eq_of_id {S : Scan} (wf : S.WellFormed) {p p' : Placed}
    (hp : p ∈ S.placed) (hp' : p' ∈ S.placed) (h : p.id = p'.id) : p = p' :=
  List.inj_on_of_nodup_map wf hp hp' h

theorem ids_inj {S : Scan} (wf : S.WellFormed) {c d : List Placed} (hc : ∀ p ∈ c, p ∈ S.placed)
    (hd : ∀ p ∈ d, p ∈ S.placed) (h : ids c = ids d) : c = d := by
  induction c generalizing d with
  | nil => cases d with
    | nil => rfl
    | cons p d => simp [ids] at h
  | cons p c ih =>
    cases d with
    | nil => simp [ids] at h
    | cons p' d =>
      simp only [ids, List.map_cons, List.cons.injEq] at h
      rw [wf.eq_of_id (hc p (by simp)) (hd p' (by simp)) h.1,
        ih (fun x hx => hc x (by simp [hx])) (fun x hx => hd x (by simp [hx])) h.2]

/-- A key names one subject, one rule and one chain. -/
theorem key_inj {T : Table} {S : Scan} (hT : T.Ok) (wf : S.WellFormed) {q : Question}
    {s s' : Placed} (hs : s ∈ S.placed) (hs' : s' ∈ S.placed) {d d' : Derivation}
    (h : d ∈ derivations T S.placed q s) (h' : d' ∈ derivations T S.placed q s')
    (hk : d.key = d'.key) : s = s' ∧ d = d' := by
  have hc : d.chain = d'.chain :=
    ids_inj wf (chain_mem hs h) (chain_mem hs' h') (congrArg Key.support hk)
  have hr : d.rule = d'.rule :=
    List.inj_on_of_nodup_map (hT.rule_unique q) (mem_derivations.1 h).2.1 (mem_derivations.1 h').2.1
      (Prod.ext (congrArg Key.rule hk) (congrArg Key.param hk))
  obtain ⟨e, he, -⟩ := chainsAt_head (mem_derivations.1 h).2.2
  obtain ⟨e', he', -⟩ := chainsAt_head (mem_derivations.1 h').2.2
  refine ⟨(List.cons.inj (he.symm.trans (hc.trans he'))).1, ?_⟩
  obtain ⟨r, c⟩ := d
  obtain ⟨r', c'⟩ := d'
  dsimp only at hr hc
  rw [hr, hc]

/-! ### A chain from its key -/

theorem chainOf_key {S : Scan} (wf : S.WellFormed) {k : Key} {c : List Placed}
    (hc : ∀ p ∈ c, p ∈ S.placed) (h : k.support = ids c) : chainOf S.placed k = some c := by
  rw [chainOf, h, ids, Run.mapM_eq_some_iff, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  have hs : (S.placed.find? (·.id == p.id)).isSome := List.find?_isSome.2 ⟨p, hc p hp, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have hid : x.id = p.id := by simpa using List.find?_some hx
  simp only [Function.comp_apply, hx]
  rw [wf.eq_of_id (List.mem_of_find?_eq_some hx) (hc p hp) hid]

/-- A key gives back the chain of its derivation. -/
theorem chainOf_derivation {T : Table} {S : Scan} (wf : S.WellFormed) {q : Question} {s : Placed}
    (hs : s ∈ S.placed) {d : Derivation} (h : d ∈ derivations T S.placed q s) :
    chainOf S.placed d.key = some d.chain :=
  chainOf_key wf (chain_mem hs h) rfl

/-- Every dependency answer is an edge, from the repository of its subject to that of the provider
that its value names. -/
theorem edgeOf_derivation {T : Table} {S : Scan} (hT : T.Ok) (wf : S.WellFormed) {s : Placed}
    (hs : s ∈ S.placed) {d : Derivation} (h : d ∈ derivations T S.placed .dependency s) {a : Answer}
    (ha : a.key = d.key) :
    ∃ e, edgeOf S.placed a = some e ∧ e.key = a.key ∧ e.requiringRepo = s.repo ∧
      some e.ident = s.ident ∧ e.scope = s.scope ∧
      ∃ p ∈ S.placed, e.providingRepo = p.repo ∧ d.value = .occurrence p.id := by
  obtain ⟨hq, hr, hc⟩ := mem_derivations.1 h
  obtain ⟨c, he, -⟩ := chainsAt_head hc
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (hT.dependency_ident s hq)
  have hne : d.chain ≠ [] := by simp [he]
  refine ⟨{ requiringRepo := s.repo, providingRepo := (d.chain.getLast hne).repo, ident := i
            scope := s.scope, key := a.key, assumes := a.assumes, status := a.status
            through := d.chain.tail.dropLast.map (·.repo) }, ?_, rfl, rfl, hi.symm, rfl,
    d.chain.getLast hne, chain_mem hs h _ (List.getLast_mem hne), rfl, ?_⟩
  · simp only [edgeOf, ha, chainOf_derivation wf hs h, Option.bind_eq_bind, Option.bind_some]
    rw [show d.chain.head? = some s by simp [he], List.getLast?_eq_getLast_of_ne_nil hne]
    simp [hi]
  · have := hT.dependency_value d.rule hr
    simp [Derivation.value, this, lastOccurrence, ids, List.getLastD_eq_getLast?,
      List.getLast?_eq_getLast_of_ne_nil hne]

/-! ## Gaps suffice -/

/-- What a skipped file can hide. -/
def Skip.Hides (k : Skip) (h : Placed) : Prop :=
  h.repo = k.repo ∧ (∀ p ∈ k.path, h.path = p) ∧ (∀ ts ∈ k.types, h.obs.type ∈ ts) ∧ ∀ r ∈ k.role, h.role = r

/-- `Hides g h` says that the gap observation `g` can stand for the unseen observation `h`. Each
model says what its own gaps can hide. A table covers that when no step that `h` could take lets `g`
pass. So a gap type that a step waives, and a gap that `gapNear` or `gapOk` turns down, hide nothing
there. -/
def Table.Covers (T : Table) (Hides : Placed → Placed → Prop) : Prop :=
  ∀ q, ∀ steps ∈ T.paths q, ∀ st ∈ steps.tail, ∀ c g h, g.gap = true → Hides g h →
    st.takes c h = true → st.gapped c g = true

/-- Everything in `hs` is behind a gap of the scan: a gap observation, a skipped file, or a gap
observation that a skipped file holds. -/
def Scan.Hidden (S : Scan) (Hides : Placed → Placed → Prop) (hs : List Placed) : Prop :=
  ∀ h ∈ hs, (∃ g ∈ S.placed, g.gap = true ∧ Hides g h) ∨ (∃ k ∈ S.skipped, k.Hides h) ∨
    ∃ k ∈ S.skipped, ∃ g, k.Hides g ∧ g.gap = true ∧ Hides g h

private theorem takes_type {st : Step} {c : List Placed} {p : Placed} (h : st.takes c p = true) :
    p.obs.type ∈ st.types ∧ st.near c p.repo p.path = true := by
  simp only [Step.takes, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

private theorem stands_of_hidden {S : Scan} {Hides : Placed → Placed → Prop} {hs : List Placed}
    (hh : S.Hidden Hides hs) {st : Step} {c : List Placed}
    (hcov : ∀ g h, g.gap = true → Hides g h → st.takes c h = true → st.gapped c g = true)
    (hrol : ∀ rs ∈ st.roles, ∀ c p, st.takes c p = true ∨ st.gapped c p = true → p.role ∈ rs)
    {h : Placed} (hm : h ∈ hs) (ht : st.takes c h = true) :
    ∃ g ∈ S.gaps, (∀ b, g ≠ .question b) ∧ g.stands S.placed st c = true := by
  rcases hh h hm with ⟨g, hg, hgap, hhid⟩ | ⟨k, hk, hr, hp, hty, hro⟩ | ⟨k, hk, g, hkg, hgap, hhid⟩
  · refine ⟨.form g.id, ?_, by simp, ?_⟩
    · simp only [Scan.gaps, List.mem_append, List.mem_map, List.mem_filter]
      exact .inl (.inl ⟨g, ⟨hg, hgap⟩, rfl⟩)
    · simp only [Gap.stands, List.any_eq_true]
      exact ⟨g, hg, by simp [hcov g h hgap hhid ht]⟩
  · obtain ⟨h1, h2⟩ := takes_type ht
    refine ⟨.file k, ?_, by simp, ?_⟩
    · simp only [Scan.gaps, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨k, hk, rfl⟩)
    · obtain ⟨kr, kp, kt, ko⟩ := k
      simp only [Gap.stands, Step.skipped, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      refine ⟨?_, ?_⟩
      · cases ko with
        | none => rfl
        | some r =>
          cases hs : st.roles with
          | none => rfl
          | some rs => simpa [← hro r rfl] using hrol rs hs c _ (.inl ht)
      refine .inr ⟨⟨_, h1, ?_⟩, ?_⟩
      · cases kt with
        | none => rfl
        | some ts => simpa using hty ts rfl
      · cases kp with
        | none => rfl
        | some p =>
          dsimp only at hr
          simpa [← hr, ← hp p rfl] using h2
  · refine ⟨.file k, ?_, by simp, ?_⟩
    · simp only [Scan.gaps, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨k, hk, rfl⟩)
    · have h3 := hcov g h hgap hhid ht
      simp only [Step.gapped, Bool.and_eq_true] at h3
      obtain ⟨kr, kp, kt, ko⟩ := k
      obtain ⟨hr, hp, hty, hro⟩ := hkg
      simp only [Gap.stands, Step.skipped, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      refine ⟨?_, ?_⟩
      · cases ko with
        | none => rfl
        | some r =>
          cases hs : st.roles with
          | none => rfl
          | some rs => simpa [← hro r rfl] using hrol rs hs c _ (.inr (hcov g h hgap hhid ht))
      refine .inl ⟨⟨g.obs.type, by simpa using h3.1.1.2, ?_⟩, ?_⟩
      · cases kt with
        | none => rfl
        | some ts => simpa using hty ts rfl
      · cases kp with
        | none => rfl
        | some p =>
          dsimp only at hr
          simpa [← hr, ← hp p rfl] using h3.1.2

private theorem extend_hidden {S : Scan} {Hides : Placed → Placed → Prop} {hs : List Placed}
    (hh : S.Hidden Hides hs) {steps : List Step} {c : List Placed}
    (hcov : ∀ st ∈ steps, ∀ c g h, g.gap = true → Hides g h → st.takes c h = true →
      st.gapped c g = true)
    (hrol : ∀ st ∈ steps, ∀ rs ∈ st.roles, ∀ c p, st.takes c p = true ∨ st.gapped c p = true → p.role ∈ rs)
    (hn : ∀ g ∈ S.gaps, (∀ b, g ≠ .question b) → reaches S.placed g steps c = false) :
    extend (S.placed ++ hs) steps c = extend S.placed steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    have hnil : hs.filter (st.takes c) = [] := by
      refine List.filter_eq_nil_iff.2 fun h hm ht => ?_
      obtain ⟨g, hg, hb, hs⟩ := stands_of_hidden hh (hcov st (by simp) c) (hrol st (by simp)) hm ht
      simpa [reaches, hs] using hn g hg hb
    simp only [extend, List.filter_append, hnil, List.append_nil]
    refine List.flatMap_congr fun p hp => ih (fun st' h => hcov st' (by simp [h])) (fun st' h => hrol st' (by simp [h])) fun g hg hb => ?_
    have := hn g hg hb
    simp only [reaches, Bool.or_eq_false_iff, List.any_eq_false] at this
    simpa using this.2 p hp

private theorem extend_mono {ps hs : List Placed} {steps : List Step} {c d : List Placed}
    (h : d ∈ extend ps steps c) : d ∈ extend (ps ++ hs) steps c := by
  induction steps generalizing c with
  | nil => exact h
  | cons st rest ih =>
    simp only [extend, List.mem_flatMap, List.mem_filter, List.mem_append] at h ⊢
    obtain ⟨p, ⟨hp, ht⟩, h⟩ := h
    exact ⟨p, ⟨.inl hp, ht⟩, ih h⟩

private theorem chainsAt_hidden {T : Table} {S : Scan} {q : Question} {s : Placed}
    {Hides : Placed → Placed → Prop} {hs : List Placed} (hcov : T.Covers Hides)
    (hT : T.Ok) (hh : S.Hidden Hides hs) (hq : T.asks q s = true) (hg : gapsAt T S q s = []) {steps : List Step}
    (hsteps : steps ∈ T.paths q) :
    chainsAt (S.placed ++ hs) steps s = chainsAt S.placed steps s := by
  cases hst : steps with
  | nil => rfl
  | cons st rest =>
    simp only [chainsAt]
    split
    · rename_i ht
      refine extend_hidden hh (fun st' h => hcov q steps hsteps st' (by simp [hst, h]))
        (fun st' h => hT.roles_right q steps hsteps st' (by simp [hst, h]))
        fun g hgm hb => ?_
      simp only [gapsAt, hq, ite_true] at hg
      have := List.filter_eq_nil_iff.1 hg g hgm
      simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and] at this
      have := this.2 steps hsteps
      simpa [reachesAt, hst, ht] using this
    · rfl

/-- **The gaps are enough.** When no gap reaches a subject, nothing that the gaps hide could change
its answers or open an item. An `Incomplete` question is outside this: it hides rules, and whoever
builds the table shows that a complete one leaves none out. -/
theorem gaps_sufficient {T : Table} {S : Scan} {q : Question} {s : Placed}
    {Hides : Placed → Placed → Prop} {hs : List Placed} (hcov : T.Covers Hides)
    (hT : T.Ok) (hh : S.Hidden Hides hs) (hg : gapsAt T S q s = []) :
    derivations T (S.placed ++ hs) q s = derivations T S.placed q s ∧
      (unlinkedAt T S.placed q s = [] → unlinkedAt T (S.placed ++ hs) q s = []) := by
  by_cases hq : T.asks q s = true
  · constructor
    · simp only [derivations, hq, ite_true]
      refine List.flatMap_congr fun r hr => ?_
      rw [chainsAt_hidden hcov hT hh hq hg]
      exact List.mem_append_left _ (List.mem_map_of_mem hr)
    · simp only [unlinkedAt, hq, ite_true, List.flatMap_eq_nil_iff, Debt.unlinked,
        List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro h d hd c hc hw
      rw [chainsAt_hidden hcov hT hh hq hg (List.mem_append_right _ (List.mem_map_of_mem hd))] at hc
      refine h d hd c hc (List.all_eq_true.2 fun w hwm => ?_)
      have := List.all_eq_true.1 hw w hwm
      rw [List.isEmpty_iff] at this ⊢
      exact List.eq_nil_iff_forall_not_mem.2 fun x hx =>
        List.eq_nil_iff_forall_not_mem.1 this x
          (by rw [List.filter_append]; exact extend_mono hx)
  · simp [derivations, unlinkedAt, hq]

/-! ## What a question does not read -/

/-- A rule or an open item of `q` reads the type, as an observation or as a gap. -/
def Table.Reads (T : Table) (q : Question) (type : String) : Prop :=
  ∃ st ∈ (T.paths q).flatten ++ (T.debts q).flatMap (·.ways.flatten), type ∈ st.types ++ st.gaps

/-- `k` keeps every observation that a step of `steps` could take or be hidden by. -/
private def Keeps (k : Placed → Bool) (ps : List Placed) (steps : List Step) : Prop :=
  ∀ st ∈ steps, ∀ p ∈ ps, p.obs.type ∈ st.types ++ st.gaps → k p = true

private theorem Keeps.filter {k : Placed → Bool} {ps : List Placed} {st : Step} {rest : List Step}
    (h : Keeps k ps (st :: rest)) (c : List Placed) :
    (ps.filter k).filter (st.takes c) = ps.filter (st.takes c) := by
  rw [List.filter_filter]
  refine List.filter_congr fun p hp => ?_
  by_cases ht : st.takes c p = true
  · simp [ht, h st (by simp) p hp (by simp [(takes_type ht).1])]
  · simp [ht]

private theorem Keeps.tail {k : Placed → Bool} {ps : List Placed} {st : Step} {rest : List Step}
    (h : Keeps k ps (st :: rest)) : Keeps k ps rest := fun st' hs => h st' (by simp [hs])

private theorem Keeps.known {k : Placed → Bool} {ps : List Placed} {steps : List Step}
    (h : Keeps k ps steps) (f : Placed → Bool) : Keeps k (ps.filter f) steps :=
  fun st hs p hp => h st hs p (List.mem_filter.1 hp).1

private theorem extend_unread {k : Placed → Bool} {ps : List Placed} {steps : List Step}
    (h : Keeps k ps steps) (c : List Placed) : extend (ps.filter k) steps c = extend ps steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih => simp only [extend, h.filter, ih h.tail]

private theorem stuck_unread {k : Placed → Bool} {ps : List Placed} {steps : List Step}
    (h : Keeps k ps steps) (c : List Placed) : stuck (ps.filter k) steps c = stuck ps steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [stuck, h.filter]
    split <;> simp [ih h.tail]

private theorem reaches_unread {k : Placed → Bool} {ps : List Placed} {steps : List Step} {g : Gap}
    (h : Keeps k ps steps) (c : List Placed) :
    reaches (ps.filter k) g steps c = reaches ps g steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons st rest ih =>
    simp only [reaches, h.filter, ih h.tail]
    congr 1
    cases g with
    | form i =>
      simp only [Gap.stands, List.any_filter]
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine exists_congr fun p => and_congr_right fun hp => ?_
      simp only [Bool.and_eq_true, and_iff_right_iff_imp]
      intro hg
      have := hg.2
      simp only [Step.gapped, Bool.and_eq_true, List.contains_iff_mem] at this
      exact h st (by simp) p hp (by simp [this.1.1.2])
    | file | question => rfl

/-- The gap stands for a step, so its observation is one of those that the step names. -/
private theorem reaches_form {k : Placed → Bool} {ps : List Placed} {steps : List Step} {i : Nat}
    (h : Keeps k ps steps) {c : List Placed} (hr : reaches ps (.form i) steps c = true) :
    ∃ p ∈ ps, k p = true ∧ p.gap = true ∧ p.id = i := by
  induction steps generalizing c with
  | nil => simp [reaches] at hr
  | cons st rest ih =>
    simp only [reaches, Gap.stands, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, Step.gapped, List.contains_iff_mem] at hr
    rcases hr with ⟨p, hp, hi, hg⟩ | ⟨p, -, hr⟩
    · exact ⟨p, hp, h st (by simp) p hp (by simp [hg.1.1.2]), hg.1.1.1, hi⟩
    · exact ih h.tail hr

/-- **What a question does not read does not matter to it.** Take away observations of any other type:
its answers, stops, open items and gaps stay the same. -/
theorem unread {T : Table} {S : Scan} {q : Question} {s : Placed} {k : Placed → Bool}
    (h : ∀ p ∈ S.placed, T.Reads q p.obs.type → k p = true) :
    derivations T (S.placed.filter k) q s = derivations T S.placed q s ∧
      stopsAt T (S.placed.filter k) q s = stopsAt T S.placed q s ∧
      unlinkedAt T (S.placed.filter k) q s = unlinkedAt T S.placed q s ∧
      ∀ g, g ∈ gapsAt T { S with placed := S.placed.filter k } q s ↔ g ∈ gapsAt T S q s := by
  have path : ∀ steps ∈ T.paths q, Keeps k S.placed steps := fun steps hs st hst p hp ht =>
    h p hp ⟨st, List.mem_append_left _ (List.mem_flatten.2 ⟨steps, hs, hst⟩), ht⟩
  have way : ∀ d ∈ T.debts q, ∀ w ∈ d.ways, Keeps k S.placed w := fun d hd w hw st hst p hp ht =>
    h p hp ⟨st, List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, List.mem_flatten.2 ⟨w, hw, hst⟩⟩), ht⟩
  have rule : ∀ r ∈ T.rules q, Keeps k S.placed r.steps := fun r hr =>
    path _ (List.mem_append_left _ (List.mem_map_of_mem hr))
  have upto : ∀ d ∈ T.debts q, Keeps k S.placed d.upto := fun d hd =>
    path _ (List.mem_append_right _ (List.mem_map_of_mem hd))
  have chains {steps : List Step} (h : Keeps k S.placed steps) :
      chainsAt (S.placed.filter k) steps s = chainsAt S.placed steps s := by
    cases steps with
    | nil => rfl
    | cons st rest => simp only [chainsAt, extend_unread h.tail]
  refine ⟨?_, ?_, ?_, fun g => ?_⟩
  · simp only [derivations]
    split
    · exact List.flatMap_congr fun r hr => by rw [chains (rule r hr)]
    · rfl
  · simp only [stopsAt]
    split
    · refine List.flatMap_congr fun r hr => ?_
      have := rule r hr
      cases hs : r.steps with
      | nil => rfl
      | cons st rest => rw [hs] at this; simp only [stuckAt, stuck_unread this.tail]
    · rfl
  · simp only [unlinkedAt]
    split
    · refine List.flatMap_congr fun d hd => ?_
      have comm : (S.placed.filter k).filter (!·.origin.isAI) =
          (S.placed.filter (!·.origin.isAI)).filter k := by
        simp only [List.filter_filter, Bool.and_comm]
      simp only [Debt.unlinked, chains (upto d hd), comm]
      have e {w} (hw : w ∈ d.ways) (c : List Placed) := extend_unread ((way d hd w hw).known (!·.origin.isAI)) c
      have t {w} (hw : w ∈ d.ways) (c : List Placed) := stuck_unread ((way d hd w hw).known (!·.origin.isAI)) c
      rw [List.filter_congr (q := fun c => d.ways.all fun w =>
        (extend (S.placed.filter (!·.origin.isAI)) w c).isEmpty)
        fun c _ => by rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
                      exact forall₂_congr fun w hw => by rw [e hw]]
      refine List.map_congr_left fun c _ => ?_
      rw [List.flatMap_congr fun w hw => by rw [t hw c]]
    · rfl
  · simp only [gapsAt]
    split
    · have reach {steps} (h : Keeps k S.placed steps) :
          reachesAt (S.placed.filter k) g steps s = reachesAt S.placed g steps s := by
        cases steps with
        | nil => rfl
        | cons st rest => simp only [reachesAt, reaches_unread h.tail]
      have any : ((T.paths q).any fun steps => reachesAt (S.placed.filter k) g steps s) =
          (T.paths q).any fun steps => reachesAt S.placed g steps s := by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact exists_congr fun steps => and_congr_right fun hs => by rw [reach (path _ hs)]
      simp only [List.mem_filter, any]
      refine and_congr_left fun hg => ?_
      cases g with
      | form i =>
        simp only [Bool.false_or, List.any_eq_true] at hg
        obtain ⟨steps, hs, hr⟩ := hg
        have : ∃ p ∈ S.placed, k p = true ∧ p.gap = true ∧ p.id = i := by
          have hk := path _ hs
          cases steps with
          | nil => simp [reachesAt] at hr
          | cons st rest =>
            simp only [reachesAt, Bool.and_eq_true] at hr
            exact reaches_form hk.tail hr.2
        obtain ⟨p, hp, h1, h2, h3⟩ := this
        have hm {ps : List Placed} (hp : p ∈ ps) : Gap.form i ∈ (ps.filter (·.gap)).map (.form ·.id) :=
          List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, h2⟩, by rw [h3]⟩
        simp only [Scan.gaps, List.mem_append]
        exact ⟨fun _ => .inl (.inl (hm hp)),
          fun _ => .inl (.inl (hm (List.mem_filter.2 ⟨hp, h1⟩)))⟩
      | file | question => simp [Scan.gaps]
    · rfl

/-- So its answers are confirmed as before, when the same holds of each question that it rests on. -/
theorem unread_supported {T : Table} {S : Scan} {q : Question} {s : Placed} {k : Placed → Bool}
    (h : ∀ q' ∈ q :: T.restsOn q, ∀ p ∈ S.placed, T.Reads q' p.obs.type → k p = true) :
    Supported T { S with placed := S.placed.filter k } q s ↔ Supported T S q s := by
  have clear {q'} (hq : q' ∈ q :: T.restsOn q) :
      Clear T { S with placed := S.placed.filter k } q' s ↔ Clear T S q' s := by
    obtain ⟨h1, -, h3, h4⟩ := unread (s := s) (h q' hq)
    simp only [Clear, h1, h3, List.eq_nil_iff_forall_not_mem, h4]
  simp only [Supported, Settled, clear (List.mem_cons_self ..)]
  refine and_congr_right fun _ => forall₂_congr fun q' hq => ?_
  rw [clear (List.mem_cons_of_mem _ hq), (unread (s := s) (h q' (List.mem_cons_of_mem _ hq))).1]

/-! ## What follows from the obligations -/

/-- What an obligation says of one scan, over its own observations, so that Lean can decide it. -/
theorem Each.at {R : Resolver} {P : Table → Scan → Question → Placed → Finding → Prop} (h : Each R P)
    {T : Table} {S : Scan} (q : Question) (hT : T.Ok) (wf : S.WellFormed) :
    ∀ s ∈ S.placed, ∀ f ∈ R T S q, f.subject = s.id → P T S q s f :=
  fun s hs f hf hid => h T S q hT wf f hf s ⟨hs, hid.symm⟩

variable {p : Programs}

private theorem finding_of (h : Correct p) {T : Table} {S : Scan} {q : Question} (hT : T.Ok)
    (wf : S.WellFormed) {s : Placed} (hs : s ∈ S.placed) (hq : T.asks q s = true) :
    ∃ f ∈ p.resolve T S q, f.subject = s.id := by
  have : s.id ∈ (p.resolve T S q).map (·.subject) := by
    rw [h .resolve_subjects_exact T S q hT wf]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hs, hq⟩)
  exact List.mem_map.1 this

private theorem subject_of (h : Correct p) {T : Table} {S : Scan} {q : Question} (hT : T.Ok)
    (wf : S.WellFormed) {f : Finding} (hf : f ∈ p.resolve T S q) :
    ∃ s, f.About S s ∧ T.asks q s = true := by
  have : f.subject ∈ ids (S.placed.filter (T.asks q)) := by
    rw [← h .resolve_subjects_exact T S q hT wf]
    exact List.mem_map_of_mem hf
  obtain ⟨s, hs, hid⟩ := List.mem_map.1 this
  obtain ⟨hs, hq⟩ := List.mem_filter.1 hs
  exact ⟨s, ⟨hs, hid⟩, hq⟩

theorem Correct.total (h : Correct p) : Total p.resolve :=
  fun _ _ _ hT wf _ hs hq => finding_of h hT wf hs hq

theorem Correct.unresolvedExact (h : Correct p) : UnresolvedExact p.resolve := by
  intro T S q hT wf i
  constructor
  · rintro ⟨f, hf, rfl, ha⟩
    obtain ⟨s, hs, hq⟩ := subject_of h hT wf hf
    refine ⟨s, hs.1, hs.2, hq, List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_⟩
    obtain ⟨a, hm, -⟩ := h .resolve_complete T S q hT wf f hf s hs d hd
    simp [ha] at hm
  · rintro ⟨s, hs, rfl, hq, hd⟩
    obtain ⟨f, hf, hid⟩ := finding_of h hT wf hs hq
    refine ⟨f, hf, hid, List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_⟩
    obtain ⟨d, hm, -⟩ := h .resolve_sound T S q hT wf f hf s ⟨hs, hid.symm⟩ a ha
    simp [hd] at hm

theorem Correct.mem_keys (h : Correct p) {T : Table} {S : Scan} {q : Question} (hT : T.Ok)
    (wf : S.WellFormed) {k : Key} :
    k ∈ keys p.resolve T S q ↔ ∃ s ∈ S.placed, ∃ d ∈ derivations T S.placed q s, d.key = k := by
  simp only [keys, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨f, hf, a, ha, rfl⟩
    obtain ⟨s, hs, -⟩ := subject_of h hT wf hf
    obtain ⟨d, hd, hk, -⟩ := h .resolve_sound T S q hT wf f hf s hs a ha
    exact ⟨s, hs.1, d, hd, hk⟩
  · rintro ⟨s, hs, d, hd, rfl⟩
    obtain ⟨f, hf, hid⟩ := finding_of h hT wf hs (mem_derivations.1 hd).1
    obtain ⟨a, ha, hk⟩ := h .resolve_complete T S q hT wf f hf s ⟨hs, hid.symm⟩ d hd
    exact ⟨f, hf, a, ha, hk⟩

theorem Scan.WellFormed.filter {S : Scan} (wf : S.WellFormed) (k : Placed → Bool) :
    Scan.WellFormed { S with placed := S.placed.filter k } :=
  List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) wf

private theorem mem_keys_filter (h : Correct p) {T : Table} {S : Scan} {q : Question} (hT : T.Ok)
    (wf : S.WellFormed) {k : Placed → Bool} {x : Key} :
    x ∈ keys p.resolve T { S with placed := S.placed.filter k } q ↔
      ∃ s ∈ S.placed, ∃ d ∈ derivations T S.placed q s, d.key = x ∧ ∀ y ∈ d.chain, k y = true := by
  rw [h.mem_keys hT (wf.filter k)]
  constructor
  · rintro ⟨s, hs, d, hd, hk⟩
    obtain ⟨hs, hks⟩ := List.mem_filter.1 hs
    obtain ⟨hd, hall⟩ := (mem_derivations_filter hks).1 hd
    exact ⟨s, hs, d, hd, hk, hall⟩
  · rintro ⟨s, hs, d, hd, hk, hall⟩
    obtain ⟨e, he, -⟩ := chainsAt_head (mem_derivations.1 hd).2.2
    have hks := hall s (by simp [he])
    exact ⟨s, List.mem_filter.2 ⟨hs, hks⟩, d, (mem_derivations_filter hks).2 ⟨hd, hall⟩, hk⟩

theorem Correct.withdrawExact (h : Correct p) : WithdrawExact p.resolve := by
  intro T S q hT wf del k
  rw [Scan.withdraw, mem_keys_filter h hT wf, h.mem_keys hT wf]
  constructor
  · rintro ⟨s, hs, d, hd, rfl, hall⟩
    refine ⟨⟨s, hs, d, hd, rfl⟩, fun i hi => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
    simpa using hall y hy
  · rintro ⟨⟨s, hs, d, hd, rfl⟩, hall⟩
    exact ⟨s, hs, d, hd, rfl, fun y hy => by simpa using hall y.id (List.mem_map_of_mem hy)⟩

theorem Correct.retractExact (h : Correct p) : RetractExact p.resolve := by
  intro T S q hT wf o k
  rw [mem_keys_filter h hT wf]
  constructor
  · rintro ⟨s, hs, d, hd, rfl, hall⟩
    obtain ⟨f, hf, hid⟩ := finding_of h hT wf hs (mem_derivations.1 hd).1
    have hab : f.About S s := ⟨hs, hid.symm⟩
    obtain ⟨a, ha, hk⟩ := h .resolve_complete T S q hT wf f hf s hab d hd
    refine ⟨f, hf, a, ha, hk, fun hm => ?_⟩
    obtain ⟨y, hy, hyo⟩ :=
      List.mem_map.1 ((h .resolve_assumptions_exact T S q hT wf f hf s hab a ha d hd hk.symm o).1 hm)
    simpa [hyo] using hall y hy
  · rintro ⟨f, hf, a, ha, rfl, hn⟩
    obtain ⟨s, hs, -⟩ := subject_of h hT wf hf
    obtain ⟨d, hd, hk, -⟩ := h .resolve_sound T S q hT wf f hf s hs a ha
    refine ⟨s, hs.1, d, hd, hk, fun y hy => ?_⟩
    have := mt (h .resolve_assumptions_exact T S q hT wf f hf s hs a ha d hd hk o).2 hn
    simp only [Derivation.origins, List.mem_map, not_exists, not_and] at this
    simpa using this y hy

/-- An answer with the order of its assumptions forgotten. -/
def Answer.Same (a b : Answer) : Prop :=
  a.key = b.key ∧ a.value = b.value ∧ a.status = b.status ∧ ∀ x, x ∈ a.assumes ↔ x ∈ b.assumes

/-- **The obligations leave a resolver no freedom but order.** Two correct ones have the same
subjects, and on each subject the same answers and the same reasons. -/
theorem Correct.resolve_unique {p' : Programs} (h : Correct p) (h' : Correct p') {T : Table}
    {S : Scan} {q : Question} (hT : T.Ok) (wf : S.WellFormed) :
    (p.resolve T S q).map (·.subject) = (p'.resolve T S q).map (·.subject) ∧
      ∀ f ∈ p.resolve T S q, ∀ f' ∈ p'.resolve T S q, f.subject = f'.subject →
        (∀ a ∈ f.answers, ∃ a' ∈ f'.answers, a.Same a') ∧ (∀ g, g ∈ f.gaps ↔ g ∈ f'.gaps) ∧
          (∀ x, x ∈ f.stops ↔ x ∈ f'.stops) ∧ ∀ x, x ∈ f.unlinked ↔ x ∈ f'.unlinked := by
  refine ⟨(h .resolve_subjects_exact T S q hT wf).trans
    (h' .resolve_subjects_exact T S q hT wf).symm, fun f hf f' hf' hid => ?_⟩
  obtain ⟨s, hs, -⟩ := subject_of h hT wf hf
  have hs' : f'.About S s := ⟨hs.1, hs.2.trans hid⟩
  refine ⟨fun a ha => ?_, fun g => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨d, hd, hk, hv⟩ := h .resolve_sound T S q hT wf f hf s hs a ha
    obtain ⟨a', ha', hk'⟩ := h' .resolve_complete T S q hT wf f' hf' s hs' d hd
    obtain ⟨d', hd', hk2, hv'⟩ := h' .resolve_sound T S q hT wf f' hf' s hs' a' ha'
    obtain rfl := (key_inj hT wf hs.1 hs.1 hd' hd (hk2.trans hk')).2
    have hm : ∀ x, x ∈ a.assumes ↔ x ∈ a'.assumes := fun x =>
      (h .resolve_assumptions_exact T S q hT wf f hf s hs a ha d' hd hk x).trans
        (h' .resolve_assumptions_exact T S q hT wf f' hf' s hs' a' ha' d' hd hk2 x).symm
    refine ⟨a', ha', hk.symm.trans hk2, hv.symm.trans hv', ?_, hm⟩
    have h1 := h .resolve_status_honest T S q hT wf f hf s hs a ha
    have h2 := h' .resolve_status_honest T S q hT wf f' hf' s hs' a' ha'
    simp only [hm] at h1
    have h3 := h1.trans h2.symm
    cases h4 : a.status <;> cases h5 : a'.status <;> simp_all
  · exact (h .resolve_gaps_exact T S q hT wf f hf s hs g).trans
      (h' .resolve_gaps_exact T S q hT wf f' hf' s hs' g).symm
  · exact (h .resolve_stops_exact T S q hT wf f hf s hs x).trans
      (h' .resolve_stops_exact T S q hT wf f' hf' s hs' x).symm
  · exact (h .resolve_unlinked_exact T S q hT wf f hf s hs x).trans
      (h' .resolve_unlinked_exact T S q hT wf f' hf' s hs' x).symm

/-- So do two correct programs' edges agree, up to the order of the assumptions. -/
theorem Correct.edges_unique {p' : Programs} (h : Correct p) (h' : Correct p') {T : Table}
    {S : Scan} (hT : T.Ok) (wf : S.WellFormed) :
    ∀ e ∈ p.edges T S, ∃ e' ∈ p'.edges T S, (∀ x, x ∈ e.assumes ↔ x ∈ e'.assumes) ∧
      { e with assumes := e'.assumes } = e' := by
  intro e he
  obtain ⟨f, hf, a, ha, hea⟩ := (h .edges_exact T S hT wf e).1 he
  obtain ⟨hsub, hans⟩ := h.resolve_unique (q := .dependency) h' hT wf
  obtain ⟨f', hf', hid⟩ := List.mem_map.1 (hsub ▸ List.mem_map_of_mem hf)
  obtain ⟨a', ha', hk, -, hst, hm⟩ := (hans f hf f' hf' hid.symm).1 a ha
  refine ⟨{ e with assumes := a'.assumes },
    (h' .edges_exact T S hT wf _).2 ⟨f', hf', a', ha', ?_⟩, ?_, rfl⟩ <;>
  · simp only [edgeOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at hea
    obtain ⟨c, hc, s, hs, p, hp, i, hi, rfl⟩ := hea
    simp_all [edgeOf]

end Mitos.Rules
