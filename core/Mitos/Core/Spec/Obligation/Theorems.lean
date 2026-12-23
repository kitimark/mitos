module

public import Mitos.Core.Spec.Obligation
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Multiset.Basic

@[expose] public section

namespace Mitos.Spec

variable {p q : Programs}

theorem Correct.total (h : Correct p) : Total p.resolve := by
  intro fs wf r hr hk
  by_cases hd : ∃ c ∈ derivations fs, c.requirement.id = r.id
  · obtain ⟨c, hcm, hcr⟩ := hd
    obtain ⟨e, he, hkey⟩ := h .resolve_complete fs wf c hcm
    exact .inl ⟨e, he, by rw [Edge.requiringFactId, hkey, (derivations_key_ends hcm).1, hcr]⟩
  · exact .inr ((h .resolve_unresolved_exact fs wf r.id).mpr
      ⟨r, hr, rfl, hk, fun c hcm hcr => hd ⟨c, hcm, hcr⟩⟩)

theorem Correct.retractExact (h : Correct p) : RetractExact p.resolve := by
  intro fs a wf k
  have wf' := wellFormed_retract a wf
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨c, hc', hck, -⟩ := h .resolve_sound _ wf' e he
    obtain ⟨hcm, hca⟩ := mem_derivations_retract.mp hc'
    obtain ⟨e', he', hk'⟩ := h .resolve_complete fs wf c hcm
    exact ⟨e', ⟨he', fun hmem =>
      hca ((h .resolve_assumptions_exact fs wf e' he' c hcm hk'.symm).1 a hmem)⟩, hk'.trans hck⟩
  · rintro ⟨e, ⟨he, hna⟩, rfl⟩
    obtain ⟨c, hcm, hck, -⟩ := h .resolve_sound fs wf e he
    have hca : a ∉ c.origins :=
      fun h' => hna ((h .resolve_assumptions_exact fs wf e he c hcm hck).2 a h')
    obtain ⟨e', he', hk'⟩ := h .resolve_complete _ wf' c (mem_derivations_retract.mpr ⟨hcm, hca⟩)
    exact ⟨e', he', hk'.trans hck⟩

/-- An edge with the order of its assumptions forgotten. -/
def Edge.view (e : Edge) : RepoKey × Derivation × Multiset Assumption × Status × List String :=
  (e.repoKey, e.key, (e.assumes : Multiset Assumption), e.status, e.through)

private theorem view_mem (hp : Correct p) (hq : Correct q) {fs : List Located}
    (wf : WellFormed fs) {e : Edge} (he : e ∈ (p.resolve fs).edges) :
    ∃ e' ∈ (q.resolve fs).edges, Edge.view e' = Edge.view e := by
  obtain ⟨c, hc, hk, hr, ht⟩ := hp .resolve_sound fs wf e he
  obtain ⟨e', he', hk'⟩ := hq .resolve_complete fs wf c hc
  obtain ⟨c', hc', hk2, hr', ht'⟩ := hq .resolve_sound fs wf e' he'
  obtain rfl : c' = c := derivations_key_inj wf hc' hc (hk2.trans hk')
  have ha := hp .resolve_assumptions_exact fs wf e he c' hc hk
  have ha' := hq .resolve_assumptions_exact fs wf e' he' c' hc hk2
  have hmem : ∀ a, a ∈ e'.assumes ↔ a ∈ e.assumes :=
    fun a => ⟨fun x => ha.2 a (ha'.1 a x), fun x => ha'.2 a (ha.1 a x)⟩
  have hperm : e'.assumes.Perm e.assumes :=
    (List.perm_ext_iff_of_nodup (hq .resolve_assumptions_nodup fs wf e' he')
      (hp .resolve_assumptions_nodup fs wf e he)).2 hmem
  have hkey : e'.key = e.key := hk'.trans hk
  have hs : e'.status = e.status := by
    have h1 := hq .resolve_status_honest fs wf e' he'
    have h2 := hp .resolve_status_honest fs wf e he
    simp only [Edge.requiringFactId, Edge.providingFactId, hkey, hmem] at h1 h2
    have h3 := h1.trans h2.symm
    cases h4 : e'.status <;> cases h5 : e.status <;> simp_all
  refine ⟨e', he', ?_⟩
  simp only [Edge.view, Prod.mk.injEq, Multiset.coe_eq_coe]
  exact ⟨hr'.symm.trans hr, hkey, hperm, hs, ht'.symm.trans ht⟩

/-- On well-formed facts the obligations leave the resolver no freedom but order. -/
theorem Correct.resolve_unique (hp : Correct p) (hq : Correct q) {fs : List Located}
    (wf : WellFormed fs) :
    ((p.resolve fs).edges.map Edge.view).Perm ((q.resolve fs).edges.map Edge.view) ∧
      (p.resolve fs).unresolved.Perm (q.resolve fs).unresolved := by
  have nd {r : Programs} (hr : Correct r) : ((r.resolve fs).edges.map Edge.view).Nodup := by
    have := hr .resolve_edges_nodup fs wf
    refine List.Nodup.of_map (fun v => v.2.1) ?_
    rw [List.map_map]
    exact this
  constructor
  · refine (List.perm_ext_iff_of_nodup (nd hp) (nd hq)).2 fun v => ?_
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact view_mem hp hq wf he
    · rintro ⟨e, he, rfl⟩; exact view_mem hq hp wf he
  · exact (List.perm_ext_iff_of_nodup (hp .resolve_unresolved_nodup fs wf)
      (hq .resolve_unresolved_nodup fs wf)).2 fun i =>
        (hp .resolve_unresolved_exact fs wf i).trans (hq .resolve_unresolved_exact fs wf i).symm

theorem Correct.impact_unique (hp : Correct p) (hq : Correct q) (es : List Edge) (x : String) :
    (p.impact es x).Perm (q.impact es x) :=
  (List.perm_ext_iff_of_nodup (hp .impact_nodup es x) (hq .impact_nodup es x)).2 fun y =>
    (hp .impact_correct es x y).trans (hq .impact_correct es x y).symm

/-- `Correct` is the twelve statements that the Challenge listed one by one before it was one theorem. -/
theorem correct_iff_twelve : Correct p ↔
    Sound p.resolve ∧ Complete p.resolve ∧ UnresolvedExact p.resolve ∧ Total p.resolve ∧
    AssumptionsExact p.resolve ∧ StatusHonest p.resolve ∧ RetractExact p.resolve ∧
    ImpactCorrect p.impact ∧ EdgesNodup p.resolve ∧ UnresolvedNodup p.resolve ∧
    AssumptionsNodup p.resolve ∧ ImpactNodup p.impact :=
  ⟨fun h => ⟨h .resolve_sound, h .resolve_complete, h .resolve_unresolved_exact, h.total,
      h .resolve_assumptions_exact, h .resolve_status_honest, h.retractExact, h .impact_correct,
      h .resolve_edges_nodup, h .resolve_unresolved_nodup, h .resolve_assumptions_nodup,
      h .impact_nodup⟩,
    fun ⟨h1, h2, h3, _, h5, h6, _, h8, h9, h10, h11, h12⟩ => by
      intro o; cases o <;> assumption⟩

end Mitos.Spec
