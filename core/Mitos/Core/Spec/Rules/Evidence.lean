module

public import Mitos.Core.Spec.Rules.Theorems

@[expose] public section

/-!
# The evidence of an edge

An edge stores the name of its rule and the ids of its chain, and copies no observation. `chainOf`
reads the chain back, and the statements here say that it is the chain that made the edge and that
each of its observations comes from a reading.
-/

namespace Mitos.Rules

open Run (Placed Reading Admitted)

structure Evidence where
  edge  : Edge
  chain : List Placed
  deriving DecidableEq, Repr

/-- Each edge with its chain, read back from the ids that it stores. -/
def evidence (ps : List Placed) (es : List Edge) : List Evidence :=
  es.filterMap fun e => (chainOf ps e.key).map (⟨e, ·⟩)

/-- All that an edge says about repositories, and where each part comes from: it leads from the first
observation of its chain to the last, through those between. -/
def Edge.Shows (e : Edge) (c : List Placed) : Prop :=
  (∃ s ∈ c.head?, e.requiringRepo = s.repo ∧ s.ident = some e.ident ∧ e.scope = s.scope) ∧
    (∃ p ∈ c.getLast?, e.providingRepo = p.repo) ∧ e.through = c.tail.dropLast.map (·.repo)

instance (e : Edge) (c : List Placed) : Decidable (e.Shows c) := by
  unfold Edge.Shows; infer_instance

/-- `x` is a derivation of the table with the edge that it gives. -/
def Evidence.Derived (T : Table) (ps : List Placed) (x : Evidence) : Prop :=
  (∃ s ∈ ps, ∃ d ∈ derivations T ps .dependency s, d.chain = x.chain ∧ d.key = x.edge.key) ∧
    x.edge.Shows x.chain

def EveryEdgeEvidenced (T : Table) (rs : List Reading) (ps : List Placed) (g : List Evidence) :
    Prop :=
  ∀ x ∈ g, x.Derived T ps ∧ Admitted rs x.chain

theorem edgeOf_eq_some {ps : List Placed} {a : Answer} {e : Edge} (h : edgeOf ps a = some e) :
    e.key = a.key ∧ e.assumes = a.assumes ∧ e.status = a.status ∧
      ∃ c, chainOf ps a.key = some c ∧ e.Shows c := by
  simp only [edgeOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨c, hc, s, hs, p, hp, i, hi, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, c, hc, ⟨s, hs, rfl, hi, rfl⟩, ⟨p, hp, rfl⟩, rfl⟩

variable {P : Programs} {T : Table} {S : Scan}

/-- Each edge stands for a derivation, and its key gives back that derivation's chain. -/
theorem Correct.edge_derived (h : Correct P) (hT : T.Ok) (wf : S.WellFormed) {e : Edge}
    (he : e ∈ P.edges T S) :
    ∃ c, chainOf S.placed e.key = some c ∧ Evidence.Derived T S.placed ⟨e, c⟩ := by
  obtain ⟨f, hf, a, ha, hea⟩ := (h .edges_exact T S hT wf e).1 he
  obtain ⟨hk, -, -, c, hc, hs⟩ := edgeOf_eq_some hea
  have hmem : a.key ∈ keys P.resolve T S .dependency :=
    List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem ha⟩
  obtain ⟨s, hsm, d, hd, hdk⟩ := (h.mem_keys hT wf).1 hmem
  have hdc := chainOf_derivation wf hsm hd
  rw [hdk, hc] at hdc
  exact ⟨c, hk ▸ hc, ⟨s, hsm, d, hd, (Option.some.inj hdc).symm, hdk.trans hk.symm⟩, hs⟩

/-- No edge is without its chain. -/
theorem Correct.evidence_edges (h : Correct P) (hT : T.Ok) (wf : S.WellFormed) :
    (evidence S.placed (P.edges T S)).map (·.edge) = P.edges T S := by
  rw [evidence, List.map_filterMap, ← List.filterMap_some (l := P.edges T S), List.filterMap_filterMap]
  refine List.filterMap_congr rfl fun e he => ?_
  obtain ⟨c, hc, -⟩ := h.edge_derived hT wf he
  simp [hc]

theorem Correct.mem_evidence (h : Correct P) (hT : T.Ok) (wf : S.WellFormed) {x : Evidence}
    (hx : x ∈ evidence S.placed (P.edges T S)) : x.Derived T S.placed := by
  simp only [evidence, List.mem_filterMap, Option.map_eq_some_iff] at hx
  obtain ⟨e, he, c, hc, rfl⟩ := hx
  obtain ⟨c', hc', hd⟩ := h.edge_derived hT wf he
  rw [hc] at hc'
  cases hc'
  exact hd

theorem Evidence.Derived.chain_mem {x : Evidence} {ps : List Placed} (h : x.Derived T ps) :
    ∀ p ∈ x.chain, p ∈ ps := by
  obtain ⟨⟨s, hs, d, hd, hc, -⟩, -⟩ := h
  exact hc ▸ Rules.chain_mem hs hd

theorem Correct.evidenced (h : Correct P) (hT : T.Ok) (wf : S.WellFormed) {rs : List Reading}
    (ha : Admitted rs S.placed) :
    EveryEdgeEvidenced T rs S.placed (evidence S.placed (P.edges T S)) := fun _ hx =>
  have hd := h.mem_evidence hT wf hx
  ⟨hd, fun p hp => ha p (hd.chain_mem p hp)⟩

/-- Each text of each observation behind an edge is the text at its span in the file that was read. -/
theorem EveryEdgeEvidenced.read {rs : List Reading} {ps : List Placed} {g : List Evidence}
    (h : EveryEdgeEvidenced T rs ps g) :
    ∀ x ∈ g, ∀ p ∈ x.chain, ∃ r, rs[p.id]? = some r ∧ FieldsRead r.text p.obs := by
  intro x hx p hp
  obtain ⟨r, hr, hf⟩ := (h x hx).2 p hp
  exact ⟨r, hr, hf.2.2.2.2.2.2.1⟩

/-- The edges and the derivations behind them leave the evidence no freedom. -/
theorem Correct.eq_evidence_iff (h : Correct P) (hT : T.Ok) (wf : S.WellFormed)
    {g : List Evidence} :
    g = evidence S.placed (P.edges T S) ↔
      g.map (·.edge) = P.edges T S ∧ ∀ x ∈ g, x.Derived T S.placed := by
  constructor
  · rintro rfl
    exact ⟨h.evidence_edges hT wf, fun x hx => h.mem_evidence hT wf hx⟩
  · rintro ⟨he, hd⟩
    rw [evidence, ← he, List.filterMap_map, ← List.filterMap_some (l := g), List.filterMap_filterMap]
    refine List.filterMap_congr rfl fun x hx => ?_
    obtain ⟨⟨s, hs, d, hdm, hc, hk⟩, -⟩ := hd x hx
    simp [← hk, chainOf_derivation wf hs hdm, hc]

/-! ## Repositories -/

theorem Edge.Shows.repoKey_eq {e e' : Edge} {c : List Placed} (h : e.Shows c) (h' : e'.Shows c) :
    e.repoKey = e'.repoKey := by
  obtain ⟨⟨s, hs, h1, h2, h3⟩, ⟨p, hp, h4⟩, -⟩ := h
  obtain ⟨⟨s', hs', h1', h2', h3'⟩, ⟨p', hp', h4'⟩, -⟩ := h'
  cases Option.some.inj (hs.symm.trans hs')
  cases Option.some.inj (hp.symm.trans hp')
  obtain ⟨⟨a, b, i, sc⟩, _⟩ := e
  obtain ⟨⟨a', b', i', sc'⟩, _⟩ := e'
  dsimp only at *
  rw [h1, h4, h3, h1', h4', h3', Option.some.inj (h2.symm.trans h2')]

/-- The edges are those of the derivations, each with the origins of its chain. -/
theorem Correct.edge_of_derivation (h : Correct P) (hT : T.Ok) (wf : S.WellFormed) {s : Placed}
    (hs : s ∈ S.placed) {d : Derivation} (hd : d ∈ derivations T S.placed .dependency s) :
    ∃ e ∈ P.edges T S, e.key = d.key ∧ e.Shows d.chain ∧ ∀ x, x ∈ e.assumes ↔ x ∈ d.origins := by
  obtain ⟨f, hf, hid⟩ := h.total T S .dependency hT wf s hs (mem_derivations.1 hd).1
  have hab : f.About S s := ⟨hs, hid.symm⟩
  obtain ⟨a, ha, hk⟩ := h .resolve_complete T S _ hT wf f hf s hab d hd
  obtain ⟨e, he, -⟩ := edgeOf_derivation hT wf hs hd hk
  obtain ⟨hek, hea, -, c, hc, hsh⟩ := edgeOf_eq_some he
  rw [hk, chainOf_derivation wf hs hd] at hc
  cases hc
  exact ⟨e, (h .edges_exact T S hT wf e).2 ⟨f, hf, a, ha, he⟩, hek.trans hk, hsh, fun x =>
    hea ▸ h .resolve_assumptions_exact T S _ hT wf f hf s hab a ha d hd hk.symm x⟩

theorem Correct.derivation_of_edge (h : Correct P) (hT : T.Ok) (wf : S.WellFormed) {e : Edge}
    (he : e ∈ P.edges T S) :
    ∃ s ∈ S.placed, ∃ d ∈ derivations T S.placed .dependency s, d.key = e.key ∧
      e.Shows d.chain ∧ ∀ x, x ∈ e.assumes ↔ x ∈ d.origins := by
  obtain ⟨c, -, ⟨s, hs, d, hd, rfl, hk⟩, hsh⟩ := h.edge_derived hT wf he
  obtain ⟨e', he', hk', -, ha⟩ := h.edge_of_derivation hT wf hs hd
  obtain rfl := List.inj_on_of_nodup_map (h .edges_nodup T S hT wf) he' he (hk'.trans hk)
  exact ⟨s, hs, d, hd, hk, hsh, ha⟩

/-- The edge between two repositories stays while one chain without the origin gives it. -/
theorem Correct.retract_repo (h : Correct P) (hT : T.Ok) (wf : S.WellFormed) (o : Assumption)
    (k : RepoKey) :
    k ∈ (P.edges T { S with placed := S.placed.filter fun p => p.origin != o }).map (·.repoKey) ↔
      k ∈ ((P.edges T S).filter fun e => !e.assumes.contains o).map (·.repoKey) := by
  have wf' := wf.filter fun p => p.origin != o
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨s, hs, d, hd, -, hsh, -⟩ := h.derivation_of_edge hT wf' he
    obtain ⟨hs, hso⟩ := List.mem_filter.1 hs
    obtain ⟨hd, hall⟩ := (mem_derivations_filter (k := fun p => p.origin != o) hso).1 hd
    obtain ⟨e', he', -, hsh', ha⟩ := h.edge_of_derivation hT wf hs hd
    refine ⟨e', ⟨he', fun hm => ?_⟩, hsh'.repoKey_eq hsh⟩
    obtain ⟨y, hy, hyo⟩ := List.mem_map.1 ((ha o).1 hm)
    simpa [hyo] using hall y hy
  · rintro ⟨e, ⟨he, hn⟩, rfl⟩
    obtain ⟨s, hs, d, hd, -, hsh, ha⟩ := h.derivation_of_edge hT wf he
    have hall : ∀ y ∈ d.chain, (y.origin != o) = true := fun y hy => by
      simpa using fun hyo => hn ((ha o).2 (List.mem_map.2 ⟨y, hy, hyo⟩))
    obtain ⟨c, hc, -⟩ := chainsAt_head (mem_derivations.1 hd).2.2
    have hso := hall s (by simp [hc])
    obtain ⟨e', he', -, hsh', -⟩ := h.edge_of_derivation hT wf' (List.mem_filter.2 ⟨hs, hso⟩)
      ((mem_derivations_filter (k := fun p => p.origin != o) hso).2 ⟨hd, hall⟩)
    exact ⟨e', he', hsh'.repoKey_eq hsh⟩

theorem Correct.impact_unique {P' : Programs} (h : Correct P) (h' : Correct P') {α : Type}
    [DecidableEq α] (es : List (α × α)) (x : α) : (P.impact α es x).Perm (P'.impact α es x) :=
  (List.perm_ext_iff_of_nodup (h .impact_nodup α es x) (h' .impact_nodup α es x)).2 fun y =>
    (h .impact_correct α es x y).trans (h' .impact_correct α es x y).symm

end Mitos.Rules
