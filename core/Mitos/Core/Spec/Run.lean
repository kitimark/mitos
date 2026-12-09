module

public import Mitos.Core.Spec.Chains

@[expose] public section

namespace Mitos.Run

/-- What a worker prints for a fact: all of it but the key. -/
structure Mark where
  kind      : FactKind
  identKind : String
  span      : Span
  scope     : Scope
  deriving DecidableEq, Repr

structure Reading where
  repo   : String
  rev    : String
  path   : String
  text   : String
  origin : Assumption
  mark   : Mark
  deriving DecidableEq, Repr

/-- The reading at position `i` gives the fact with id `i`, keyed by the text at its span.
A reading whose span does not read gives none. -/
def admit (rs : List Reading) : List Located :=
  rs.zipIdx.filterMap fun (r, i) => (r.mark.span.text r.text.toList).map fun key =>
    { id := i, repo := r.repo, rev := r.rev, path := r.path, origin := r.origin
      fact := { kind := r.mark.kind, ident := { kind := r.mark.identKind, key := String.ofList key }
                span := r.mark.span, scope := r.mark.scope } }

def Admitted (rs : List Reading) (fs : List Located) : Prop :=
  ∀ l ∈ fs, ∃ r, rs[l.id]? = some r ∧
    l.repo = r.repo ∧ l.rev = r.rev ∧ l.path = r.path ∧ l.origin = r.origin ∧
    l.fact.kind = r.mark.kind ∧ l.fact.ident.kind = r.mark.identKind ∧
    l.fact.span = r.mark.span ∧ l.fact.scope = r.mark.scope ∧
    l.fact.span.text r.text.toList = some l.fact.ident.key.toList

structure Evidence where
  edge  : Edge
  chain : Chain
  deriving DecidableEq, Repr

def chainOf (fs : List Located) : Derivation → Option Chain
  | .direct r p => do
    let fr ← fs.find? (·.id == r)
    let fp ← fs.find? (·.id == p)
    pure (Chain.direct fr fp)
  | .bound r b p => do
    let fr ← fs.find? (·.id == r)
    let fb ← fs.find? (·.id == b)
    let fp ← fs.find? (·.id == p)
    pure (Chain.bound fr fb fp)

def graph (R : Resolver) (fs : List Located) : List Evidence :=
  (R fs).edges.filterMap fun e => (chainOf fs e.key).map fun c => { edge := e, chain := c }

def EveryEdgeEvidenced (rs : List Reading) (fs : List Located) (g : List Evidence) : Prop :=
  ∀ x ∈ g, x.chain ∈ derivations fs ∧ x.chain.key = x.edge.key ∧
    x.chain.repoKey = x.edge.repoKey ∧ x.chain.through = x.edge.through ∧
    Admitted rs (x.chain.requirement :: x.chain.via ++ [x.chain.provision])

theorem admit_admitted (rs : List Reading) : Admitted rs (admit rs) := by
  intro l hl
  simp only [admit, List.mem_filterMap, Option.map_eq_some_iff] at hl
  obtain ⟨⟨r, i⟩, hri, key, hkey, rfl⟩ := hl
  exact ⟨r, List.mk_mem_zipIdx_iff_getElem?.1 hri, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [String.toList_ofList]; exact hkey⟩

theorem admit_accounts (rs : List Reading) :
    (admit rs).map (·.id) =
      (rs.zipIdx.filter fun x => (x.1.mark.span.text x.1.text.toList).isSome).map (·.2) := by
  rw [admit, List.map_filterMap, ← List.filterMap_eq_map', List.filterMap_filter]
  congr 1
  funext x
  cases h : x.1.mark.span.text x.1.text.toList <;>
    simp only [h, Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte]

theorem admit_wellFormed (rs : List Reading) : WellFormed (admit rs) := by
  unfold WellFormed
  rw [admit_accounts]
  refine (List.Sublist.map _ List.filter_sublist).nodup ?_
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

private theorem admitted_eq {rs : List Reading} {fs gs : List Located} (hf : Admitted rs fs)
    (hg : Admitted rs gs) {l l' : Located} (hl : l ∈ fs) (hl' : l' ∈ gs) (hid : l.id = l'.id) :
    l = l' := by
  obtain ⟨r, hr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hf l hl
  obtain ⟨r', hr', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ := hg l' hl'
  rw [hid, hr'] at hr
  cases hr
  obtain ⟨id, repo, rev, path, ⟨kind, ⟨ik, key⟩, span, scope⟩, origin⟩ := l
  obtain ⟨id', repo', rev', path', ⟨kind', ⟨ik', key'⟩, span', scope'⟩, origin'⟩ := l'
  dsimp only at *
  subst_vars
  obtain rfl := String.toList_inj.1 (Option.some.inj (h9.symm.trans h9'))
  rfl

theorem eq_admit_iff {rs : List Reading} {fs : List Located} :
    fs = admit rs ↔ Admitted rs fs ∧
      fs.map (·.id) =
        (rs.zipIdx.filter fun x => (x.1.mark.span.text x.1.text.toList).isSome).map (·.2) := by
  constructor
  · rintro rfl
    exact ⟨admit_admitted rs, admit_accounts rs⟩
  · rintro ⟨ha, hids⟩
    rw [← admit_accounts] at hids
    have hlen : fs.length = (admit rs).length := by
      simpa only [List.length_map] using congrArg List.length hids
    refine List.ext_getElem hlen fun i h₁ h₂ => admitted_eq ha (admit_admitted rs)
      (List.getElem_mem h₁) (List.getElem_mem h₂) ?_
    have := congrArg (·[i]?) hids
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      Option.map_some, Option.some.injEq] at this
    exact this

private theorem of_find?_id {fs : List Located} {i : Nat} {l : Located}
    (h : fs.find? (·.id == i) = some l) : l ∈ fs ∧ l.id = i :=
  ⟨List.mem_of_find?_eq_some h, beq_iff_eq.1 (List.find?_some (p := fun y : Located => y.id == i) h)⟩

private theorem find?_id {fs : List Located} (wf : WellFormed fs) {l : Located} (hl : l ∈ fs) :
    fs.find? (·.id == l.id) = some l := by
  have hs : (fs.find? (·.id == l.id)).isSome := List.find?_isSome.2 ⟨l, hl, beq_self_eq_true _⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨hxm, hid⟩ := of_find?_id hx
  have hne := List.pairwise_map.1 wf
  rw [hx, List.Pairwise.forall_of_forall_of_flip (R := fun a b : Located => a.id = b.id → a = b)
    (fun _ _ _ => rfl) (hne.imp fun h e => absurd e h) (hne.imp fun h e => absurd e.symm h)
    hxm hl hid]

theorem chainOf_eq_some {fs : List Located} (wf : WellFormed fs) {k : Derivation} {c : Chain} :
    chainOf fs k = some c ↔ c.key = k ∧
      ((∃ r ∈ fs, ∃ p ∈ fs, c = Chain.direct r p) ∨
        ∃ r ∈ fs, ∃ b ∈ fs, ∃ p ∈ fs, c = Chain.bound r b p) := by
  constructor
  · intro h
    cases k with
    | direct r p =>
      simp only [chainOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨fr, hr, fp, hp, rfl⟩ := h
      obtain ⟨hrm, rfl⟩ := of_find?_id hr
      obtain ⟨hpm, rfl⟩ := of_find?_id hp
      exact ⟨rfl, .inl ⟨fr, hrm, fp, hpm, rfl⟩⟩
    | bound r b p =>
      simp only [chainOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨fr, hr, fb, hb, fp, hp, rfl⟩ := h
      obtain ⟨hrm, rfl⟩ := of_find?_id hr
      obtain ⟨hbm, rfl⟩ := of_find?_id hb
      obtain ⟨hpm, rfl⟩ := of_find?_id hp
      exact ⟨rfl, .inr ⟨fr, hrm, fb, hbm, fp, hpm, rfl⟩⟩
  · rintro ⟨rfl, ⟨r, hr, p, hp, rfl⟩ | ⟨r, hr, b, hb, p, hp, rfl⟩⟩
    · simp only [chainOf, Chain.direct, find?_id wf hr, find?_id wf hp, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some]
    · simp only [chainOf, Chain.bound, find?_id wf hr, find?_id wf hb, find?_id wf hp,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some]

private theorem chainOf_derivation {fs : List Located} (wf : WellFormed fs) {c : Chain}
    (hc : c ∈ derivations fs) : chainOf fs c.key = some c := by
  refine (chainOf_eq_some wf).2 ⟨rfl, ?_⟩
  rcases mem_derivations.mp hc with ⟨r, hr, p, hp, -, rfl⟩ | ⟨r, hr, b, hb, p, hp, -, rfl⟩
  · exact .inl ⟨r, hr, p, hp, rfl⟩
  · exact .inr ⟨r, hr, b, hb, p, hp, rfl⟩

private theorem chain_facts_mem {fs : List Located} {c : Chain} (hc : c ∈ derivations fs) :
    ∀ l ∈ c.requirement :: c.via ++ [c.provision], l ∈ fs := by
  rcases mem_derivations.mp hc with ⟨r, hr, p, hp, -, rfl⟩ | ⟨r, hr, b, hb, p, hp, -, rfl⟩
  · simp only [Chain.direct, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro l (rfl | rfl) <;> assumption
  · simp only [Chain.bound, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro l (rfl | rfl | rfl) <;> assumption

theorem graph_keeps_edges {R : Resolver} {fs : List Located} (hs : Spec.Sound R)
    (wf : WellFormed fs) : (graph R fs).map (·.edge) = (R fs).edges := by
  rw [graph, List.map_filterMap, ← List.map_inj_right fun _ _ => Option.some.inj,
    List.map_filterMap_some_eq_filter_map_isSome, List.map_congr_left (g := some) fun e he => ?_,
    List.filter_eq_self.2 (List.forall_mem_map.2 fun _ _ => rfl)]
  obtain ⟨c, hc, hk, -, -⟩ := hs fs wf e he
  rw [← hk, chainOf_derivation wf hc]
  rfl

private theorem mem_graph {R : Resolver} {fs : List Located} (hs : Spec.Sound R)
    (wf : WellFormed fs) {x : Evidence} (hx : x ∈ graph R fs) :
    x.chain ∈ derivations fs ∧ x.chain.key = x.edge.key ∧
      x.chain.repoKey = x.edge.repoKey ∧ x.chain.through = x.edge.through := by
  simp only [graph, List.mem_filterMap, Option.map_eq_some_iff] at hx
  obtain ⟨e, he, c', hc', rfl⟩ := hx
  obtain ⟨c, hc, hk, hr, ht⟩ := hs fs wf e he
  rw [← hk, chainOf_derivation wf hc] at hc'
  cases hc'
  exact ⟨hc, hk, hr, ht⟩

theorem graph_evidenced {R : Resolver} {rs : List Reading} {fs : List Located}
    (hs : Spec.Sound R) (wf : WellFormed fs) (ha : Admitted rs fs) :
    EveryEdgeEvidenced rs fs (graph R fs) := by
  intro x hx
  obtain ⟨hc, hk, hr, ht⟩ := mem_graph hs wf hx
  exact ⟨hc, hk, hr, ht, fun l hl => ha l (chain_facts_mem hc l hl)⟩

theorem graph_chain_facts_read {R : Resolver} {rs : List Reading} (hs : Spec.Sound R) :
    ∀ x ∈ graph R (admit rs), ∀ l ∈ x.chain.requirement :: x.chain.via ++ [x.chain.provision],
      ∃ r, rs[l.id]? = some r ∧ l.fact.span.text r.text.toList = some l.fact.ident.key.toList := by
  intro x hx l hl
  obtain ⟨-, -, -, -, ha⟩ := graph_evidenced hs (admit_wellFormed rs) (admit_admitted rs) x hx
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, hk⟩ := ha l hl
  exact ⟨r, hr, hk⟩

private theorem evidence_eq {x y : Evidence} (he : x.edge = y.edge) (hc : x.chain = y.chain) :
    x = y := by
  obtain ⟨e, c⟩ := x
  obtain ⟨e', c'⟩ := y
  dsimp only at he hc
  subst he hc
  rfl

theorem eq_graph_iff {R : Resolver} {fs : List Located} (hs : Spec.Sound R) (wf : WellFormed fs)
    {g : List Evidence} :
    g = graph R fs ↔ g.map (·.edge) = (R fs).edges ∧
      ∀ x ∈ g, x.chain ∈ derivations fs ∧ x.chain.key = x.edge.key := by
  constructor
  · rintro rfl
    exact ⟨graph_keeps_edges hs wf, fun x hx => ⟨(mem_graph hs wf hx).1, (mem_graph hs wf hx).2.1⟩⟩
  · rintro ⟨hedges, hg⟩
    rw [← graph_keeps_edges hs wf] at hedges
    have hlen : g.length = (graph R fs).length := by
      simpa only [List.length_map] using congrArg List.length hedges
    refine List.ext_getElem hlen fun i h₁ h₂ => ?_
    have he : g[i].edge = (graph R fs)[i].edge := by
      have := congrArg (·[i]?) hedges
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
        Option.map_some, Option.some.injEq] at this
      exact this
    obtain ⟨hc, hk⟩ := hg _ (List.getElem_mem h₁)
    obtain ⟨hc', hk', -⟩ := mem_graph hs wf (List.getElem_mem h₂)
    exact evidence_eq he (derivations_key_inj wf hc hc' (by rw [hk, hk', he]))

namespace Examples

def needSdk : Reading :=
  { repo := "web", rev := "a1", path := "go.mod", text := "é sdk", origin := .extractor "GoMod"
    mark := { kind := .requires, identKind := "go-module", span := ⟨3, 3⟩, scope := .runtime } }

def midChar : Reading := { needSdk with mark := { needSdk.mark with span := ⟨1, 2⟩ } }

def provSdk : Reading :=
  { repo := "sdk", rev := "b2", path := "go.mod", text := "module sdk", origin := .extractor "GoMod"
    mark := { kind := .provides, identKind := "go-module", span := ⟨7, 3⟩, scope := .runtime } }

def readings : List Reading := [needSdk, midChar, provSdk]

def needFact : Located :=
  { id := 0, repo := "web", rev := "a1", path := "go.mod", origin := .extractor "GoMod"
    fact := { kind := .requires, ident := ⟨"go-module", "sdk"⟩, span := ⟨3, 3⟩ } }

def provFact : Located :=
  { id := 2, repo := "sdk", rev := "b2", path := "go.mod", origin := .extractor "GoMod"
    fact := { kind := .provides, ident := ⟨"go-module", "sdk"⟩, span := ⟨7, 3⟩ } }

theorem admit_readings : admit readings = [needFact, provFact] := by
  have h0 : needSdk.mark.span.text needSdk.text.toList = some "sdk".toList := by decide
  have h1 : midChar.mark.span.text midChar.text.toList = none := by decide
  have h2 : provSdk.mark.span.text provSdk.text.toList = some "sdk".toList := by decide
  simp only [admit, readings, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons,
    List.filterMap_nil, h0, h1, h2, Option.map_some, Option.map_none, String.ofList_toList]
  rfl

theorem graph_readings {R : Resolver} (hs : Spec.Sound R) :
    ∀ x ∈ graph R (admit readings),
      x.chain = Chain.direct needFact provFact ∧ x.edge.key = .direct 0 2 ∧
        x.edge.repoKey = (Chain.direct needFact provFact).repoKey ∧ x.edge.through = [] := by
  intro x hx
  obtain ⟨hc, hk, hr, ht, -⟩ := graph_evidenced hs (admit_wellFormed _) (admit_admitted _) x hx
  have hd : derivations [needFact, provFact] = [Chain.direct needFact provFact] := by decide
  rw [admit_readings, hd, List.mem_singleton] at hc
  rw [hc] at hk hr ht
  exact ⟨hc, hk.symm, hr.symm, ht.symm⟩

theorem forged_key_not_admitted :
    ¬ Admitted readings [{ needFact with fact.ident.key := "sdx" }] := by
  intro h
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, hkey⟩ := h _ (List.mem_singleton_self _)
  simp only [readings, needFact] at hr
  cases hr
  revert hkey
  decide

theorem moved_fact_not_admitted : ¬ Admitted readings [{ needFact with path := "go.sum" }] := by
  intro h
  obtain ⟨r, hr, -, -, hpath, -⟩ := h _ (List.mem_singleton_self _)
  simp only [readings, needFact] at hr
  cases hr
  exact absurd (congrArg String.toList hpath) (by decide)

def chainReadings : List Reading :=
  [ { repo := "web", rev := "a", path := "app.env", text := "DATABASE_URL", origin := .extractor "env"
      mark := { kind := .requires, identKind := "env", span := ⟨0, 12⟩, scope := .runtime } },
    { repo := "deploy", rev := "c", path := "web.yaml", text := "DATABASE_URL",
      origin := .humanDeclaredOutsideSource "deploy/web.yaml"
      mark := { kind := .binds { kind := "svc", key := "orders-db" }, identKind := "env",
                span := ⟨0, 12⟩, scope := .runtime } },
    { repo := "orders", rev := "d", path := "service.yaml", text := "orders-db",
      origin := .extractor "svc"
      mark := { kind := .provides, identKind := "svc", span := ⟨0, 9⟩, scope := .runtime } } ]

def movedBind : Located := { Spec.Chains.bindDb with path := "web.yml" }

theorem forged_chain_not_evidenced :
    ¬ EveryEdgeEvidenced chainReadings [Spec.Chains.needDb, movedBind, Spec.Chains.provDb]
      [{ edge := Spec.Chains.chainEdge
         chain := Chain.bound Spec.Chains.needDb movedBind Spec.Chains.provDb }] := by
  intro h
  obtain ⟨-, -, -, -, ha⟩ := h _ (List.mem_singleton_self _)
  obtain ⟨r, hr, -, -, hpath, -⟩ := ha movedBind (by
    simp only [Chain.bound, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
  simp only [chainReadings, movedBind, Spec.Chains.bindDb] at hr
  cases hr
  exact absurd (congrArg String.toList hpath) (by decide)

theorem reversed_chain_not_evidenced :
    ¬ EveryEdgeEvidenced readings [needFact, provFact]
      [{ edge := { requiringRepo := "sdk", providingRepo := "web", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 2 0, assumes := [], status := .confirmed }
         chain := Chain.direct provFact needFact }] := by
  intro h
  obtain ⟨hc, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd hc (by decide)

theorem forged_key_not_evidenced :
    ¬ EveryEdgeEvidenced readings [needFact, provFact]
      [{ edge := { requiringRepo := "web", providingRepo := "sdk", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 2 0, assumes := [], status := .confirmed }
         chain := Chain.direct needFact provFact }] := by
  intro h
  obtain ⟨-, hk, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd hk (by decide)

theorem forged_repos_not_evidenced :
    ¬ EveryEdgeEvidenced readings [needFact, provFact]
      [{ edge := { requiringRepo := "other", providingRepo := "sdk", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 0 2, assumes := [], status := .confirmed }
         chain := Chain.direct needFact provFact }] := by
  intro h
  obtain ⟨-, -, hr, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd hr (by decide)

theorem forged_through_not_evidenced :
    ¬ EveryEdgeEvidenced readings [needFact, provFact]
      [{ edge := { requiringRepo := "web", providingRepo := "sdk", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 0 2, assumes := [], status := .confirmed
                   through := ["x"] }
         chain := Chain.direct needFact provFact }] := by
  intro h
  obtain ⟨-, -, -, ht, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd ht (by decide)

theorem moved_requirement_not_evidenced :
    ¬ EveryEdgeEvidenced chainReadings
      [{ Spec.Chains.needDb with path := "app.env.bak" }, Spec.Chains.bindDb, Spec.Chains.provDb]
      [{ edge := Spec.Chains.chainEdge
         chain := Chain.bound { Spec.Chains.needDb with path := "app.env.bak" } Spec.Chains.bindDb
           Spec.Chains.provDb }] := by
  intro h
  obtain ⟨-, -, -, -, ha⟩ := h _ (List.mem_singleton_self _)
  obtain ⟨r, hr, -, -, hpath, -⟩ := ha _ (List.mem_cons_self ..)
  simp only [chainReadings, Chain.bound, Spec.Chains.needDb] at hr
  cases hr
  exact absurd (congrArg String.toList hpath) (by decide)

theorem moved_provision_not_evidenced :
    ¬ EveryEdgeEvidenced chainReadings
      [Spec.Chains.needDb, Spec.Chains.bindDb, { Spec.Chains.provDb with path := "service.yml" }]
      [{ edge := Spec.Chains.chainEdge
         chain := Chain.bound Spec.Chains.needDb Spec.Chains.bindDb
           { Spec.Chains.provDb with path := "service.yml" } }] := by
  intro h
  obtain ⟨-, -, -, -, ha⟩ := h _ (List.mem_singleton_self _)
  obtain ⟨r, hr, -, -, hpath, -⟩ := ha { Spec.Chains.provDb with path := "service.yml" } (by
    simp only [Chain.bound, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
  simp only [chainReadings, Spec.Chains.provDb] at hr
  cases hr
  exact absurd (congrArg String.toList hpath) (by decide)

end Examples

end Mitos.Run
