module

public import Mitos.Core.Spec.Run
public import Mitos.Core.Spec.Chains

@[expose] public section

/-! The examples of `Mitos.Core.Spec.Run`: readings, forged and moved facts, and a bound chain
(`Spec.Chains`). They sit in their own module so that what imports the run spec, such as `run/`,
does not load the resolver examples of `Spec.Adequacy` and `Spec.Chains` (#595). -/

namespace Mitos.Run.Examples

def needSdk : Reading :=
  { repo := "web", rev := "a1", path := "go.mod", text := "é sdk", origin := .extractor "GoMod"
    role := .source
    mark := { kind := .requires, identKind := "go-module", span := ⟨3, 3⟩, scope := .runtime } }

def midChar : Reading := { needSdk with mark := { needSdk.mark with span := ⟨1, 2⟩ } }

def provSdk : Reading :=
  { repo := "sdk", rev := "b2", path := "go.mod", text := "module sdk", origin := .extractor "GoMod"
    role := .source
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
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, -, hkey⟩ := h _ (List.mem_singleton_self _)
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
      role := .source
      mark := { kind := .requires, identKind := "env", span := ⟨0, 12⟩, scope := .runtime } },
    { repo := "deploy", rev := "c", path := "web.yaml", text := "DATABASE_URL",
      origin := .humanDeclaredOutsideSource "deploy/web.yaml"
      role := .source
      mark := { kind := .binds { kind := "svc", key := "orders-db" }, identKind := "env",
                span := ⟨0, 12⟩, scope := .runtime } },
    { repo := "orders", rev := "d", path := "service.yaml", text := "orders-db",
      origin := .extractor "svc"
      role := .source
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

/-- One declaration, with the same bytes and the same mark, at four paths that differ in role. -/
def twin (path : String) (role : Role) : Reading :=
  { repo := "north", rev := "e", path, text := "Health", origin := .extractor "GoServer", role
    mark := { kind := .provides, identKind := "rpc", span := ⟨0, 6⟩, scope := .runtime } }

def twins : List Reading :=
  [twin "server.go" .source, twin "server_test.go" .test, twin "examples/server.go" .example,
    twin "health.pb.go" .generated]

/-- Equal bytes stay four facts, each with its own path, role and scope. -/
theorem admit_twins : (admit twins).map (fun l => (l.id, l.path, l.role, l.fact.scope)) =
    [(0, "server.go", .source, .runtime), (1, "server_test.go", .test, .test),
      (2, "examples/server.go", .example, .dev), (3, "health.pb.go", .generated, .runtime)] := by
  decide

/-- Only the source file registers the service. -/
theorem registrations_twins : (registrations ⟨"rpc", "Health"⟩ (admit twins)).map (·.id) = [0] := by
  decide

/-- Without the source file there is no registration, though three files still declare it. -/
theorem no_registration_without_source :
    (admit twins.tail).length = 3 ∧ registrations ⟨"rpc", "Health"⟩ (admit twins.tail) = [] := by
  decide

/-- A test's fact passed off as a source file's is not admitted. -/
theorem forged_role_not_admitted {l : Located} (hid : l.id = 1) :
    ¬ Admitted twins [{ l with role := .source }] := by
  intro h
  obtain ⟨r, hr, -, -, -, -, hrole, -⟩ := h _ (List.mem_singleton_self _)
  simp only [hid, twins, twin] at hr
  cases hr
  cases hrole

/-- Nor is it admitted in the scope its mark gave. -/
theorem unscoped_test_not_admitted {l : Located} (hid : l.id = 1) :
    ¬ Admitted twins [{ l with fact.scope := .runtime }] := by
  intro h
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, hscope, -⟩ := h _ (List.mem_singleton_self _)
  simp only [hid, twins, twin] at hr
  cases hr
  cases hscope

end Mitos.Run.Examples
