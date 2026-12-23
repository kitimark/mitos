module

public import Mitos.Core.Spec.Run
public import Mitos.Core.Spec.Chains
public import Mitos.Core.Spec.Observation.Examples

@[expose] public section

/-! The examples of `Mitos.Core.Spec.Run`: readings, refused marks, forged and moved
facts, the view, and a bound chain (`Spec.Chains`). They sit in their own module so that what
imports the run spec, such as `run/`, does not load the resolver examples of `Spec.Adequacy` and
`Spec.Chains` (#595). -/

namespace Mitos.Run.Examples

def one (type : String) (scope : Scope) (kind : String) : ObsType :=
  { name := type, scope, site := "name", shapes := [⟨["name"], some ⟨kind, [.field "name"]⟩⟩] }

def needSdk : Reading :=
  { repo := "web", rev := "a1", path := "go.mod", text := "é sdk", origin := .extractor "GoMod"
    role := .source, types := [one "need" .runtime "go-module", one "have" .runtime "go-module"]
    mark := ⟨"need", [("name", ⟨3, 3⟩)]⟩ }

def midChar : Reading := { needSdk with mark := ⟨"need", [("name", ⟨1, 2⟩)]⟩ }

def provSdk : Reading :=
  { needSdk with
    repo := "sdk", rev := "b2", text := "module sdk", mark := ⟨"have", [("name", ⟨7, 3⟩)]⟩ }

def readings : List Reading := [needSdk, midChar, provSdk]

def needHave : List ViewRow :=
  [⟨"need", .requires, "go-module"⟩, ⟨"have", .provides, "go-module"⟩]

def needFact : Located :=
  { id := 0, repo := "web", rev := "a1", path := "go.mod", origin := .extractor "GoMod"
    fact := { kind := .requires, ident := ⟨"go-module", "sdk"⟩, span := ⟨3, 3⟩ } }

def provFact : Located :=
  { id := 2, repo := "sdk", rev := "b2", path := "go.mod", origin := .extractor "GoMod"
    fact := { kind := .provides, ident := ⟨"go-module", "sdk"⟩, span := ⟨7, 3⟩ } }

theorem facts_readings : facts needHave readings = [needFact, provFact] := by decide

theorem graph_readings {R : Resolver} (hs : Spec.Sound R) :
    ∀ x ∈ graph R (facts needHave readings),
      x.chain = Chain.direct needFact provFact ∧ x.edge.key = .direct 0 2 ∧
        x.edge.repoKey = (Chain.direct needFact provFact).repoKey ∧ x.edge.through = [] := by
  intro x hx
  obtain ⟨hc, hk, hr, ht, -⟩ :=
    graph_evidenced hs (facts_wellFormed _ _) (facts_traced _ _) x hx
  have hd : derivations [needFact, provFact] = [Chain.direct needFact provFact] := by decide
  rw [facts_readings, hd, List.mem_singleton] at hc
  rw [hc] at hk hr ht
  exact ⟨hc, hk.symm, hr.symm, ht.symm⟩

/-- A fact that traces to a reading is the one that admission and the view give for its id. -/
theorem fact_of_traced {rows : List ViewRow} {rs : List Reading} {fs : List Located} {l : Located}
    (h : Traced rows rs fs) (hl : l ∈ fs) :
    ((rs[l.id]?.bind (·.place l.id)).bind (view rows)) = some l := by
  obtain ⟨r, p, hr, hp, hs⟩ := h l hl
  rw [hr, hs.1]
  simp [hp.place, view_eq_some_iff.2 hs]

theorem forged_key_not_traced :
    ¬ Traced needHave readings [{ needFact with fact.ident.key := "sdx" }] := fun h =>
  absurd (fact_of_traced h (List.mem_singleton_self _)) (by decide)

theorem moved_fact_not_traced : ¬ Traced needHave readings [{ needFact with path := "go.sum" }] :=
  fun h => absurd (fact_of_traced h (List.mem_singleton_self _)) (by decide)

def chainReadings : List Reading :=
  [ { repo := "web", rev := "a", path := "app.env", text := "DATABASE_URL", origin := .extractor "env"
      role := .source, types := [one "env.need" .runtime "env"]
      mark := ⟨"env.need", [("name", ⟨0, 12⟩)]⟩ },
    { repo := "deploy", rev := "c", path := "web.yaml", text := "DATABASE_URL",
      origin := .humanDeclaredOutsideSource "deploy/web.yaml"
      role := .source, types := [one "env.bind" .runtime "env"]
      mark := ⟨"env.bind", [("name", ⟨0, 12⟩)]⟩ },
    { repo := "orders", rev := "d", path := "service.yaml", text := "orders-db",
      origin := .extractor "svc"
      role := .source, types := [one "svc.have" .runtime "svc"]
      mark := ⟨"svc.have", [("name", ⟨0, 9⟩)]⟩ } ]

def chainRows : List ViewRow :=
  [⟨"env.need", .requires, "env"⟩, ⟨"env.bind", .binds ⟨"svc", "orders-db"⟩, "env"⟩,
    ⟨"svc.have", .provides, "svc"⟩]

theorem facts_chain : facts chainRows chainReadings = Spec.Chains.chain := by decide

def movedBind : Located := { Spec.Chains.bindDb with path := "web.yml" }

theorem forged_chain_not_evidenced :
    ¬ EveryEdgeEvidenced chainRows chainReadings [Spec.Chains.needDb, movedBind, Spec.Chains.provDb]
      [{ edge := Spec.Chains.chainEdge
         chain := Chain.bound Spec.Chains.needDb movedBind Spec.Chains.provDb }] := by
  intro h
  obtain ⟨-, -, -, -, ha⟩ := h _ (List.mem_singleton_self _)
  exact absurd (fact_of_traced ha (l := movedBind) (by
    simp only [Chain.bound, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]))
    (by decide)

theorem reversed_chain_not_evidenced :
    ¬ EveryEdgeEvidenced needHave readings [needFact, provFact]
      [{ edge := { requiringRepo := "sdk", providingRepo := "web", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 2 0, assumes := [], status := .confirmed }
         chain := Chain.direct provFact needFact }] := by
  intro h
  obtain ⟨hc, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd hc (by decide)

theorem forged_key_not_evidenced :
    ¬ EveryEdgeEvidenced needHave readings [needFact, provFact]
      [{ edge := { requiringRepo := "web", providingRepo := "sdk", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 2 0, assumes := [], status := .confirmed }
         chain := Chain.direct needFact provFact }] := by
  intro h
  obtain ⟨-, hk, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd hk (by decide)

theorem forged_repos_not_evidenced :
    ¬ EveryEdgeEvidenced needHave readings [needFact, provFact]
      [{ edge := { requiringRepo := "other", providingRepo := "sdk", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 0 2, assumes := [], status := .confirmed }
         chain := Chain.direct needFact provFact }] := by
  intro h
  obtain ⟨-, -, hr, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd hr (by decide)

theorem forged_through_not_evidenced :
    ¬ EveryEdgeEvidenced needHave readings [needFact, provFact]
      [{ edge := { requiringRepo := "web", providingRepo := "sdk", ident := ⟨"go-module", "sdk"⟩
                   scope := .runtime, key := .direct 0 2, assumes := [], status := .confirmed
                   through := ["x"] }
         chain := Chain.direct needFact provFact }] := by
  intro h
  obtain ⟨-, -, -, ht, -⟩ := h _ (List.mem_singleton_self _)
  exact absurd ht (by decide)

theorem moved_requirement_not_evidenced :
    ¬ EveryEdgeEvidenced chainRows chainReadings
      [{ Spec.Chains.needDb with path := "app.env.bak" }, Spec.Chains.bindDb, Spec.Chains.provDb]
      [{ edge := Spec.Chains.chainEdge
         chain := Chain.bound { Spec.Chains.needDb with path := "app.env.bak" } Spec.Chains.bindDb
           Spec.Chains.provDb }] := by
  intro h
  obtain ⟨-, -, -, -, ha⟩ := h _ (List.mem_singleton_self _)
  exact absurd (fact_of_traced ha List.mem_cons_self) (by decide)

theorem moved_provision_not_evidenced :
    ¬ EveryEdgeEvidenced chainRows chainReadings
      [Spec.Chains.needDb, Spec.Chains.bindDb, { Spec.Chains.provDb with path := "service.yml" }]
      [{ edge := Spec.Chains.chainEdge
         chain := Chain.bound Spec.Chains.needDb Spec.Chains.bindDb
           { Spec.Chains.provDb with path := "service.yml" } }] := by
  intro h
  obtain ⟨-, -, -, -, ha⟩ := h _ (List.mem_singleton_self _)
  exact absurd (fact_of_traced ha (l := { Spec.Chains.provDb with path := "service.yml" }) (by
    simp only [Chain.bound, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]))
    (by decide)

/-- One declaration, with the same bytes and the same mark, at six paths that differ in role. -/
def twin (path : String) (role : Role) : Reading :=
  { repo := "north", rev := "e", path, text := "Health", origin := .extractor "GoServer", role
    types := [one "server" .runtime "rpc"], mark := ⟨"server", [("name", ⟨0, 6⟩)]⟩ }

def twins : List Reading :=
  [twin "server.go" .source, twin "server_test.go" .test, twin "examples/server.go" .example,
    twin "health.pb.go" .generated, twin "third_party/server.go" .vendored,
    twin "attacks/server.go" .fixture]

def serverRows : List ViewRow := [⟨"server", .provides, "rpc"⟩]

/-- Equal bytes stay six facts, each with its own path, role and scope. -/
theorem facts_twins : (facts serverRows twins).map (fun l => (l.id, l.path, l.role, l.fact.scope)) =
    [(0, "server.go", .source, .runtime), (1, "server_test.go", .test, .test),
      (2, "examples/server.go", .example, .dev), (3, "health.pb.go", .generated, .runtime),
      (4, "third_party/server.go", .vendored, .runtime), (5, "attacks/server.go", .fixture, .test)] := by
  decide

/-- Only the source file registers the service. -/
theorem registrations_twins :
    (registrations ⟨"rpc", "Health"⟩ (facts serverRows twins)).map (·.id) = [0] := by
  decide

/-- Without the source file there is no registration, though five files still declare it. -/
theorem no_registration_without_source :
    (facts serverRows twins.tail).length = 5 ∧
      registrations ⟨"rpc", "Health"⟩ (facts serverRows twins.tail) = [] := by
  decide

/-- A test's fact passed off as a source file's traces to no reading. -/
theorem forged_role_not_traced {l : Located} (hid : l.id = 1) :
    ¬ Traced serverRows twins [{ l with role := .source }] := by
  intro h
  obtain ⟨r, p, hr, ⟨-, -, -, -, hrole, -⟩, -, -, -, -, -, hrole', -⟩ :=
    h _ (List.mem_singleton_self _)
  simp only [hid, twins, twin] at hr
  cases hr
  exact absurd (hrole'.trans hrole) (by simp)

/-- Nor does one in the scope that its type declares. -/
theorem unscoped_test_not_traced {l : Located} (hid : l.id = 1) :
    ¬ Traced serverRows twins [{ l with fact.scope := .runtime }] := by
  intro h
  obtain ⟨r, p, hr, ⟨-, -, -, -, -, -, -, -, -, t, -, -, hp, -⟩, -, -, -, -, -, -, hs, -⟩ :=
    h _ (List.mem_singleton_self _)
  simp only [hid, twins, twin] at hr
  cases hr
  exact absurd (hs.trans hp) (by simp)

open Mitos.Observation.Examples

/-! ## Admission -/

def reading (m : Mark) : Reading :=
  { repo := "web", rev := "a1", path := "go.mod", text := web.file, origin := .extractor "GoMod"
    role := .test, types := goMod.types, mark := m }

def good : Reading := reading (requirement "a" 19 "v1" 21).mark

/-- The texts come from the file, and the scope from the type and the role. -/
theorem good_placed :
    good.place 4 = some
      { id := 4, repo := "web", rev := "a1", path := "go.mod", origin := .extractor "GoMod"
        role := .test, scope := .test, gap := false, ident := some ⟨"go-module", "a"⟩
        site := ⟨19, 1⟩, obs := requirement "a" 19 "v1" 21 } := by
  decide

/-- One bad field refuses the whole mark, and the next one keeps its position as its id. -/
theorem bad_marks_refused :
    (admit [reading ⟨"go.requirement", [("module", ⟨19, 1⟩), ("version", ⟨90, 2⟩)]⟩,
      reading ⟨"go.requirement", [("module", ⟨19, 1⟩)]⟩,
      reading ⟨"go.requirement", [("version", ⟨21, 2⟩), ("module", ⟨19, 1⟩)]⟩,
      reading ⟨"go.import", [("package", ⟨19, 1⟩)]⟩, good]).map (·.id) = [4] := by
  decide

theorem mid_character_refused :
    Reading.place { good with
      text := "é", mark := ⟨"go.module", [("module", ⟨1, 1⟩)]⟩ } 0 = none := by
  decide

/-- Another role is not what the selection knew. -/
theorem moved_role_not_from {p : Placed} (h : p.role = .source) : ¬ From p good := by
  rintro ⟨-, -, -, -, hr, -⟩
  rw [h] at hr
  cases hr

/-! ## The view -/

def rows : List ViewRow :=
  [⟨"go.module", .provides, "go-module"⟩, ⟨"go.requirement", .requires, "go-module"⟩,
    ⟨"grpc.gap", .requires, "go-module"⟩, ⟨"proto.rpc", .provides, "grpc-method"⟩]

theorem good_viewed :
    (good.place 4).bind (view rows) = some
      { id := 4, repo := "web", rev := "a1", path := "go.mod", origin := .extractor "GoMod"
        role := .test
        fact := { kind := .requires, ident := ⟨"go-module", "a"⟩, span := ⟨19, 1⟩
                  scope := .test } } := by
  decide

/-- A gap is admitted and reported, and the resolver never sees it. -/
theorem gap_not_viewed :
    let r : Reading := { good with
      types := [{ name := "grpc.gap", scope := .runtime, site := "form", gap := true
                  shapes := [⟨["form"], none⟩] }]
      mark := ⟨"grpc.gap", [("form", ⟨19, 1⟩)]⟩ }
    ((r.place 0).map fun p => (p.gap, p.ident)) = some (true, none) ∧
      (r.place 0).bind (view rows) = none := by
  decide

/-- The view checks the gap mark itself, should a gap ever carry a key. -/
theorem keyed_gap_not_viewed :
    (good.place 4).bind (fun p => view rows { p with gap := true }) = none := by
  decide

/-- A key made of several fields has no one span, so it has no `Fact`. -/
theorem joined_key_not_viewed :
    let r : Reading := { good with
      text := "p S M", types := [protoRpc]
      mark := ⟨"proto.rpc", [("package", ⟨0, 1⟩), ("service", ⟨2, 1⟩), ("method", ⟨4, 1⟩)]⟩ }
    ((r.place 0).map (·.ident)) = some (some ⟨"grpc-method", "/p.S/M"⟩) ∧
      (r.place 0).bind (view rows) = none := by
  decide

end Mitos.Run.Examples
