module

public import Mitos.Core.Spec.Observation.Theorems

@[expose] public section

/-! Examples of `Mitos.Core.Spec.Observation`: a model that meets every condition, and the models,
extractors, types and marks that the conditions refuse. `rpcCheck` and `wireCheck`
have the spans of the fixture `eval/oracle/trace/testdata/status`, and `aliased` those of
`pkg/probe/grpc/grpc.go` in Kubernetes. -/

namespace Mitos.Obs.Examples

/-! ## The types that move from the five models -/

def goModule : ObsType :=
  { name := "go.module", scope := .runtime, site := "module"
    shapes := [⟨["module"], some ⟨"go-module", [.field "module"]⟩⟩] }

/-- The version is the token as the file writes it, quotes and escapes included. -/
def goRequirement : ObsType :=
  { name := "go.requirement", scope := .runtime, site := "module"
    shapes := [⟨["module", "version"], some ⟨"go-module", [.field "module"]⟩⟩] }

/-- The site is the path, since an import without an alias has no other field. -/
def goImport : ObsType :=
  { name := "go.import", scope := .runtime, site := "package"
    shapes := [⟨["package"], some ⟨"go-package", [.field "package"]⟩⟩,
      ⟨["alias", "package"], some ⟨"go-package", [.field "package"]⟩⟩] }

def goEnvRead : ObsType :=
  { name := "go.env-read", scope := .runtime, site := "key"
    shapes := [⟨["key"], some ⟨"env", [.field "key"]⟩⟩] }

def ghaUses : ObsType :=
  { name := "gha.uses", scope := .build, site := "value"
    shapes := [⟨["value"], some ⟨"gha-uses", [.field "value"]⟩⟩] }

def toyRequirement : ObsType :=
  { name := "toy.requirement", scope := .runtime, site := "name"
    shapes := [⟨["name"], some ⟨"toy", [.field "name"]⟩⟩] }

theorem retained_typesOk :
    TypesOk [goModule, goRequirement, goImport, goEnvRead, ghaUses, toyRequirement] := by decide

/-! ## An adequate model -/

/-- The model that holds in the files of a table, and in no other file. -/
def table (ts : List ObsType) (gs : List GoldenFile) : Model :=
  ⟨ts, fun s o => ∃ g ∈ gs, g.file = s ∧ o ∈ g.observations⟩

def lookup (gs : List GoldenFile) : Extractor :=
  ⟨fun s => ((gs.find? (·.file == s)).map (·.observations)).getD []⟩

def requirement (name : String) (at' : Nat) (version : String) (vat : Nat) : Observation :=
  ⟨"go.requirement", [⟨"module", ⟨at', name.utf8ByteSize⟩, name⟩,
    ⟨"version", ⟨vat, version.utf8ByteSize⟩, version⟩]⟩

def moduleLine (name : String) : Observation :=
  ⟨"go.module", [⟨"module", ⟨7, name.utf8ByteSize⟩, name⟩]⟩

/-- What a `go.mod` golden file states for an observation that names module `name`. -/
def names (name : String) (o : Observation) : GoldenFact :=
  { obs := o, ident := some ⟨"go-module", name⟩, scope := .runtime }

def web : GoldenFile :=
  { file := "module web\nrequire a v1\nrequire b v2\n"
    facts := [names "web" (moduleLine "web"), names "a" (requirement "a" 19 "v1" 21),
      names "b" (requirement "b" 32 "v2" 34)] }

def api : GoldenFile :=
  { file := "module api\nrequire a v1\n"
    facts := [names "api" (moduleLine "api"), names "a" (requirement "a" 19 "v1" 21)] }

def goMod : Model := table [goModule, goRequirement] [web, api]

private theorem goMod_holds {s : String} {o : Observation} :
    goMod.Holds s o ↔
      (web.file = s ∧ o ∈ web.observations) ∨ (api.file = s ∧ o ∈ api.observations) := by
  simp [goMod, table]

private theorem web_ne_api : web.file ≠ api.file := by decide

theorem goMod_adequate : goMod.Adequate ⟨[web, api]⟩ where
  typesOk := by decide
  exact := by
    intro g hg o
    rw [goMod_holds]
    have := web_ne_api
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [this, this.symm]
  meant := by decide
  read := by decide
  conforms := by
    intro s o h
    rcases goMod_holds.1 h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> clear h <;> revert o <;> decide
  siteUnique := by
    intro s a b ha hb
    rw [goMod_holds] at ha hb
    rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> rcases hb with ⟨h, hb⟩ | ⟨h, hb⟩
    · clear h; revert b; revert a; decide
    · exact absurd h.symm web_ne_api
    · exact absurd h web_ne_api
    · clear h; revert b; revert a; decide
  shown := by decide
  grouped := by
    intro t ht sh hsh n hn hne
    refine .inl ⟨web, List.mem_cons_self, requirement "a" 19 "v1" 21, by decide,
      requirement "b" 32 "v2" 34, by decide, by decide, ?_⟩
    simp only [← and_assoc]
    refine ⟨?_, .inl ?_⟩ <;> revert t sh n <;> decide
  told_apart := by decide

theorem lookup_meets_goMod :
    Anchored goMod (lookup [web, api]) ∧ SoundWrt goMod (lookup [web, api]) ∧
      CompleteWrt goMod (lookup [web, api]) := by
  have run : ∀ s, (lookup [web, api]).run s =
      if web.file = s then web.observations else if api.file = s then api.observations else [] := by
    intro s
    by_cases h : web.file = s <;> by_cases h' : api.file = s <;> simp [lookup, h, h']
  refine ⟨fun s => ?_, fun s o ho => ?_, fun s o ho => ?_⟩
  · rw [run]
    split
    · next h => subst h; decide
    · split
      · next h => subst h; decide
      · simp
  · rw [run] at ho
    rw [goMod_holds]
    split at ho
    · next h => exact .inl ⟨h, ho⟩
    · split at ho
      · next h => exact .inr ⟨h, ho⟩
      · simp at ho
  · rw [run]
    rcases goMod_holds.1 ho with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simpa using h
    · simpa [web_ne_api] using h

/-! ## Models and extractors that the conditions refuse -/

def lone : GoldenFile :=
  { file := "require c v3\n", facts := [names "c" (requirement "c" 8 "v3" 10)] }

/-- The model that gives each requirement the first version in its file, so `b` gets `v1`. -/
def firstVersion : Model :=
  table [goRequirement] [lone,
    { file := "require a v1\n", facts := [names "a" (requirement "a" 8 "v1" 10)] },
    { file := "require a v1\nrequire b v2\n"
      facts := [names "a" (requirement "a" 8 "v1" 10), names "b" (requirement "b" 21 "v1" 10)] }]

/-- Golden files with one requirement each agree with that model, and are refused: they cannot tell
the right version from a wrong one. -/
theorem firstVersion_not_adequate :
    ¬ firstVersion.Adequate ⟨[lone,
      { file := "require a v1\n", facts := [names "a" (requirement "a" 8 "v1" 10)] }]⟩ := by
  intro h
  rcases h.grouped goRequirement (List.mem_singleton_self _) ⟨["module", "version"], _⟩
    (List.mem_singleton_self _) "version" (by decide) (by decide) with
    ⟨g, hg, a, ha, b, hb, hab, -⟩ | h
  · revert hab b a g
    decide
  · have holds : ∀ o ∈ [requirement "a" 8 "v1" 10, requirement "b" 21 "v1" 10],
        firstVersion.Holds "require a v1\nrequire b v2\n" o := fun o ho =>
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), rfl, ho⟩
    have := h _ _ _ (holds _ List.mem_cons_self)
      (holds _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) rfl rfl
    revert this
    decide

/-- One document that names an environment and a workload, as the whole of a file. -/
def workload : ObsType :=
  { name := "workload", scope := .runtime, site := "workload"
    shapes := [⟨["environment", "workload"], none⟩] }

def prod : GoldenFile :=
  { file := "env: prod\nworkload: web\n"
    facts := [⟨⟨"workload", [⟨"environment", ⟨5, 4⟩, "prod"⟩, ⟨"workload", ⟨20, 3⟩, "web"⟩]⟩,
      none, .runtime, false⟩] }

/-- No file has two occurrences of it, so no golden file can show two. -/
theorem once_per_file_grouped {ex : ModelExamples} {sh : Shape} {n : String} :
    Grouped (table [workload] [prod]) ex workload sh n := by
  refine .inr fun s a b ha hb _ _ => ?_
  simp only [table, List.mem_singleton, exists_eq_left, prod, GoldenFile.observations,
    List.map_cons, List.map_nil] at ha hb
  exact ha.2.trans hb.2.symm

/-- The golden files state each identity, so a requirement keyed by its version is refused. -/
theorem wrong_key_not_adequate {H : String → Observation → Prop} :
    ¬ Model.Adequate ⟨[goModule, { goRequirement with
      shapes := [⟨["module", "version"], some ⟨"go-module", [.field "version"]⟩⟩] }], H⟩
      ⟨[web, api]⟩ := fun h => by
  have := h.meant web List.mem_cons_self
  dsimp only at this
  revert this
  decide

/-- A type whose key is left out never joins, and is refused too. -/
theorem missing_key_not_adequate {H : String → Observation → Prop} :
    ¬ Model.Adequate ⟨[{ goModule with shapes := [⟨["module"], none⟩] }, goRequirement], H⟩
      ⟨[web, api]⟩ := fun h => by
  have := h.meant web List.mem_cons_self
  dsimp only at this
  revert this
  decide

theorem wrong_scope_not_adequate {H : String → Observation → Prop} :
    ¬ Model.Adequate ⟨[goModule, { goRequirement with scope := .test }], H⟩ ⟨[web, api]⟩ := by
  intro h
  have := h.meant web List.mem_cons_self
  dsimp only at this
  revert this
  decide

/-- Module `a` with the version of `b`: each field is read in the file, and the pair is wrong. -/
def spliced : Observation := requirement "a" 19 "v2" 34

theorem spliced_reads : Conforms goMod.types spliced ∧ FieldsRead web.file spliced := by decide

theorem spliced_not_sound {x : Extractor} (h : spliced ∈ x.run web.file) : ¬ SoundWrt goMod x :=
  fun hs => absurd ((goMod_adequate.exact web List.mem_cons_self spliced).1 (hs _ _ h)) (by decide)

/-- A model that holds the splice next to what it was made from is refused, whatever its golden
files are. -/
theorem splice_not_adequate {H : String → Observation → Prop} {s : String} {ex : ModelExamples}
    (ha : H s (requirement "a" 19 "v1" 21)) (hc : H s spliced) :
    ¬ Model.Adequate ⟨goMod.types, H⟩ ex := fun h => by
  have := h.siteUnique s _ _ ha hc rfl
    (show (site? goMod.types _).map _ = (site? goMod.types _).map _ by decide)
  revert this; decide

def read (start : Nat) : Observation := ⟨"go.env-read", [⟨"key", ⟨start, 1⟩, "A"⟩]⟩

def twice : GoldenFile :=
  ⟨"Getenv(\"A\") Getenv(\"A\")", [⟨read 8, some ⟨"env", "A"⟩, .runtime, false⟩,
    ⟨read 20, some ⟨"env", "A"⟩, .runtime, false⟩]⟩

/-- One of two reads of `A`: the old completeness, which asks only for the key, allowed it. -/
theorem first_read_not_complete :
    ¬ CompleteWrt (table [goEnvRead] [twice]) ⟨fun _ => [read 8]⟩ := fun h =>
  absurd (h twice.file (read 20) ⟨twice, List.mem_singleton_self _, rfl, by decide⟩) (by decide)

theorem repeated_read_not_anchored :
    ¬ Anchored (table [goEnvRead] [twice]) ⟨fun _ => [read 8, read 8]⟩ := fun h =>
  absurd (h twice.file).2 (by decide)

theorem reversed_reads_not_anchored :
    ¬ Anchored (table [goEnvRead] [twice]) ⟨fun _ => [read 20, read 8]⟩ := fun h =>
  absurd (h twice.file).2 (by decide)

/-- A declared shape that no golden file shows is refused. -/
theorem unshown_alias_not_adequate {H : String → Observation → Prop} :
    ¬ Model.Adequate ⟨[goImport], H⟩
      ⟨[⟨"import \"a/b\"", [⟨⟨"go.import", [⟨"package", ⟨8, 3⟩, "a/b"⟩]⟩,
        some ⟨"go-package", "a/b"⟩, .runtime, false⟩]⟩]⟩ := fun h =>
  absurd (h.shown goImport (List.mem_singleton_self _) ⟨["alias", "package"], _⟩
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))) (by decide)

/-! ## Types -/

/-- A gap with a key would join. -/
theorem keyed_gap_refused : ¬ TypesOk [{ goImport with gap := true }] := by decide

theorem site_outside_a_shape_refused : ¬ TypesOk [{ goImport with site := "alias" }] := by decide

/-- A key with no field is the same in every file. -/
theorem fixed_key_refused :
    ¬ TypesOk [{ goModule with shapes := [⟨["module"], some ⟨"go-module", [.lit "x"]⟩⟩] }] := by
  decide

theorem key_from_undeclared_field_refused :
    ¬ TypesOk [{ goModule with
      shapes := [⟨["module"], some ⟨"go-module", [.field "version"]⟩⟩] }] := by
  decide

/-! ## Keys -/

def protoRpc : ObsType :=
  { name := "proto.rpc", scope := .runtime, site := "method"
    shapes := [⟨["package", "service", "method"], some ⟨"grpc-method",
      [.lit "/", .field "package", .lit ".", .field "service", .lit "/", .field "method"]⟩⟩] }

def wireOperation : ObsType :=
  { name := "grpc.wire-operation", scope := .runtime, site := "operation"
    shapes := [⟨["operation"], some ⟨"grpc-method", [.field "operation"]⟩⟩] }

def rpcCheck : Observation :=
  ⟨"proto.rpc", [⟨"package", ⟨28, 15⟩, "mitos.status.v1"⟩, ⟨"service", ⟨114, 6⟩, "Status"⟩,
    ⟨"method", ⟨129, 5⟩, "Check"⟩]⟩

def wireCheck : Observation :=
  ⟨"grpc.wire-operation", [⟨"operation", ⟨582, 29⟩, "/mitos.status.v1.Status/Check"⟩]⟩

/-- Three fields and one string name the same method. -/
theorem rpc_names_wire_operation :
    ident? [protoRpc, wireOperation] rpcCheck =
        some ⟨"grpc-method", "/mitos.status.v1.Status/Check"⟩ ∧
      ident? [protoRpc, wireOperation] wireCheck = ident? [protoRpc, wireOperation] rpcCheck := by
  decide

/-- The import of a module's root package has the module's text and not its identity. -/
theorem module_is_not_package :
    ident? [goModule, goImport] ⟨"go.module", [⟨"module", ⟨7, 22⟩, "google.golang.org/grpc"⟩]⟩ ≠
      ident? [goModule, goImport]
        ⟨"go.import", [⟨"package", ⟨644, 22⟩, "google.golang.org/grpc"⟩]⟩ := by
  decide

def aliased : Observation :=
  ⟨"go.import", [⟨"alias", ⟨786, 10⟩, "grpchealth"⟩,
    ⟨"package", ⟨798, 44⟩, "google.golang.org/grpc/health/grpc_health_v1"⟩]⟩

theorem alias_not_in_key :
    ident? [goImport] aliased =
      some ⟨"go-package", "google.golang.org/grpc/health/grpc_health_v1"⟩ := by
  decide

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

end Mitos.Obs.Examples
