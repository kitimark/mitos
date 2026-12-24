module

public import Mitos.Core.Spec.Run
public import Mitos.Core.Spec.Observation.Examples

@[expose] public section

/-! The examples of `Mitos.Core.Spec.Run`: readings, refused marks, and forged and moved observations.
Those of a chain are in `Mitos.Core.Spec.Rules.Evidence.Examples`. They sit in their own modules so that
what imports the run spec, such as `run/`, does not load them (#595). -/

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

def needPlaced : Placed :=
  { id := 0, repo := "web", rev := "a1", path := "go.mod", origin := .extractor "GoMod"
    role := .source, scope := .runtime, gap := false, ident := some ⟨"go-module", "sdk"⟩
    site := ⟨3, 3⟩, obs := ⟨"need", [⟨"name", ⟨3, 3⟩, "sdk"⟩]⟩ }

def provPlaced : Placed :=
  { needPlaced with
    id := 2, repo := "sdk", rev := "b2", site := ⟨7, 3⟩, obs := ⟨"have", [⟨"name", ⟨7, 3⟩, "sdk"⟩]⟩ }

/-- The second mark cuts a character, so its position stays unused. -/
theorem admit_readings : admit readings = [needPlaced, provPlaced] := by decide

/-- An observation that comes from a reading is the one that admission gives for its id. -/
theorem place_of_admitted {rs : List Reading} {ps : List Placed} {p : Placed}
    (h : Admitted rs ps) (hp : p ∈ ps) : (rs[p.id]?.bind (·.place p.id)) = some p := by
  obtain ⟨r, hr, hf⟩ := h p hp
  simp [hr, hf.place]

theorem forged_key_not_admitted :
    ¬ Admitted readings [{ needPlaced with ident := some ⟨"go-module", "sdx"⟩ }] := fun h =>
  absurd (place_of_admitted h (List.mem_singleton_self _)) (by decide)

theorem forged_text_not_admitted :
    ¬ Admitted readings [{ needPlaced with obs := ⟨"need", [⟨"name", ⟨3, 3⟩, "sdx"⟩]⟩ }] := fun h =>
  absurd (place_of_admitted h (List.mem_singleton_self _)) (by decide)

theorem moved_observation_not_admitted :
    ¬ Admitted readings [{ needPlaced with path := "go.sum" }] := fun h =>
  absurd (place_of_admitted h (List.mem_singleton_self _)) (by decide)

/-- One declaration, with the same bytes and the same mark, at six paths that differ in role. -/
def twin (path : String) (role : Role) : Reading :=
  { repo := "north", rev := "e", path, text := "Health", origin := .extractor "GoServer", role
    types := [one "server" .runtime "rpc"], mark := ⟨"server", [("name", ⟨0, 6⟩)]⟩ }

def twins : List Reading :=
  [twin "server.go" .source, twin "server_test.go" .test, twin "examples/server.go" .example,
    twin "health.pb.go" .generated, twin "third_party/server.go" .vendored,
    twin "attacks/server.go" .fixture]

/-- Equal bytes stay six observations, each with its own path, role and scope. -/
theorem admit_twins : (admit twins).map (fun p => (p.id, p.path, p.role, p.scope)) =
    [(0, "server.go", .source, .runtime), (1, "server_test.go", .test, .test),
      (2, "examples/server.go", .example, .dev), (3, "health.pb.go", .generated, .runtime),
      (4, "third_party/server.go", .vendored, .runtime), (5, "attacks/server.go", .fixture, .test)] := by
  decide

/-- Only the source file registers the service. -/
theorem registrations_twins :
    (registrations ["server"] ⟨"rpc", "Health"⟩ (admit twins)).map (·.id) = [0] := by
  decide

/-- What requires a key does not register it, though it carries the same identity. -/
theorem requirement_not_registered :
    (admit [twin "server.go" .source]).map (·.ident) = [some ⟨"rpc", "Health"⟩] ∧
      registrations ["registration"] ⟨"rpc", "Health"⟩ (admit [twin "server.go" .source]) = [] := by
  decide

/-- Without the source file there is no registration, though five files still declare it. -/
theorem no_registration_without_source :
    (admit twins.tail).length = 5 ∧ registrations ["server"] ⟨"rpc", "Health"⟩ (admit twins.tail) = [] := by
  decide

/-- A test's observation passed off as a source file's comes from no reading. -/
theorem forged_role_not_admitted {p : Placed} (hid : p.id = 1) :
    ¬ Admitted twins [{ p with role := .source }] := by
  intro h
  obtain ⟨r, hr, -, -, -, -, hrole, -⟩ := h _ (List.mem_singleton_self _)
  simp only [hid, twins, twin] at hr
  cases hr
  exact absurd hrole (by simp)

/-- Nor does one in the scope that its type declares. -/
theorem unscoped_test_not_admitted {p : Placed} (hid : p.id = 1) :
    ¬ Admitted twins [{ p with scope := .runtime }] := by
  intro h
  obtain ⟨r, hr, -, -, -, -, -, -, -, -, -, t, -, -, hs, -⟩ := h _ (List.mem_singleton_self _)
  simp only [hid, twins, twin] at hr
  cases hr
  exact absurd hs (by simp)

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

/-- A gap is admitted and reported, and it has no key. -/
theorem gap_placed :
    let r : Reading := { good with
      types := [{ name := "grpc.gap", scope := .runtime, site := "form", gap := true
                  shapes := [⟨["form"], none⟩] }]
      mark := ⟨"grpc.gap", [("form", ⟨19, 1⟩)]⟩ }
    ((r.place 0).map fun p => (p.gap, p.ident)) = some (true, none) := by
  decide

/-- A gap registers nothing, should one ever carry a key. -/
theorem keyed_gap_not_registered :
    let p : Placed := { needPlaced with ident := some ⟨"rpc", "Health"⟩ }
    registrations [p.obs.type] ⟨"rpc", "Health"⟩ [p] = [p] ∧
      registrations [p.obs.type] ⟨"rpc", "Health"⟩ [{ p with gap := true }] = [] := by
  decide

/-- A key made of several fields is a key like any other. -/
theorem joined_key_placed :
    let r : Reading := { good with
      text := "p S M", types := [protoRpc]
      mark := ⟨"proto.rpc", [("package", ⟨0, 1⟩), ("service", ⟨2, 1⟩), ("method", ⟨4, 1⟩)]⟩ }
    ((r.place 0).map (·.ident)) = some (some ⟨"grpc-method", "/p.S/M"⟩) := by
  decide

end Mitos.Run.Examples
