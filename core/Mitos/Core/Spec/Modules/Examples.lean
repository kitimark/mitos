module

public import Mitos.Core.Spec.Modules.Theorems

@[expose] public section

/-!
# Examples of `Mitos.Core.Spec.Modules`

Each part has an answer that its statement takes, and wrong ones that it refuses.
-/

namespace Mitos.Modules.Examples

open Run (Placed)
open LeanProvider
open Rules (Scan)
open Rules.LeanImport

/-! ## A graph

The nodes are numbers. `1` is imported by `2`, twice, and by `3`, which also imports `2`. `4` and `5` import
each other, and `5` imports `1`. An import of `7` can mean `1` or `8`. Nothing imports `6`, and it imports
nothing. The import from `3` to `1` is not confirmed. -/

def step (imp user file : Nat) (status : Status := .confirmed) : Step Nat := ⟨imp, user, file, [], status⟩

def ss : List (Step Nat) :=
  [step 0 2 1, step 1 2 1, step 2 3 2, step 3 3 1 .inferred, step 4 4 5, step 5 5 4, step 6 5 1,
    step 7 7 1 .inferred, step 7 7 8 .inferred]

def ofOne : List (Affected Nat) :=
  [⟨2, 1, [0, 1], .confirmed⟩, ⟨3, 1, [2, 3], .confirmed⟩, ⟨5, 1, [5, 6], .confirmed⟩,
    ⟨7, 1, [7], .inferred⟩, ⟨4, 2, [4], .confirmed⟩]

abbrev IsFileImpact (x : Nat) (l : List (Affected Nat)) : Prop := IsImpact (fun _ => True) ss x l

/-- Both imports of `2` are supports, and so is the one that leads from `5` into the cycle. `3` is confirmed
by its longer route, since its only import of `1` is not. -/
theorem impact_of_one : IsFileImpact 1 ofOne ∧ StatusExact ss 1 ofOne := by
  have h : IsImpact (fun _ => True) (sure ss) 1
      [⟨2, 1, [0, 1], .confirmed⟩, ⟨5, 1, [5, 6], .confirmed⟩, ⟨3, 2, [2], .confirmed⟩,
        ⟨4, 2, [4], .confirmed⟩] := Certified.isImpact (by decide)
  exact ⟨Certified.isImpact (by decide), statusExact_of h (by decide)⟩

/-- A node on a cycle affects itself, and an isolated one affects nothing. -/
theorem cycle_and_isolated :
    IsFileImpact 4 [⟨5, 1, [5], .confirmed⟩, ⟨4, 2, [4], .confirmed⟩] ∧ IsFileImpact 6 [] :=
  ⟨Certified.isImpact (by decide), Certified.isImpact (by decide)⟩

/-- An isolated node in its own answer. -/
theorem isolated_refused : ¬ IsFileImpact 6 [⟨6, 0, [], .confirmed⟩] := fun h =>
  absurd ((h.2.2.1 6).1 (by simp)) (by decide)

/-- An answer that keeps one support for each node. -/
theorem second_support_refused {l : List (Affected Nat)} (h : ⟨2, 1, [0], .confirmed⟩ ∈ l) :
    ¬ IsFileImpact 1 l := fun hl =>
  absurd (((hl.2.2.2 _ h).2.2.2 1).2 ⟨step 1 2 1, by decide, rfl, rfl, .inl rfl⟩) (by decide)

/-- An answer that takes the status of the shortest route. -/
theorem shortest_status_refused {l : List (Affected Nat)} (h : ⟨3, 1, [2, 3], .inferred⟩ ∈ l) :
    ¬ StatusExact ss 1 l := fun hl =>
  absurd ((hl _ h).2 (by decide)) (by decide)

/-! ## Its routes -/

def direct : List (Step Nat) := [step 3 3 1 .inferred]
def first : List (Step Nat) := [step 2 3 2, step 0 2 1]
def second : List (Step Nat) := [step 2 3 2, step 1 2 1]

/-- Two imports of one module give two routes. With a bound of one step there is one route, and the answer
says that there are longer ones. -/
theorem routes_of_three :
    IsListed ss 3 1 2 1000 (some ⟨[first, second, direct], false⟩) ∧
      IsListed ss 3 1 1 1000 (some ⟨[direct], true⟩) ∧ IsListed ss 3 1 2 2 none := by
  refine ⟨?_, ?_, ?_⟩
  · exact (show listed ss 3 1 2 1000 = some ⟨[first, second, direct], false⟩ by decide) ▸ isListed_listed
  · exact (show listed ss 3 1 1 1000 = some ⟨[direct], true⟩ by decide) ▸ isListed_listed
  · exact (show listed ss 3 1 2 2 = none by decide) ▸ isListed_listed

/-- The route from a node to itself goes round once. -/
theorem route_of_cycle :
    IsListed ss 4 4 9 1000 (some ⟨[[step 4 4 5, step 5 5 4]], false⟩) :=
  (show listed ss 4 4 9 1000 = some ⟨[[step 4 4 5, step 5 5 4]], false⟩ by decide) ▸ isListed_listed

/-- A list that was cut and does not say so, and one that takes the two imports of `2` for one. -/
theorem short_lists_refused :
    ¬ IsListed ss 3 1 1 1000 (some ⟨[direct], false⟩) ∧
      ¬ IsListed ss 3 1 2 1000 (some ⟨[first, direct], false⟩) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd ((h.2 _ rfl).2.2.2 ⟨first, by decide, by decide⟩) (by decide)
  · exact absurd (((h.2 _ rfl).2.1 second).2 (by decide)) (by decide)

/-- No import from `3` to `1` is the only way, though each is on a route. The one from `4` is. -/
theorem sole_imports : AreSole ss 3 1 [] ∧ AreSole ss 4 1 [4, 6] ∧ ¬ AreSole ss 3 1 [3] := by
  refine ⟨?_, ?_, fun h => absurd ((h.2 3).1 (by simp)).2 (by decide)⟩
  · exact (show sole ss 3 1 = [] by decide) ▸ areSole_sole
  · exact (show sole ss 4 1 = [4, 6] by decide) ▸ areSole_sole

/-- What lies between two nodes holds a step that no route takes. `5` can go back to `4`, from which it
came. An answer without that step, or with one more, is refused. -/
theorem steps_between : IsBetween ss 4 1 [step 4 4 5, step 5 5 4, step 6 5 1] ∧
    (∀ r ∈ allRoutes ss 4 1, step 5 5 4 ∉ r) ∧ ¬ IsBetween ss 4 1 [step 4 4 5, step 6 5 1] ∧
      ¬ IsBetween ss 4 1 [step 4 4 5, step 5 5 4, step 6 5 1, step 0 2 1] := by
  refine ⟨⟨fun _ => by decide, fun s => ?_⟩, by decide,
    fun h => absurd ((h.2 (step 5 5 4)).2 (by decide)) (by decide),
    fun h => absurd ((h.2 (step 0 2 1)).1 (by simp)) (by decide)⟩
  rw [show [step 4 4 5, step 5 5 4, step 6 5 1] = ss.filter fun s =>
    (s.user = 4 ∨ Affects ss s.user 4) ∧ (s.file = 1 ∨ Affects ss 1 s.file) by decide]
  simp

/-! ## Repositories

`z` imports a file of `y`, and another file of `y` imports `x`. No route of files leads from `z` to `x`. -/

def file (repo name : String) : Loc := ⟨repo, [name]⟩

def between : List (Step Loc) :=
  [⟨0, file "y" "A", file "x" "X", [], .confirmed⟩, ⟨1, file "y" "B", file "y" "A", [], .confirmed⟩,
    ⟨2, file "z" "Z", file "y" "C", [], .confirmed⟩]

/-- `x` affects `z` through `y`. The import inside `y` is no support. -/
theorem repositories_of_x :
    IsImpact (fun s => s.file ≠ s.user) (ofRepos between) "x"
        [⟨"y", 1, [0], .confirmed⟩, ⟨"z", 2, [2], .confirmed⟩] ∧
      ¬ Affects between (file "x" "X") (file "z" "Z") :=
  ⟨Certified.isImpact (by decide), by decide⟩

/-- An answer that takes the import inside `y` for a support. -/
theorem inside_support_refused {l : List (Affected String)} (h : ⟨"y", 1, [0, 1], .confirmed⟩ ∈ l) :
    ¬ IsImpact (fun s => s.file ≠ s.user) (ofRepos between) "x" l := fun hl =>
  absurd (((hl.2.2.2 _ h).2.2.2 1).1 (by simp)) (by decide)

/-! ## A scan

The context `app` has the library `App` and two libraries that hold a module `Both`. `Use` imports `Base`
twice. `Far` imports `Both`, a module that comes with Lean and one that no file holds. The header of
`Broken` is refused. No library holds `docs/Note.lean`. -/

def at_ (name : String) : Loc := ⟨"m", ["app", "App", name ++ ".lean"]⟩

def lib (package : String) (root : String) : Target :=
  ⟨package, package, ⟨"m", [package]⟩, .lib [[root]] [.andSubmodules [root]]⟩

def left : Loc := ⟨"m", ["left", "Both.lean"]⟩
def right : Loc := ⟨"m", ["right", "Both.lean"]⟩
def note : Loc := ⟨"m", ["docs", "Note.lean"]⟩

def app : Context where
  name := "app"
  packages := [⟨"app", .toml, [lib "app" "App"], ["left", "right"]⟩,
    ⟨"left", .toml, [lib "left" "Both"], []⟩, ⟨"right", .toml, [lib "right" "Both"], []⟩]
  complete := true
  files := ["Base", "Use", "Far", "Broken"].map at_ ++ [left, right, note]

def seen (id : Nat) (path type : String) (fields : List Field) (gap : Bool := false) : Placed :=
  { id, repo := "m", rev := "a", path, origin := .extractor "LeanImport", role := .source
    scope := .build, gap, ident := none, site := ⟨0, 0⟩, obs := ⟨type, fields⟩ }

def imports (id : Nat) (path name : String) : Placed :=
  seen id path "lean.import" [⟨"import", ⟨0, 0⟩, "import"⟩, ⟨"name", ⟨0, 0⟩, name⟩]

def header (id : Nat) (path : String) : Placed := seen id path "lean.header" [⟨"end", ⟨0, 0⟩, ""⟩]

def scan : Scan where
  placed :=
    [imports 0 "app/App/Use.lean" "App.Base", imports 1 "app/App/Use.lean" "App.Base",
      imports 2 "app/App/Far.lean" "Both", imports 3 "app/App/Far.lean" "Lean.Elab",
      imports 4 "app/App/Far.lean" "App.Gone", imports 5 "docs/Note.lean" "App.Base",
      header 6 "app/App/Base.lean", header 7 "app/App/Use.lean", header 8 "app/App/Far.lean",
      seen 9 "app/App/Broken.lean" "lean.header-invalid" [⟨"at", ⟨3, 1⟩, "x"⟩] true,
      header 10 "left/Both.lean", header 11 "right/Both.lean", header 12 "docs/Note.lean"]
  incomplete := incomplete [app]

theorem valid : Valid [app] ∧ scan.WellFormed := by decide

/-- The step of an import to a file of one package. -/
def stepTo (imp : Nat) (user file : Loc) (package : String) (status : Status) : Step Loc :=
  { imp, user, file, status
    via := [⟨⟨"lean.import", ["app", package, package], [imp]⟩, fileValue file,
      [.extractor "LeanImport"], status⟩] }

def steps : List (Step Loc) :=
  [stepTo 0 (at_ "Use") (at_ "Base") "app" .confirmed, stepTo 1 (at_ "Use") (at_ "Base") "app" .confirmed,
    stepTo 2 (at_ "Far") left "left" .inferred, stepTo 2 (at_ "Far") right "right" .inferred]

/-- Two imports of one module are two steps, and an import with two providers is two steps that are not
confirmed. -/
theorem steps_of_app : AreSteps [app] scan app steps := by decide

/-- Steps without the second import, without the second provider, and with a provider that was picked. -/
theorem wrong_steps_refused :
    ¬ AreSteps [app] scan app (steps.eraseIdx 1) ∧ ¬ AreSteps [app] scan app (steps.eraseIdx 3) ∧
      ¬ AreSteps [app] scan app
        (steps.set 2 (stepTo 2 (at_ "Far") left "left" .confirmed)) := by
  decide

def gaps : List Gap := [.unread (at_ "Broken"), .unresolved 4 (.noFile (at_ "Gone")), .outside note]

/-- The import of `Lean.Elab` is no gap. The import of `docs/Note.lean` is in no answer, and it names `Base`. -/
theorem coverage_of_app :
    IsCoverage [app] scan [at_ "Base", note] app [at_ "Base"] ⟨gaps, [5]⟩ ∧
      IsCoverage [app] scan [at_ "Base", note] app [at_ "Use"] ⟨gaps, []⟩ := by
  decide

/-- Coverage that leaves out a gap, that calls `Lean.Elab` one, and that is silent on a likely importer. -/
theorem wrong_coverage_refused :
    (∀ i < 3, ¬ IsCoverage [app] scan [note] app [at_ "Base"] ⟨gaps.eraseIdx i, [5]⟩) ∧
      ¬ IsCoverage [app] scan [note] app [at_ "Base"] ⟨.unresolved 3 .toolchain :: gaps, [5]⟩ ∧
      ¬ IsCoverage [app] scan [note] app [at_ "Base"] ⟨gaps, []⟩ := by
  decide

/-- A path that is not UTF-8 has no record, so each repository of the scan has a gap for it. -/
theorem unlisted_gap :
    Gap.unlisted "m" ∈ gapsOf [app] { scan with skipped := [⟨"m", none, none, none⟩] } [] app := by decide

/-- A header does not count while the worker that looks for the imports failed on the file. -/
theorem failed_worker :
    let S : Scan := { placed := [header 6 "app/App/Base.lean"] }
    let skip (types : List String) : Rules.Skip := ⟨"m", some "app/App/Base.lean", some types, none⟩
    headerRead { S with skipped := [skip ["lean.import"]] } (at_ "Base") = false ∧
      headerRead { S with skipped := [skip ["go.module"]] } (at_ "Base") = true := by
  decide

/-- An AI's word does not say that a header was read. -/
theorem header_of_ai :
    let p := { header 6 "app/App/Base.lean" with origin := .ai "m" }
    headerRead { placed := [p] } (at_ "Base") = false ∧
      headerRead { placed := [header 6 "app/App/Base.lean"] } (at_ "Base") = true := by
  decide

end Mitos.Modules.Examples
