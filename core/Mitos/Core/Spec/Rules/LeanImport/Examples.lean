module

public import Mitos.Core.Spec.Rules.LeanImport.Theorems

@[expose] public section

/-!
# Examples of `Mitos.Core.Spec.Rules.LeanImport`

The repository `m` holds the folders `app`, `left` and `right`. The context `app` sees all three
packages and every file. The context `alone` sees `right` and a package whose Lake file is a program.
-/

namespace Mitos.Rules.LeanImport.Examples

open Run (Placed)
open LeanProvider

def lib (package dir : String) (root : Module) (name : String := package) : Target :=
  ⟨package, name, ⟨"m", [dir]⟩, .lib [root] [.andSubmodules root]⟩

def file (path : List String) : Loc := ⟨"m", path⟩

def rightPackage : Package :=
  ⟨"right", .toml, [lib "right" "right" ["Both"], lib "right" "right" ["Half"] "half"], []⟩

def app : Context where
  name := "app"
  packages :=
    [⟨"app", .toml,
        [lib "app" "app" ["App"], lib "app" "app" ["App"] "again", lib "app" "app" ["Lean"] "own",
          ⟨"app", "tool", ⟨"m", ["app"]⟩, .exe ["Main"]⟩], ["left", "right"]⟩,
      ⟨"left", .toml, [lib "left" "left" ["Both"], lib "left" "left" ["Half"] "half",
        lib "left" "left" ["Left"] "only"], []⟩, rightPackage]
  complete := true
  files := [file ["app", "App.lean"], file ["app", "App", "Core.lean"], file ["app", "App", "A.B.lean"],
    file ["app", "Main.lean"], file ["app", "Lean", "Own.lean"], file ["left", "Both.lean"],
    file ["left", "Half.lean"], file ["left", "Left.lean"], file ["right", "Both.lean"]]

def alone : Context where
  name := "alone"
  packages := [rightPackage, ⟨"prog", .code, [], []⟩]
  complete := true
  files := [file ["right", "Both.lean"]]

def cs : List Context := [app, alone]

def ofType (type : String) (id : Nat) (path : String) (fields : List Field) (gap : Bool) : Placed :=
  { id, repo := "m", rev := "a", path, origin := .extractor "LeanImport", role := .source
    scope := .build, gap, ident := none, site := ⟨0, 0⟩, obs := ⟨type, fields⟩ }

def imp (name : String) (id : Nat := 0) (path : String := "app/App.lean") : Placed :=
  ofType "lean.import" id path [⟨"import", ⟨0, 0⟩, "import"⟩, ⟨"name", ⟨0, 0⟩, name⟩] false

/-- What a scan with the one import `p` gives. -/
def scan (p : Placed) : Scan := { placed := [p], incomplete := incomplete cs }

/-- The targets that answer, each with its package, and what they say. -/
def answers (c : String) (p : Placed) (cs : List Context := cs) : List (List String × Value) :=
  (derivations (table cs) [p] (.provider c) p).map fun d => (d.key.param, d.value)

theorem valid : Valid cs := by decide

theorem ok : (table cs).Ok := table_ok valid

/-! ## Names -/

theorem decode_cases :
    decode "Mitos.Core" = some ["Mitos", "Core"] ∧ decode "Mitos.«Core»" = some ["Mitos", "Core"] ∧
      decode "«x.y»" = some ["x.y"] ∧ decode "x.y" = some ["x", "y"] ∧
      decode "A.«..».B" = some ["A", "..", "B"] ∧ decode "A.«»" = some ["A", ""] ∧
      ["", ".A", "A.", "A..B", "«A", "A»", "«A»B", "A«B»"].map decode = List.replicate 8 none := by
  decide

/-! ## Answers -/

/-- Two libraries that map one file are two answers with one value, and that settles the import. -/
theorem two_targets :
    answers "app" (imp "App.Core") =
        [(["app", "app", "app"], .file "m" "app/App/Core.lean"),
          (["app", "app", "again"], .file "m" "app/App/Core.lean")] ∧
      Supported (table cs) (scan (imp "App.Core")) (.provider "app") (imp "App.Core") := by
  decide

/-- Two libraries with a file each leave the import open. -/
theorem two_files :
    answers "app" (imp "Both") =
        [(["app", "left", "left"], .file "m" "left/Both.lean"),
          (["app", "right", "right"], .file "m" "right/Both.lean")] ∧
      ¬ Supported (table cs) (scan (imp "Both")) (.provider "app") (imp "Both") := by
  decide

/-- `right` maps `Half` too and has no file for it, and Lake can stop there. The one answer does not
show that, so the item stays open. Without it the answer would look sure. -/
theorem missing_candidate :
    let p := imp "Half"
    answers "app" p = [(["app", "left", "half"], .file "m" "left/Half.lean")] ∧
      reasons app p = [.noFile (file ["right", "Half.lean"])] ∧
      unlinkedAt (table cs) [p] (.provider "app") p = [⟨[0], []⟩] ∧
      ¬ Supported (table cs) (scan p) (.provider "app") p ∧
      Supported { table cs with debts := fun _ => [] } (scan p) (.provider "app") p := by
  decide

/-- Lean ships modules under `Lean`, and one of them could be this one. -/
theorem toolchain_root :
    let p := imp "Lean.Own"
    answers "app" p = [(["app", "app", "own"], .file "m" "app/Lean/Own.lean")] ∧
      reasons app p = [.toolchain] ∧ ¬ Supported (table cs) (scan p) (.provider "app") p := by
  decide

/-- An escaped dot is part of a file name. -/
theorem escaped_name :
    answers "app" (imp "App.«A.B»") =
        [(["app", "app", "app"], .file "m" "app/App/A.B.lean"),
          (["app", "app", "again"], .file "m" "app/App/A.B.lean")] ∧
      answers "app" (imp "App.A.B") = [] := by
  decide

/-- An import without an answer says why: an executable's root, a way out of the folder, a module
that nothing maps, a module that no file holds, and a text that is no name. A part that is a dot, is
empty or holds a slash is no file name either. -/
theorem no_answer :
    (["Main", "App.«..».Left", "Nowhere", "App.Gone", "App."].map fun n =>
        (answers "app" (imp n), reasons app (imp n))) =
      [([], [.executableRoot "app" "tool"]), ([], [.unsupportedPart]), ([], [.noTarget]),
        ([], [.noFile (file ["app", "App", "Gone.lean"])]), ([], [.unsupportedPart])] ∧
      ["App.«.»", "App.«»", "App.«a/b»"].map (fun n => (answers "app" (imp n), reasons app (imp n))) =
        List.replicate 3 ([], [.unsupportedPart]) := by
  decide

/-- When not every file is known, the reason says that the file is not pinned. -/
theorem not_pinned :
    reasons { app with complete := false } (imp "App.Gone") =
      [.notPinned (file ["app", "App", "Gone.lean"])] := by
  decide

/-! ## Contexts -/

/-- One import in two contexts has two questions. A Lake file that is a program keeps every answer of
its own context open, however sure it looks, and no other. -/
theorem open_context :
    let p := imp "Both" 0 "right/Both.lean"
    let q := imp "Left" 0 "right/Both.lean"
    answers "alone" p = [(["alone", "right", "right"], .file "m" "right/Both.lean")] ∧
      reasons alone p = [] ∧
      gapsAt (table cs) (scan p) (.provider "alone") p =
        [.question ⟨.provider "alone", "targets not all known: prog"⟩,
          .question ⟨.provider "alone", "the packages are not those that Lake loads"⟩] ∧
      ¬ Supported (table cs) (scan p) (.provider "alone") p ∧
      (answers "app" p).length = 2 ∧
      Supported (table cs) (scan q) (.provider "app") q := by
  decide

/-- The file of an import decides which contexts ask about it. An executable builds its root, and a
file that no target builds has a record of its own. -/
theorem asked_where :
    let tool := imp "App" 1 "app/Main.lean"
    let stray := imp "App" 2 "docs/Note.lean"
    (["app", "alone"].map fun c => (table cs).asks (.provider c) tool) = [true, false] ∧
      (["app", "alone"].map fun c => (table cs).asks (.provider c) stray) = [false, false] ∧
      noContext cs [tool, stray] = [stray] := by
  decide

/-- Without the file in `left`, the answer in `right` is the only one, and the reason says that `left`
lost its own. -/
theorem withdrawn_file :
    let gone := cs.map (without (file ["left", "Both.lean"]))
    answers "app" (imp "Both") gone = [(["app", "right", "right"], .file "m" "right/Both.lean")] ∧
      reasons (without (file ["left", "Both.lean"]) app) (imp "Both") =
        [.noFile (file ["left", "Both.lean"])] := by
  decide

/-! ## Gaps -/

theorem gap_types :
    (table cs).gapTypes = ["lean.header-invalid", "lean.header-unsupported"] := rfl

/-- A gap observation is no import, whatever its type, so no question is about it and it has no
record. Beside an import of its own file, either type breaks `GapsAlone`. -/
theorem gap_not_asked :
    let odd := { imp "App.Core" with gap := true }
    (table cs).asks (.provider "app") odd = false ∧ noContext [] [odd] = [] ∧
      ∀ type ∈ (table cs).gapTypes,
        let gap := ofType type 0 "app/App.lean" [⟨"at", ⟨3, 1⟩, "x"⟩] true
        (table cs).asks (.provider "app") gap = false ∧ noContext [] [gap] = [] ∧ GapsAlone [gap] ∧
          ¬ GapsAlone [gap, imp "App.Core" 1] ∧
          GapsAlone [gap, imp "App.Core" 1 "app/Main.lean"] := by
  decide

/-! ## Contexts that the table refuses -/

theorem same_context_name_not_valid : ¬ Valid [app, { alone with name := "app" }] := by decide

/-- A manifest can list a package twice. Its two libraries would then have one key. -/
theorem same_package_not_valid :
    ¬ Valid [{ alone with packages := [rightPackage, rightPackage] }] := by decide

/-- The files `a/b` and `a`, `b` would be one text. -/
theorem slash_not_valid : ¬ Valid [{ alone with files := [file ["a/b"]] }] := by decide

end Mitos.Rules.LeanImport.Examples
