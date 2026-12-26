module

public import Mitos.Core.Snapshot.Scan
public import Mitos.Core.Snapshot.Injective
public import Mitos.Core.Snapshot.Obligation

@[expose] public section

/-!
# Examples of snapshots

The names and the texts are invented for this file. `small` is the smallest scan that answers a
question, and `text` is its file. `every` has each outcome, each reason and a build context.
-/

namespace Mitos.Snapshot.Examples

def field (name : String) (start : Nat) (text : String) : Field :=
  ⟨name, ⟨start, text.utf8ByteSize⟩, text⟩

def goMod : Extractor where
  name := "GoMod"
  inputs := "77ab"
  types :=
    [⟨"go.module", .runtime, "path", [⟨["path"], some ⟨"go-module", [.field "path"]⟩⟩], false⟩,
      ⟨"go.requirement", .runtime, "path", [⟨["path"], some ⟨"go-module", [.field "path"]⟩⟩], false⟩]

/-- The files are `module x/shop⏎require x/lib⏎` and `module x/lib⏎`. -/
def shopMod : List Entry :=
  [⟨0, ⟨"go.module", [field "path" 7 "x/shop"]⟩⟩, ⟨1, ⟨"go.requirement", [field "path" 22 "x/lib"]⟩⟩]
def libMod : List Entry := [⟨2, ⟨"go.module", [field "path" 7 "x/lib"]⟩⟩]

def small : Snapshot where
  rules := 1
  repos := [⟨"shop", "https://example.com/shop", "c0ffee", "MIT", 0, [], [⟨"go.mod", "../lib", "lib", "go.mod"⟩]⟩,
    ⟨"lib", "https://example.com/lib", "facade", "MIT", 0, [⟨"go.mod", "v1.2.0"⟩], []⟩]
  extractors := [goMod]
  builds := []
  files := [⟨some "GoMod", "shop", "go.mod", .read .source "5e1f" shopMod⟩,
    ⟨some "GoMod", "lib", "go.mod", .read .source "a11c" libMod⟩]

theorem small_ok : small.Ok ∧ small.Fits := by decide +kernel

/-- The whole file. -/
def text : String :=
  "{\"version\":6,\"rules\":1,\"builds\":0,\"files\":2,\"entries\":3,\"repos\":[" ++
    "{\"name\":\"shop\",\"url\":\"https://example.com/shop\",\"commit\":\"c0ffee\"," ++
      "\"licence\":\"MIT\",\"unnamed\":0,\"releases\":[],\"outside\":[{\"path\":\"go.mod\"," ++
      "\"target\":\"../lib\",\"repo\":\"lib\",\"mod\":\"go.mod\"}]}," ++
    "{\"name\":\"lib\",\"url\":\"https://example.com/lib\",\"commit\":\"facade\"," ++
      "\"licence\":\"MIT\",\"unnamed\":0,\"releases\":[{\"path\":\"go.mod\"," ++
      "\"version\":\"v1.2.0\"}],\"outside\":[]}]," ++
    "\"extractors\":[{\"name\":\"GoMod\",\"inputs\":\"77ab\",\"types\":[" ++
    "{\"name\":\"go.module\",\"scope\":\"runtime\",\"site\":\"path\",\"unsupported\":false," ++
      "\"shapes\":[{\"fields\":[\"path\"],\"key\":{\"kind\":\"go-module\",\"parts\":[" ++
      "{\"kind\":\"field\",\"name\":\"path\"}]}}]}," ++
    "{\"name\":\"go.requirement\",\"scope\":\"runtime\",\"site\":\"path\",\"unsupported\":false," ++
      "\"shapes\":[{\"fields\":[\"path\"],\"key\":{\"kind\":\"go-module\",\"parts\":[" ++
      "{\"kind\":\"field\",\"name\":\"path\"}]}}]}]}]}\n" ++
  "{\"kind\":\"file\",\"extractor\":\"GoMod\",\"repo\":\"shop\",\"path\":\"go.mod\"," ++
    "\"role\":\"source\",\"blob\":\"5e1f\",\"end\":\"read\",\"found\":[" ++
    "{\"id\":0,\"type\":\"go.module\",\"fields\":[" ++
      "{\"name\":\"path\",\"start\":7,\"len\":6,\"text\":\"x/shop\"}]}," ++
    "{\"id\":1,\"type\":\"go.requirement\",\"fields\":[" ++
      "{\"name\":\"path\",\"start\":22,\"len\":5,\"text\":\"x/lib\"}]}]}\n" ++
  "{\"kind\":\"file\",\"extractor\":\"GoMod\",\"repo\":\"lib\",\"path\":\"go.mod\"," ++
    "\"role\":\"source\",\"blob\":\"a11c\",\"end\":\"read\",\"found\":[" ++
    "{\"id\":2,\"type\":\"go.module\",\"fields\":[" ++
      "{\"name\":\"path\",\"start\":7,\"len\":5,\"text\":\"x/lib\"}]}]}\n"

theorem digits : [0, 1, 2, 3, 5, 6, 7, 22].map (Nat.toDigits 10) =
    [['0'], ['1'], ['2'], ['3'], ['5'], ['6'], ['7'], ['2', '2']] := by
  simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]

/-- The digits of a number do not compute in a proof, so they are put in first. -/
theorem text_eq : small.encoding = text.toUTF8 := by
  have h : (small.lines.flatMap fun v => JsonText.canonical v ++ ['\n']) = text.toList := by
    have e : small.entries.length = 3 := by decide
    have shop : "x/shop".utf8ByteSize = 6 := by decide
    have lib : "x/lib".utf8ByteSize = 5 := by decide
    have d := digits
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at d
    simp only [lines, jManifest, e]
    simp only [version, small, shopMod, libMod, goMod, field, List.map, List.length, Nat.reduceAdd,
      jRepo, jRelease, jOutside, jExtractor, jType, jScope, jShape, jKeyRule, jPart, jFile, outcomeFields, jRole,
      jEntry, jField, Query.opt, Query.jStrs, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, JsonText.canonical, JsonText.canonicalItems,
      JsonText.canonicalMembers, shop, lib, d]
    decide +kernel
  rw [encoding, joined_eq, h, String.ofList_toList]

/-- The key, the scope and the site come back from the types, and the requirement finds its module. -/
theorem small_scan :
    small.scan.placed.map (fun p => (p.id, p.rev, p.ident, p.scope, p.site)) =
        [(0, "c0ffee", some ⟨"go-module", "x/shop"⟩, .runtime, ⟨7, 6⟩),
          (1, "c0ffee", some ⟨"go-module", "x/lib"⟩, .runtime, ⟨22, 5⟩),
          (2, "facade", some ⟨"go-module", "x/lib"⟩, .runtime, ⟨7, 5⟩)] ∧
      small.scan.skipped = [] ∧ small.scan.incomplete = [] ∧
      small.scan.placed.map (fun p =>
          (Rules.derivations Rules.Go.table small.scan.placed .dependency p).map (·.key)) =
        [[], [⟨"go.require", [], [1, 2]⟩], []] := by decide +kernel

/-! ## Every outcome -/

/-- An invented model with each scope, a key with fixed text, a shape with no key and a gap. -/
def notes : Extractor where
  name := "Notes"
  inputs := "88bc"
  types :=
    [⟨"note.link", .test, "to", [⟨["to", "at"], some ⟨"note", [.field "to", .lit "#", .field "at"]⟩⟩,
        ⟨["to"], none⟩], false⟩,
      ⟨"note.odd", .dev, "line", [⟨["line"], none⟩], true⟩,
      ⟨"note.build", .build, "line", [⟨["line"], none⟩], false⟩]

def context : LeanProvider.Context where
  name := "shop"
  packages :=
    [⟨"shop", .toml, [⟨"shop", "Shop", ⟨"shop", ["lean"]⟩, .lib [["Shop"]] [.andSubmodules ["Shop"],
        .submodules ["Shop", "Data"], .one ["Extra"]]⟩, ⟨"shop", "tool", ⟨"shop", []⟩, .exe ["Main"]⟩],
        ["lib", "other"]⟩,
      ⟨"lib", .code, [], []⟩, ⟨"other", .unexamined, [], []⟩]
  complete := false
  files := [⟨"shop", ["lean", "Shop.lean"]⟩]

def build : Build := ⟨"example/lean:v1", context, [⟨"shop", "lakefile.toml", "b10b"⟩]⟩

def unasked : File := ⟨none, "shop", "a\tb.md", .skipped .unaskable none⟩

/-- A file of each other outcome, but for the observations of `odd`. -/
def outcomes : List File :=
  [⟨some "GoMod", "shop", "_old/go.mod", .excluded .ignored⟩,
    ⟨some "GoMod", "shop", "big/go.mod", .skipped .tooLarge (some .generated)⟩,
    ⟨some "GoMod", "shop", "latin/go.mod", .skipped .notUtf8 (some .source)⟩,
    ⟨some "GoMod", "shop", "link/go.mod", .skipped .link (some .source)⟩,
    ⟨some "GoMod", "shop", "sub/go.mod", .skipped .submodule (some .test)⟩,
    ⟨some "GoMod", "shop", "testdata/go.mod", .excluded .testdata⟩,
    ⟨some "GoMod", "shop", "vendor/go.mod", .excluded .vendored⟩,
    ⟨some "Notes", "shop", "a.md", .read .fixture "0a" []⟩,
    ⟨some "Notes", "shop", "b.md", .failed .example "0b" "timeout"⟩,
    ⟨some "Notes", "shop", "c.md", .refused .generated "0c" (.tooMany 10001)⟩,
    ⟨some "Notes", "shop", "d.md", .refused .vendored "0d" (.undeclared "note" ["a", "b"])⟩,
    ⟨some "Notes", "shop", "e.md", .refused .test "0e" .repeated⟩,
    ⟨some "Notes", "shop", "f.md", .refused .source "0f" .outOfOrder⟩,
    ⟨some "Notes", "shop", "g.md", .refused .source "10" (.unread 3)⟩]

/-- The file holds `é→b#c` and `odd`, so a byte length is not a number of characters. -/
def odd : File := ⟨some "Notes", "shop", "h.md", .read .example "11"
  [⟨3, ⟨"note.link", [field "to" 0 "é→b", field "at" 7 "c"]⟩⟩,
    ⟨4, ⟨"note.odd", [field "line" 0 "é→b#c"]⟩⟩, ⟨5, ⟨"note.link", [field "to" 9 "odd"]⟩⟩]⟩

def every : Snapshot where
  rules := 1
  repos := small.repos.map fun r => if r.name = "lib" then { r with unnamed := 2 } else r
  extractors := [goMod, notes]
  builds := [build]
  files := unasked :: small.files ++ outcomes ++ [odd]

theorem every_ok : every.Ok ∧ every.Fits := by decide +kernel

/-- The JSON of `notes`, `build`, `unasked` and `outcomes`. With `text` it has every name and every code
of the schema. -/
def everyText : List String :=
  ["{\"name\":\"Notes\",\"inputs\":\"88bc\",\"types\":[" ++
      "{\"name\":\"note.link\",\"scope\":\"test\",\"site\":\"to\",\"unsupported\":false," ++
        "\"shapes\":[{\"fields\":[\"to\",\"at\"],\"key\":{\"kind\":\"note\",\"parts\":[" ++
        "{\"kind\":\"field\",\"name\":\"to\"},{\"kind\":\"text\",\"text\":\"#\"}," ++
        "{\"kind\":\"field\",\"name\":\"at\"}]}},{\"fields\":[\"to\"]}]}," ++
      "{\"name\":\"note.odd\",\"scope\":\"dev\",\"site\":\"line\",\"unsupported\":true," ++
        "\"shapes\":[{\"fields\":[\"line\"]}]}," ++
      "{\"name\":\"note.build\",\"scope\":\"build\",\"site\":\"line\",\"unsupported\":false," ++
        "\"shapes\":[{\"fields\":[\"line\"]}]}]}",
    "{\"kind\":\"build\",\"name\":\"shop\",\"toolchain\":\"example/lean:v1\",\"inputs\":[" ++
      "{\"repo\":\"shop\",\"path\":\"lakefile.toml\",\"blob\":\"b10b\"}],\"complete\":false," ++
      "\"packages\":[{\"name\":\"shop\",\"mapping\":\"toml\",\"targets\":[" ++
      "{\"package\":\"shop\",\"name\":\"Shop\",\"dir\":{\"repo\":\"shop\",\"path\":[\"lean\"]}," ++
        "\"shape\":{\"kind\":\"lib\",\"roots\":[[\"Shop\"]],\"globs\":[" ++
        "{\"kind\":\"and_submodules\",\"module\":[\"Shop\"]}," ++
        "{\"kind\":\"submodules\",\"module\":[\"Shop\",\"Data\"]}," ++
        "{\"kind\":\"one\",\"module\":[\"Extra\"]}]}}," ++
      "{\"package\":\"shop\",\"name\":\"tool\",\"dir\":{\"repo\":\"shop\",\"path\":[]}," ++
        "\"shape\":{\"kind\":\"exe\",\"root\":[\"Main\"]}}],\"requires\":[\"lib\",\"other\"]}," ++
      "{\"name\":\"lib\",\"mapping\":\"code\",\"targets\":[],\"requires\":[]}," ++
      "{\"name\":\"other\",\"mapping\":\"unexamined\",\"targets\":[],\"requires\":[]}]," ++
      "\"files\":[{\"repo\":\"shop\",\"path\":[\"lean\",\"Shop.lean\"]}]}",
    "{\"kind\":\"file\",\"repo\":\"shop\",\"path\":\"a\\tb.md\",\"end\":\"skipped\"," ++
      "\"why\":\"unaskable\"}"] ++
  [("_old", "\"end\":\"excluded", "ignored"),
      ("big", "\"role\":\"generated\",\"end\":\"skipped", "too_large"),
      ("latin", "\"role\":\"source\",\"end\":\"skipped", "not_utf8"),
      ("link", "\"role\":\"source\",\"end\":\"skipped", "link"),
      ("sub", "\"role\":\"test\",\"end\":\"skipped", "submodule"),
      ("testdata", "\"end\":\"excluded", "testdata"),
      ("vendor", "\"end\":\"excluded", "vendored")].map (fun (dir, ends, why) =>
    "{\"kind\":\"file\",\"extractor\":\"GoMod\",\"repo\":\"shop\",\"path\":\"" ++ dir ++
      "/go.mod\"," ++ ends ++ "\",\"why\":\"" ++ why ++ "\"}") ++
  [("a.md", "fixture", "0a", "read\",\"found\":[]"),
      ("b.md", "example", "0b", "failed\",\"status\":\"timeout\""),
      ("c.md", "generated", "0c", "refused\",\"why\":{\"kind\":\"too_many\",\"count\":10001}"),
      ("d.md", "vendored", "0d", "refused\",\"why\":{\"kind\":\"undeclared\",\"type\":\"note\"," ++
        "\"fields\":[\"a\",\"b\"]}"),
      ("e.md", "test", "0e", "refused\",\"why\":{\"kind\":\"repeated\"}"),
      ("f.md", "source", "0f", "refused\",\"why\":{\"kind\":\"out_of_order\"}"),
      ("g.md", "source", "10", "refused\",\"why\":{\"kind\":\"unread\",\"mark\":3}")].map
    (fun (path, role, blob, rest) =>
      "{\"kind\":\"file\",\"extractor\":\"Notes\",\"repo\":\"shop\",\"path\":\"" ++ path ++
        "\",\"role\":\"" ++ role ++ "\",\"blob\":\"" ++ blob ++ "\",\"end\":\"" ++ rest ++ "}")

theorem everyText_eq :
    (jExtractor notes :: jBuild build :: (unasked :: outcomes).map jFile).map JsonText.canonical =
      everyText.map String.toList := by
  have d : Nat.toDigits 10 10001 = ['1', '0', '0', '0', '1'] ∧ Nat.toDigits 10 3 = ['3'] := by
    simp [Nat.toDigits_of_base_le, Nat.toDigits_of_lt_base]
  simp only [notes, build, context, unasked, outcomes, List.map, jExtractor, jType, jScope, jShape,
    jKeyRule, jPart, jBuild, jInput, jPackage, jMapping, jTarget, jTargetShape, jGlob, jLoc, jFile,
    outcomeFields, jRole, jProblem, jSkip, jExclusion, Query.opt, Query.jStrs, List.cons_append,
    List.nil_append, JsonText.canonical, JsonText.canonicalItems, JsonText.canonicalMembers, d]
  decide +kernel

/-- Ten levels are needed: a part of a key in the manifest is that deep. -/
theorem depth_reached : ¬ ∀ v ∈ small.lines, v.Fits ⟨9, Query.maxNumber⟩ := by decide +kernel

/-- An example's scope is `dev` whatever the type says, and a gap has no key. -/
theorem every_placed : (every.scan.placed.filter (·.path == "h.md")).map
      (fun p => (p.id, p.scope, p.gap, p.ident)) =
    [(3, .dev, false, some ⟨"note", "é→b#c"⟩), (4, .dev, true, none), (5, .dev, false, none)] := by
  decide +kernel

/-- The skipped files, the failed ones, and each repository for the paths that have no text. An
excluded file is not here. -/
theorem every_unread : every.scan.skipped =
    (let mod := some ["go.module", "go.requirement"]
     [⟨"shop", some "a\tb.md", none, none⟩, ⟨"shop", some "big/go.mod", mod, some .generated⟩,
        ⟨"shop", some "latin/go.mod", mod, some .source⟩, ⟨"shop", some "link/go.mod", mod, some .source⟩,
        ⟨"shop", some "sub/go.mod", mod, some .test⟩]) ++
    [("b.md", .example), ("c.md", .generated), ("d.md", .vendored), ("e.md", .test), ("f.md", .source),
        ("g.md", .source)].map (fun (p, r) =>
      ⟨"shop", some p, some ["note.link", "note.odd", "note.build"], some r⟩) ++
    [⟨"shop", none, none, none⟩, ⟨"lib", none, none, none⟩] := by decide +kernel

theorem every_incomplete : every.scan.incomplete.map (·.question) =
    List.replicate every.scan.incomplete.length (.provider "shop") ∧
      every.scan.incomplete ≠ [] := by decide +kernel

/-! ## What `Ok` refuses -/

/-- `small` with other records. -/
def withFiles (fs : List File) : Snapshot := { small with files := fs }

/-- `small` with other observations in its first file. -/
def withFound (es : List Entry) : Snapshot :=
  withFiles [⟨some "GoMod", "shop", "go.mod", .read .source "5e1f" es⟩]

theorem empty_refused : ¬ { small with repos := [], files := [] }.Ok ∧
    ¬ { small with extractors := [], files := [] }.Ok := by decide +kernel

theorem other_rules_refused : ¬ { small with rules := 2 }.Ok := by decide +kernel

theorem twins_refused :
    ¬ { small with repos := small.repos ++ small.repos }.Ok ∧
    ¬ { small with extractors := [goMod, goMod] }.Ok ∧
    ¬ { small with extractors := [{ goMod with types := goMod.types ++ goMod.types }] }.Ok ∧
    ¬ { every with builds := every.builds ++ every.builds }.Ok ∧
    ¬ (withFiles [⟨some "GoMod", "lib", "go.mod", .skipped .link (some .source)⟩,
      ⟨some "GoMod", "lib", "go.mod", .excluded .ignored⟩]).Ok := by decide +kernel

/-- A record names what the manifest declares, and an unasked path no extractor and no role. -/
theorem names_refused :
    ¬ (withFiles [⟨some "GoMod", "none", "go.mod", .skipped .link (some .source)⟩]).Ok ∧
    ¬ (withFiles [⟨some "None", "shop", "go.mod", .skipped .link (some .source)⟩]).Ok ∧
    ¬ (withFiles [⟨none, "shop", "go.mod", .skipped .link (some .source)⟩]).Ok ∧
    ¬ (withFiles [⟨some "GoMod", "shop", "go.mod", .skipped .unaskable none⟩]).Ok ∧
    ¬ (withFiles [⟨some "GoMod", "shop", "go.mod", .skipped .unaskable (some .source)⟩]).Ok ∧
    ¬ (withFiles [⟨some "GoMod", "shop", "go.mod", .skipped .link none⟩]).Ok := by decide +kernel

/-- An id twice, a hole, a type and a shape that are not declared, a text of another length than its
span, a wrong order, and two occurrences at one site. -/
theorem found_refused :
    let m (id start : Nat) : Entry := ⟨id, ⟨"go.module", [field "path" start "x"]⟩⟩
    (withFound [m 0 1, m 1 2]).Ok ∧
    ¬ (withFound [m 0 1, m 0 2]).Ok ∧ ¬ (withFound [m 0 1, m 2 2]).Ok ∧
    ¬ (withFound [m 1 1]).Ok ∧
    ¬ (withFound [⟨0, ⟨"go.none", [field "path" 1 "x"]⟩⟩]).Ok ∧
    ¬ (withFound [⟨0, ⟨"go.module", [field "name" 1 "x"]⟩⟩]).Ok ∧
    ¬ (withFound [⟨0, ⟨"go.module", []⟩⟩]).Ok ∧
    ¬ (withFound [⟨0, ⟨"go.module", [⟨"path", ⟨1, 1⟩, "é"⟩]⟩⟩]).Ok ∧
    ¬ (withFound [m 0 2, m 1 1]).Ok ∧ ¬ (withFound [m 0 1, m 1 1]).Ok := by decide +kernel

end Mitos.Snapshot.Examples
