module

public import MitosRun.Cli

/-!
`mitos impact` and `mitos path` on a small snapshot: the whole text of each kind of answer, the
arguments, and what is refused. The labels of `eval/oracle/leanimpact/` check the answers on real files.
-/

public section

namespace RunTest.Suite.Impact

open Mitos MitosRun
open Mitos.LeanProvider

def types : List ObsType :=
  [{ name := "lean.import", scope := .build, site := "import"
     shapes := [{ fields := ["import", "name"] }, { fields := ["public", "import", "name"] }] },
    { name := "lean.header", scope := .build, site := "end", shapes := [{ fields := ["end"] }] },
    { name := "lean.header-invalid", scope := .build, site := "at", gap := true, shapes := [{ fields := ["at"] }] },
    { name := "lean.header-unsupported", scope := .build, site := "at", gap := true
      shapes := [{ fields := ["at"] }] }]

def field (name : String) (start : Nat) (text : String) : Field := ⟨name, ⟨start, text.utf8ByteSize⟩, text⟩

/-- `import <name>` at a byte, or `public import <name>`. -/
def importing (start : Nat) (name : String) (pub : Bool := false) : Observation :=
  if pub then ⟨"lean.import", [field "public" start "public", field "import" (start + 7) "import",
    field "name" (start + 14) name]⟩
  else ⟨"lean.import", [field "import" start "import", field "name" (start + 7) name]⟩

def header : Observation := ⟨"lean.header", [field "end" 90 ""]⟩

def files : List (String × String × List Observation) :=
  [("lib", "Lib/Base.lean", [header]),
    ("app", "App/Use.lean", [importing 0 "Lib.Base", importing 20 "Lib.Base" true, header]),
    ("app", "App/Top.lean", [importing 0 "App.Use", importing 20 "App.Side", header]),
    ("app", "App/Side.lean", [importing 0 "Lib.Base", header]),
    ("app", "App/Alone.lean", [header]),
    ("app", "App/Broken.lean", [⟨"lean.header-invalid", [field "at" 3 "x"]⟩]),
    ("app", "notes/Try.lean", [importing 0 "App.Use", header])]

def packageOf (name : String) (uses : List String) : Package :=
  let root := String.ofList (name.toList.modifyHead Char.toUpper)
  ⟨name, .toml, [⟨name, root, ⟨name, []⟩, .lib [[root]] [.andSubmodules [root]]⟩], uses⟩

def snapshot : Snapshot :=
  let (files, _) := files.foldl (init := ([], 0)) fun (out, next) (repo, path, os) =>
    (out ++ [{ extractor := some "LeanImport", repo, path
               outcome := .read .source "b" (os.zipIdx.map fun (o, i) => ⟨next + i, o⟩) : Snapshot.File }],
      next + os.length)
  let known := (files.filter (·.path != "notes/Try.lean")).map fun f => Modules.locOf f.repo f.path
  { rules := Rules.version
    repos := ["app", "lib"].map fun r => ⟨r, "u", "c", "MIT", 0⟩
    extractors := [⟨"LeanImport", "d", types⟩]
    builds := [⟨"t", ⟨"app", [packageOf "app" ["lib"], packageOf "lib" []], true, known⟩, []⟩,
      ⟨"t", ⟨"lib", [packageOf "lib" []], false, known.filter (·.repo == "lib")⟩, []⟩]
    files }

def said (args : List String) (s : Snapshot := snapshot) : Except String (List String) :=
  match Arguments.plan (args ++ ["--snapshot", "f"]) with
  | .show _ _ (.impact q context all) => Impact.lines q context all s
  | _ => .error "usage"

def prints (args lines : List String) : Bool :=
  match said args with
  | .ok ls => ls == lines
  | .error _ => false

def refuses (args : List String) (why : String) (s : Snapshot := snapshot) : Bool :=
  match said args s with
  | .ok _ => false
  | .error e => e == why

def seen : String := "  Not seen: 1 file whose header was not read, 1 Lean file in no build."

def without (type : String) : Snapshot :=
  { snapshot with extractors := [⟨"LeanImport", "d", types.filter (·.name != type)⟩] }

def checks : IO (List (String × Bool)) := do
  let base := "lib/Lib/Base.lean"
  let use := "app/App/Use.lean"
  let top := "app/App/Top.lean"
  let read := ", scope \"build\", read by LeanImport"
  return [
    ("impact: a scan could write the snapshot of these tests", (encode snapshot).isSome),
    ("impact: each module once, nearest first, with its imports, the likely importers and the gaps",
      prints ["impact", base, "--context", "app"] [
        "app: 3 modules to inspect, 3 confirmed. This does not say that one breaks.",
        "  1 app/App/Side.lean imports it, confirmed",
        "  1 app/App/Use.lean imports it, by 2 imports, confirmed",
        "  2 app/App/Top.lean by 2 imports, confirmed",
        "  By name only: 1 file in no build may import one of these. app/notes 1", seen]),
    ("impact: --all shows every import, file and gap that the short text counts",
      prints ["impact", use, "--all"] [
        "app: 1 module to inspect, 1 confirmed. This does not say that one breaks.",
        "  1 app/App/Top.lean imports it, confirmed",
        s!"      byte 0 import App.Use{read} -> app/App/Use.lean via app/App, confirmed",
        "  By name only: 1 file in no build may import one of these. app/notes 1",
        "    app/notes/Try.lean", seen,
        "    in no build: app/notes/Try.lean", "    the header of app/App/Broken.lean"]),
    ("impact: without --context each build that holds the file answers for itself",
      match said ["impact", base] with
      | .ok ls => (ls.filter fun l => !l.startsWith " ") ==
          ["app: 3 modules to inspect, 3 confirmed. This does not say that one breaks.",
            "lib: no import in this build leads to lib/Lib/Base.lean."]
      | .error _ => false),
    ("impact: an isolated file has an empty answer, which is not unknown",
      prints ["impact", "app/App/Alone.lean"]
        ["app: no import in this build leads to app/App/Alone.lean.", seen]),
    ("impact: a file that no build holds is unknown",
      prints ["impact", "app/notes/Try.lean"]
        ["Unknown: no build of this snapshot holds the file app/notes/Try.lean. Its builds are app, lib."] &&
      prints ["impact", use, "--context", "lib"]
        ["lib: unknown. This context builds no file for app/App/Use.lean."]),
    ("impact: a repository, with the imports from another repository alone",
      prints ["impact", "lib", "--context", "app"] [
        "app: 1 repository to inspect, 1 confirmed. Each hop stands alone, so no single route has to join them.",
        "  1 app by 3 imports, confirmed",
        "  By name only: 1 file in no build may import one of these. app/notes 1", seen]),
    ("path: the shortest routes, with what every route needs and whether there are longer ones",
      prints ["path", top, base] [
        s!"app: 3 shortest routes of 2 steps from {top} to {base}, 3 confirmed. There is no longer one.",
        "  Route 1, confirmed", s!"    {top} byte 0 import App.Use", s!"    {use} byte 0 import Lib.Base",
        "  Route 2, confirmed", s!"    {top} byte 0 import App.Use", s!"    {use} byte 27 public import Lib.Base",
        "  Route 3, confirmed", s!"    {top} byte 20 import App.Side",
        "    app/App/Side.lean byte 0 import Lib.Base",
        "  No import is on every known route.",
        "  In all, 5 imports lead from the one file towards the other.", seen]),
    ("path: a bound that is too small lists nothing and says that there are longer routes",
      prints ["path", top, base, "--steps", "1"] [
        s!"app: 0 routes of at most 1 step from {top} to {base}, none confirmed. There are longer ones, for a higher --steps.",
        "  No import is on every known route.",
        "  In all, 5 imports lead from the one file towards the other.", seen]),
    ("path: one route, and the import that every known route needs",
      prints ["path", top, use, "--all"] [
        s!"app: 1 shortest route of 1 step from {top} to {use}, 1 confirmed. There is no longer one.",
        "  Route 1, confirmed", s!"    {top} byte 0 import App.Use",
        "  On every known route:", s!"    {top} byte 0 import App.Use",
        "  In all, 1 import leads from the one file towards the other.",
        s!"    {top} byte 0 import App.Use{read} -> {use} via app/App, confirmed", seen,
        "    in no build: app/notes/Try.lean", "    the header of app/App/Broken.lean"]),
    ("path: no route", prints ["path", base, top] [s!"app: no route from {base} to {top}.", seen]),
    ("impact: an import that is not settled for two reasons counts once",
      Impact.gapSummary [.unresolved 3 (.noFile ⟨"a", ["X.lean"]⟩), .unresolved 3 (.noFile ⟨"b", ["X.lean"]⟩)] ==
        ["1 import that is not settled"]),
    ("impact: a context that the snapshot does not have is refused, with the names that it has",
      refuses ["impact", base, "--context", "nope"] "no such context. The snapshot has app, lib"),
    ("impact: a scan that did not look for a type that these questions need is refused",
      Modules.needs.all fun t =>
        refuses ["impact", base] s!"incomplete_scan: no extractor of the scan looks for {t}" (without t)),
    ("impact: contexts of one name are refused",
      refuses ["impact", base] "the build contexts repeat a name or a library, or name a path with a slash in a part"
        { snapshot with builds := snapshot.builds ++ snapshot.builds }),
    ("impact and path: arguments that are not understood",
      [[], ["impact"], ["impact", ""], ["impact", "--all"], ["impact", "a//b"], ["impact", "a/b", "--steps", "2"],
        ["impact", "a/b", "--all", "--all"], ["impact", "a/b", "c"], ["impact", "a/b", "--context"],
        ["path", "a/b"], ["path", "a", "b/c"], ["path", "a/b", "b/c", "--steps", "x"],
        ["path", "a/b", "b/c", "--steps", "1", "--steps", "2"]].all fun a =>
          Arguments.plan (a ++ ["--snapshot", "f"]) matches .refuse ..),
    ("impact and path: --snapshot is required, once, and options come in any order",
      Arguments.plan ["impact", "a/b"] matches .refuse .. &&
        Arguments.plan ["impact", "a/b", "--snapshot", "f", "--snapshot", "g"] matches .refuse .. &&
        match Arguments.plan ["path", "a/b", "a/c", "--all", "--steps", "3", "--snapshot", "f", "--context", "x"] with
        | .show "f" false q => q == .impact (.path ⟨"a", ["b"]⟩ ⟨"a", ["c"]⟩ (some 3)) (some "x") true
        | _ => false)]

end RunTest.Suite.Impact
