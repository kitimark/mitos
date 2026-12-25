module

public import MitosRun.LeanPilot.Lakefile
public import MitosRun.LeanPilot.Role
public import MitosRun.Builds

/-!
`MitosRun.LeanPilot.Inputs.context` on Lake files held in memory. The decoders are Lake's, which no
theorem reaches, so the suite pins what the pilot takes from them: Lake's defaults, how the source
folders add up, and that a Lake file or a manifest that is not read leaves no answer unique.
`Mitos.Core.Spec.LeanProvider` and `Role` have theorems. This suite also builds `Role` under `run/`'s
own options.
-/

public section

namespace RunTest.Suite.LeanLakefile

open Mitos.LeanProvider MitosRun.LeanPilot

def manifest (packages : String) : String :=
  "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"name\": \"a\", \"lakeDir\": \".lake\", " ++
    "\"fixedToolchain\": false, \"packages\": [" ++ packages ++ "]}"

def pathPackage (name dir : String) (copy : String := "false") : String :=
  "{\"type\": \"path\", \"name\": \"" ++ name ++ "\", \"dir\": \"" ++ dir ++ "\", \"inherited\": false, " ++
    "\"configFile\": \"lakefile.toml\", \"manifestFile\": \"lake-manifest.json\", \"scope\": \"\", \"copy\": " ++ copy ++ "}"

def gitPackage (name url rev config : String) : String :=
  "{\"type\": \"git\", \"name\": \"" ++ name ++ "\", \"url\": \"" ++ url ++ "\", \"rev\": \"" ++ rev ++
    "\", \"inherited\": false, \"configFile\": \"" ++ config ++
    "\", \"manifestFile\": \"lake-manifest.json\", \"scope\": \"\", \"subDir\": null, \"inputRev\": null}"

def loc (s : String) : Loc := match MitosTable.splitStr '/' s with
  | r :: p => ⟨r, p⟩
  | [] => ⟨"", []⟩

/-- `a` and `b` lie side by side, and `g` is a pinned checkout. A Lean file needs no text here. -/
def inputs (texts : List (String × String)) (lean : List String) : Inputs where
  checkouts := [{ name := "a" }, { name := "b" }, ⟨"g", some "https://x/g.git", some "r1"⟩]
  files := texts.map (loc ·.1) ++ lean.map loc
  complete := true
  read l := match texts.find? (loc ·.1 == l) with
    | some t => return t.2
    | none => throw <| .userError "not a file"
  reviewed package dir _ _ := return [{ target := ⟨package, "G", dir, .lib [["G"]] [.one ["G"]]⟩, name := none }]

/-- The files that provide `m` in the context of `a`, and whether the answer is unique. -/
def ask (texts : List (String × String)) (lean : List String) (m : Module) :
    IO (List String × Bool) := do
  let (c, _) ← (inputs texts lean).context "a" ⟨"a", []⟩
  let answer := c.answer m
  return (answer.witnesses.map fun w => "/".intercalate (w.2.repo :: w.2.path), answer.unique)

def lib (extra : String) : String := "name = \"a\"\n" ++ extra

def alone (config : String) : List (String × String) :=
  [("a/lakefile.toml", config), ("a/lake-manifest.json", manifest "")]

def requires (name : String) : String := "[[require]]\nname = \"" ++ name ++ "\"\npath = \"../" ++ name ++ "\"\n"

/-- `a` with a manifest, and the package `b` beside it. -/
def withB (own packages : String) (ofB : String := "") : List (String × String) :=
  [("a/lakefile.toml", lib own), ("a/lake-manifest.json", manifest packages),
    ("b/lakefile.toml", "name = \"b\"\n" ++ ofB ++ "[[lean_lib]]\nname = \"B\"\n")]

def cases : List (String × List (String × String) × List String × Module × List String × Bool) :=
  [("a library's root is its name, and its files are under it",
      alone (lib "[[lean_lib]]\nname = \"A\"\n"), ["a/A/B.lean"], ["A", "B"], ["a/A/B.lean"], true),
   ("the source folders of the package and the library add up",
      alone (lib "srcDir = \"s\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"./t//u\"\n"), ["a/s/t/u/A.lean"],
      ["A"], ["a/s/t/u/A.lean"], true),
   ("a source folder can start with `..`",
      alone (lib "[[lean_lib]]\nname = \"A\"\nsrcDir = \"../b\"\n"), ["b/A.lean"], ["A"], ["b/A.lean"], true),
   ("a `..` after a folder's name drops the Lake file when nothing shows that folder",
      alone (lib "srcDir = \"s\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"./t/../u\"\n"), ["a/s/u/A.lean"],
      ["A"], [], false),
   ("the same with the name in the package's source folder and the `..` in the library's",
      alone (lib "srcDir = \"t\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"../u\"\n"), ["a/u/A.lean"],
      ["A"], [], false),
   ("a `..` after a folder that holds a file is followed",
      alone (lib "srcDir = \"t\"\n[[lean_lib]]\nname = \"A\"\nsrcDir = \"../u\"\n"),
      ["a/u/A.lean", "a/t/x.txt"], ["A"], ["a/u/A.lean"], true),
   ("a package folder is followed the way Lake writes an inherited one",
      withB (requires "b") (pathPackage "b" "../b/./../b"), ["b/B.lean"], ["B"], ["b/B.lean"], true),
   ("a package folder with a `..` after an unknown folder is not known",
      withB (requires "b") (pathPackage "b" "zz/../../b"), ["b/B.lean"], ["B"], [], false),
   ("one glob can stand without a list", alone (lib "[[lean_lib]]\nname = \"L\"\nglobs = \"A.+\"\n"),
      ["a/A/B.lean", "a/A.lean"], ["A", "B"], ["a/A/B.lean"], true),
   ("a glob of submodules leaves out the module itself",
      alone (lib "[[lean_lib]]\nname = \"L\"\nglobs = [\"A.+\"]\n"), ["a/A.lean"], ["A"], [], false),
   ("an executable provides no import", alone (lib "[[lean_exe]]\nname = \"x\"\nroot = \"Main\"\n"),
      ["a/Main.lean"], ["Main"], [], false),
   ("a path package beside the folder is read",
      withB (requires "b") (pathPackage "b" "../b"), ["b/B.lean"], ["B"], ["b/B.lean"], true),
   ("a package that nothing requires leaves no answer unique, because Lake does not load it",
      withB "" (pathPackage "b" "../b"), ["b/B.lean"], ["B"], ["b/B.lean"], false),
   ("a required package that the manifest lacks leaves no answer unique",
      withB (requires "b" ++ requires "c") (pathPackage "b" "../b"), ["b/B.lean"], ["B"], ["b/B.lean"], false),
   ("a package that a required package requires is loaded",
      withB (requires "b") (pathPackage "b" "../b" ++ ", " ++ pathPackage "d" "../b/d") (requires "d") ++
        [("b/d/lakefile.toml", "name = \"d\"\n")], ["b/B.lean"], ["B"], ["b/B.lean"], true),
   ("a path package that Lake copies leaves no answer unique",
      withB (requires "b" ++ "copy = true\n") (pathPackage "b" "../b" "true") ++
        [("a/.lake/packages/b/lakefile.toml", "name = \"b\"\n[[lean_lib]]\nname = \"B\"\n")],
      ["b/B.lean", "a/.lake/packages/b/B.lean"], ["B"], [], false),
   ("an escaped dot in a package name does not match a plain one",
      withB (requires "x.y") (pathPackage "«x.y»" "../b"), ["b/B.lean"], ["B"], [], false),
   ("a plain dot in a package name matches",
      withB (requires "x.y") (pathPackage "x.y" "../b"), ["b/B.lean"], ["B"], ["b/B.lean"], true),
   ("an override file leaves no answer unique",
      withB (requires "b") (pathPackage "b" "../b") ++ [("a/.lake/package-overrides.json", "{}")],
      ["b/B.lean"], ["B"], ["b/B.lean"], false),
   ("a library and an executable of one name drop the Lake file, as Lake does",
      alone (lib "[[lean_lib]]\nname = \"A\"\n[[lean_exe]]\nname = \"A\"\n"), ["a/A.lean"], ["A"], [], false),
   ("a requirement that does not decode drops the Lake file",
      alone (lib "[[lean_lib]]\nname = \"A\"\n[[require]]\npath = \"../b\"\n"), ["a/A.lean"], ["A"], [], false),
   ("a package at another revision leaves no answer unique",
      [("a/lakefile.toml", lib "[[lean_lib]]\nname = \"A\"\n"),
        ("a/lake-manifest.json", manifest (gitPackage "g" "https://x/g" "r2" "lakefile.toml"))],
      ["a/A.lean"], ["A"], ["a/A.lean"], false),
   ("a Lake file that is a program gives its reviewed targets, and no unique answer",
      [("a/lakefile.toml", lib ""), ("g/lakefile.lean", "import Lake"),
        ("a/lake-manifest.json", manifest (gitPackage "g" "https://x/g" "r1" "lakefile.lean"))],
      ["g/G.lean"], ["G"], ["g/G.lean"], false),
   ("a folder's own lakefile.lean comes before its lakefile.toml",
      ("a/lakefile.lean", "import Lake") :: alone (lib "[[lean_lib]]\nname = \"A\"\n"),
      ["a/A.lean"], ["A"], [], false),
   ("without a manifest no answer is unique", [("a/lakefile.toml", lib "[[lean_lib]]\nname = \"A\"\n")],
      ["a/A.lean"], ["A"], ["a/A.lean"], false),
   ("a value of the wrong kind drops the whole Lake file",
      alone (lib "[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"B\"\nroots = 1\n"), ["a/A.lean"], ["A"],
      [], false),
   ("a source folder outside the known repositories drops the Lake file",
      alone (lib "[[lean_lib]]\nname = \"A\"\nsrcDir = \"../../c\"\n"), ["a/A.lean"], ["A"], [], false)]

/-! ## The contexts of a scan

`MitosRun.Builds.derive` over trees held in memory, each file's blob id being its path. -/

def tree (extra : List MitosRun.TreeEntry) : MitosRun.Builds.Tree where
  name := "r"
  url := "https://x/r"
  commit := "c"
  dir := "."
  entries := ["lakefile.toml", "lake-manifest.json", "A.lean", "src/A.lean", "Main.lean"].map
    (fun p => ⟨.file, p, p⟩) ++ extra
  complete := true

/-- A Lake file that is a program. The name of its library starts at byte 24. -/
def program : String := "import Lake\n\nlean_lib «Prog» where\n"

def blobs : List (String × String) :=
  [("lakefile.toml", "name = \"r\"\n[[lean_lib]]\nname = \"A\"\n"), ("lake-manifest.json", manifest ""),
    ("lakefile.lean", program)]

/-- The files that provide the module in the one context of the tree, and whether the answer is unique. -/
def scanned (extra : List MitosRun.TreeEntry) (rows : List Reviewed := []) (m : Module := ["A"]) :
    IO (List String × Bool) := do
  let read (_ : System.FilePath) (oid : String) : IO (Except String ByteArray) :=
    return match blobs.lookup oid with
      | some t => .ok t.toUTF8
      | none => .error s!"no blob {oid}"
  match ← MitosRun.Builds.derive rows [tree extra] read with
  | .ok [b] =>
    let a := b.context.answer m
    return (a.witnesses.map fun w => "/".intercalate (w.2.repo :: w.2.path), a.unique)
  | .ok _ => return (["not one context"], false)
  | .error e => return ([e], false)

def scans : List (String × List MitosRun.TreeEntry × List String × Bool) :=
  [("a scan's context of regular files is complete", [], ["r/A.lean"], true),
   ("a `lakefile.lean` that is a link leaves the scan's context incomplete",
      [⟨.link, "lakefile.lean", "lakefile.lean"⟩], ["r/A.lean"], false),
   ("a submodule leaves the scan's context incomplete", [⟨.submodule, "x", "vendor/x"⟩], ["r/A.lean"], false)]

/-- A row of the reviewed table, with a cell for each column. -/
def row (blob start name : String) (kind : String := "lib") : String :=
  "\t".intercalate [blob, kind, start, name] ++ "\n"

def oid : String := String.ofList (List.replicate 40 'a')

/-- Each text of a table with whether it reads. -/
def reviewedTables : List (String × String × Bool) :=
  [("a reviewed table with one library reads", row oid "24" "Prog", true),
   ("a reviewed table refuses a library that stands twice for one file",
      row oid "24" "Prog" ++ row oid "30" "Prog", false),
   ("a reviewed table refuses a kind that is not `lib`", row oid "24" "Prog" "exe", false),
   ("a reviewed table refuses a name of two parts", row oid "24" "Prog.Sub", false),
   ("a reviewed table refuses a blob that is no object id", row "b18a" "24" "Prog", false),
   ("a reviewed table refuses an offset that is no number", row oid "x" "Prog", false),
   ("a reviewed table refuses an offset with a leading zero", row oid "024" "Prog", false)]

/-- A scan's context of a folder whose Lake file is a program. The tree holds `Prog.lean`. -/
def reviewedScans : IO (List (String × Bool)) := do
  let extra : List MitosRun.TreeEntry := ["lakefile.lean", "Prog.lean"].map fun p => ⟨.file, p, p⟩
  let ask (rows : List Reviewed) := scanned extra rows ["Prog"]
  return [
    ("a `lakefile.lean` that nobody read gives a scan no library", (← ask []) == ([], false)),
    ("a reviewed library provides its modules in a scan, and confirms none",
      (← ask [⟨"lakefile.lean", 24, "Prog"⟩]) == (["r/Prog.lean"], false)),
    ("a row for another blob gives a scan no library",
      (← ask [⟨"other", 24, "Prog"⟩]) == ([], false)),
    ("a row whose name is not in the file stops the scan",
      (← ask [⟨"lakefile.lean", 23, "Prog"⟩]) ==
        (["run/lakefile-reviewed.tsv: Prog is not at byte 23 of the file lakefile.lean"], false))]

def checks : IO (List (String × Bool)) := do
  let own ← cases.mapM fun (name, texts, lean, m, files, unique) => do
    return (name, (← ask texts lean m) == (files, unique))
  let derived ← scans.mapM fun (name, extra, files, unique) => do
    return (name, (← scanned extra) == (files, unique))
  let tables := reviewedTables.map fun (name, rows, reads) =>
    (name, (Reviewed.read (Reviewed.header ++ "\n" ++ rows)).toBool == reads)
  return own ++ derived ++ tables ++ (← reviewedScans)

end RunTest.Suite.LeanLakefile
