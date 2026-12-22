module

public import Lean.Data.Json
public import MitosGate.Lock
meta import MitosGate.Lock
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace
meta import MitosGateTest.Workspace

@[expose] public section

/-!
Run the real lock command against a package-free spec. Each manifest case reuses the
same compiled spec and clean lock in a fresh directory. A bad manifest must not hide
the independent lock and reachability diagnostics.
-/

namespace MitosGateTest.Suite.LockPackageManifest

open System (FilePath)
open Workspace (writeFile runGate runProc isolatedTimeoutMs)

#guard MitosGate.Lock.dependents == ["examples/acme", "eval/score", "eval/mutants"]
#guard Workspace.dependentManifests ==
  (MitosGate.Lock.dependents ++ [MitosGate.Lock.standalone]).map (· ++ "/lake-manifest.json")

/-- A manifest entry. The package deliberately has no checkout. Only the manifests refer to it. -/
def package (rev : Option String) (name : String := "toyext") (type : String := "git")
    (extra : List (String × Lean.Json) := []) : Lean.Json :=
  let fields : List (String × Lean.Json) := [
    ("type", type), ("name", name), ("url", "file:///pkg"), ("scope", ""),
    ("inherited", false), ("configFile", "lakefile.toml"), ("manifestFile", "lake-manifest.json")
  ]
  Lean.Json.mkObj (fields ++ rev.toList.map (fun r => ("rev", Lean.Json.str r)) ++ extra)

/-- The entry Lake writes for a package that is a folder. Lake puts `mitos-core` in `«»`. -/
def pathPackage (name dir : String) (extra : List (String × Lean.Json) := [("copy", false)]) :
    Lean.Json :=
  let fields : List (String × Lean.Json) := [
    ("type", "path"), ("name", name), ("scope", ""), ("inherited", false), ("dir", dir),
    ("configFile", "lakefile.toml"), ("manifestFile", "lake-manifest.json")
  ]
  Lean.Json.mkObj (fields ++ extra)

def manifestOf (packages : List Lean.Json) (packagesDir : String := ".lake/packages") : String :=
  (Lean.Json.mkObj [
    ("version", "1.3.0"), ("packagesDir", packagesDir), ("packages", .arr packages.toArray),
    ("name", "toy"), ("lakeDir", ".lake"), ("fixedToolchain", false)
  ]).compress ++ "\n"

def manifest (rev : Option String) (packagesDir : String := ".lake/packages") : String :=
  manifestOf [package rev] packagesDir

/-- Give the scratch tree `dir` the manifests of the other workspaces, in agreement with its core
manifest, so that a case of `lock --check` fails only on the fault it plants. -/
def writeDependents (dir : FilePath) : IO Unit := do
  let core := dir / "core/lake-manifest.json"
  if ← core.pathExists then
    for ws in MitosGate.Lock.dependents do
      MitosGate.copyFile core (dir / ws / "lake-manifest.json")
  writeFile dir s!"{MitosGate.Lock.standalone}/lake-manifest.json" (manifestOf [])

/-- Only the local release fixture opts into Lake's cache, per child process. -/
def lake (dir : FilePath) (args : Array String) (allowCache := false) : IO String := do
  let out ← runProc "lake" args (some dir)
    #[("LEAN_PATH", none), ("LAKE_NO_CACHE", if allowCache then none else some "1")]
    (some isolatedTimeoutMs)
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake {args} failed (exit {out.exitCode}): {out.stdout}{out.stderr}"
  return Workspace.chomp out.stdout

/-- Read the search paths from the workspace whose spec we built, without normalizing
package entries that the gate needs to check. -/
def lakePaths (root dir : FilePath) : IO (String × String) := do
  let workspace : Workspace.IsolatedCore := { root, dir }
  let lp ← IO.ofExcept (workspace.checkLeanPath (← lake dir #["env", "printenv", "LEAN_PATH"]))
  return (lp, ← lake dir #["env", "printenv", "PATH"])

def runLock (root dir : FilePath) (lp path : String) (args : Array String)
    (dependents := true) : IO IO.Process.Output := do
  if dependents then writeDependents dir
  runGate root (#["lock"] ++ args) (some dir)
    #[("LEAN_PATH", some lp), ("PATH", some path), ("LAKE_NO_CACHE", some "1")]
    (some isolatedTimeoutMs)

def writeSpec (dir : FilePath) : IO Unit :=
  writeFile dir "core/Mitos/Core/Spec.lean"
    "namespace Mitos.Core.Spec\n\ndef cleanSpec : Nat := 1\n\nend Mitos.Core.Spec\n"

/-- Each suite has its own compiled spec. A case can prepend search paths while keeping
the same importable spec and toolchain, even when its own manifest is invalid. -/
structure CleanSpec where
  tmp : FilePath
  lock : String
  runCheck : FilePath → List String → IO IO.Process.Output
  /-- Run `lock` with these arguments on the manifests as the case left them. -/
  runAsIs : FilePath → Array String → IO IO.Process.Output

def expectLock (name : String) (out : IO.Process.Output) (code : UInt32)
    (terms : List String) : CheckM Unit := do
  let text := out.stdout ++ "\n" ++ out.stderr
  expect s!"{name} exits {code}" (out.exitCode == code) s!"exit {out.exitCode}\n{text}"
  expect s!"{name} handles the input without an exception"
    (!Workspace.has text "uncaught exception") text
  for term in terms do expectContains s!"{name} reports {term}" text term

def CleanSpec.check (spec : CleanSpec) (dir : FilePath) (name : String) (code : UInt32)
    (terms : List String) (entries : List String := []) : CheckM Unit := do
  expectLock name (← spec.runCheck dir entries) code terms

def withCleanSpec (ctx : Context) (act : CleanSpec → CheckM Unit) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let root ← IO.FS.realPath ctx.root
    let tmp ← IO.FS.realPath tmp
    let clean := tmp / "clean"
    let toolchain ← IO.FS.readFile (root / "lean-toolchain")
    writeSpec clean
    for dir in [clean, clean / "core"] do writeFile dir "lean-toolchain" toolchain
    writeFile clean "lakefile.toml"
      "name = \"clean-root\"\n\n[[require]]\nname = \"clean-core\"\npath = \"core\"\n"
    writeFile clean "core/lakefile.toml"
      ("name = \"clean-core\"\ndefaultTargets = [\"CleanCore\"]\n\n" ++
       "[[lean_lib]]\nname = \"CleanCore\"\nroots = [\"Mitos.Core.Spec\"]\n")
    for dir in [clean / "core", clean] do discard <| lake dir #["update"]
    discard <| lake (clean / "core") #["build"]
    let (lp, path) ← lakePaths root clean
    let first ← runLock root clean lp path #[]
    expect "clean lock exits 0" (first.exitCode == 0) (first.stdout ++ first.stderr)
    unless first.exitCode == 0 do return
    let lock ← IO.FS.readFile (clean / "statements.lock")
    let lines := lock.splitOn "\n"
    expect "the toy spec has its own definition and no external entries"
      (lines.any (·.startsWith "def Mitos.Core.Spec.cleanSpec ") && !lines.any (·.startsWith "ext ")) lock

    let ownBuild (dir : FilePath) : IO Unit := do
      unless ← (dir / "core/.lake/build").pathExists do Workspace.linkCoreBuild clean dir
    let runCheck (dir : FilePath) (entries : List String) := do
      ownBuild dir
      runLock root dir (String.intercalate ":" (entries ++ [lp])) path #["--check"]
    let runAsIs (dir : FilePath) (args : Array String) := do
      ownBuild dir
      runLock root dir lp path args (dependents := false)
    act { tmp, lock, runCheck, runAsIs }

/-- The refusals of `packageNames` and `parseGitPins`, planted in the root and in core. The other
side is the clean manifest, so each message can only come from the planted entry. The gate prints
through `ciLine`, which escapes a backslash. -/
def refusals : List (String × List Lean.Json × (String → String)) :=
  let ok := package (some "aaa")
  [("a duplicate package", [ok, ok], (s!"{·} lake-manifest.json duplicates package toyext")),
   ("a path package named like a git package", [ok, package none (type := "path")],
     (s!"{·} lake-manifest.json duplicates package toyext")),
   ("an unknown package type", [package (some "aaa") (type := "svn")],
     (s!"{·} lake-manifest.json has unknown package type svn")),
   ("a subDir that is not a string", [package (some "aaa") (extra := [("subDir", 1)])],
     (s!"{·} lake-manifest.json git package toyext has a subDir that is not a string"))] ++
  ["a/b", "a\\b", "..", ".", ""].map fun name =>
    (s!"a package named {repr name}", [package (some "aaa") name],
      (s!"{·} lake-manifest.json package name {name} is not a single path component"))

/-- The manifests of the other workspaces (#449). Each case changes one of them in a tree that
otherwise passes, and wants the line that names that workspace. -/
def dependentCases (spec : CleanSpec) : CheckM Unit := do
  let same := manifest (some "aaa")
  let valid := "statements.lock up to date"
  let reached := "every spec module is reached"
  let tree (name : String) : IO FilePath := do
    let dir := spec.tmp / name
    writeSpec dir
    writeFile dir "statements.lock" spec.lock
    for ws in [dir, dir / "core"] do writeFile ws "lake-manifest.json" same
    writeDependents dir
    return dir
  let clean ← tree "dependents-clean"
  expectLock "every workspace agrees with core" (← spec.runAsIs clean #["--check"]) 0 [valid, reached]
  let check (label ws : String) (content : Option String) (term : String) : CheckM Unit := do
    let dir ← tree s!"{ws.replace "/" "-"}-{label.replace " " "-"}"
    let file := dir / ws / "lake-manifest.json"
    match content with
    | some text => IO.FS.writeFile file text
    | none => IO.FS.removeFile file
    let out ← spec.runAsIs dir #["--check"]
    expectLock s!"{ws}: {label}" out 1 [term, valid, reached]
    let others := (MitosGate.Lock.dependents ++ [MitosGate.Lock.standalone]).filter (· != ws)
    expect s!"{ws}: {label} names no other workspace"
      (!others.any (Workspace.has out.stdout ·)) out.stdout
  let ok := package (some "aaa")
  for ws in MitosGate.Lock.dependents do
    let differ := s!"{ws} and core manifests disagree: package "
    check "another revision" ws (some (manifest (some "bbb")))
      (differ ++ s!"toyext differs between the {ws} and core lake-manifest.json: rev")
    check "another subDir" ws (some (manifestOf [package (some "aaa") (extra := [("subDir", "sub")])]))
      (differ ++ s!"toyext differs between the {ws} and core lake-manifest.json: subDir")
    check "a package core lacks" ws (some (manifestOf [ok, package (some "aaa") "extra"]))
      (differ ++ s!"extra is in the {ws} lake-manifest.json and missing from the core lake-manifest.json")
    check "a missing package" ws (some (manifestOf []))
      (differ ++ s!"toyext is in the core lake-manifest.json and missing from the {ws} lake-manifest.json")
    check "a duplicate package" ws (some (manifestOf [ok, ok]))
      s!"{ws} lake-manifest.json duplicates package toyext"
    check "malformed JSON" ws (some "{not json") s!"{ws} manifest {ws}/lake-manifest.json is not JSON"
    check "no manifest" ws none s!"{ws} manifest {ws}/lake-manifest.json cannot be read"
  let ws := MitosGate.Lock.standalone
  let empty := s!"{ws}/lake-manifest.json must list no packages and use .lake/packages"
  check "core's git package" ws (some same) empty
  check "a path package" ws (some (manifestOf [package none "acme" "path"])) empty
  check "core's packages folder" ws (some (manifestOf [] "../../core/.lake/packages")) empty
  check "malformed JSON" ws (some "{not json") empty
  check "no manifest" ws none s!"{ws}/lake-manifest.json cannot be read"

  -- The statement lock depends on no other workspace, so writing it does not read their manifests.
  let dir ← tree "dependents-write"
  for rel in Workspace.dependentManifests do IO.FS.removeFile (dir / rel)
  expectLock "lock writes without the other workspaces" (← spec.runAsIs dir #[]) 0
    ["wrote statements.lock"]

/-- The path entries of the root and of the workspaces that require it (#448). Every manifest agrees
on its Git packages, so only the planted path entry can fail a case. -/
def pathCases (spec : CleanSpec) : CheckM Unit := do
  let ok := package (some "aaa")
  let core := "«mitos-core»"
  let check (label ws : String) (entries : List Lean.Json) (term : Option String) : CheckM Unit := do
    let dir := spec.tmp / s!"path-{ws.replace "/" "-"}-{label.replace " " "-"}"
    writeSpec dir
    writeFile dir "statements.lock" spec.lock
    for d in ["elsewhere/core", "core/copy", "examples/acme"] do IO.FS.createDirAll (dir / d)
    for d in [dir, dir / "core"] do writeFile d "lake-manifest.json" (manifest (some "aaa"))
    writeDependents dir
    writeFile (dir / ws) "lake-manifest.json" (manifestOf (ok :: entries))
    let out ← spec.runAsIs dir #["--check"]
    let passed := ["statements.lock up to date", "every spec module is reached"]
    expectLock s!"{ws}: {label}" out (if term.isSome then 1 else 0) (term.toList ++ passed)
  let which (ws : String) := if ws == "." then "root" else ws
  -- The spellings of the tracked manifests, which all name one folder.
  for (ws, name, dir) in [(".", core, "core"), ("examples/acme", core, "../../core"),
      ("eval/score", core, "../../examples/acme/../../core"), ("eval/mutants", core, "../../core"),
      ("eval/mutants", "mitos", "../.."), ("eval/score", "acme", "../../examples/acme")] do
    check s!"{name} at {dir.replace "/" "_"}" ws [pathPackage name dir] none
  check "no copy field" "." [pathPackage core "core" []] none
  for ws in "." :: MitosGate.Lock.dependents do
    let up := if ws == "." then "" else "../../"
    let entry := s!"path package mitos-core in the {which ws} lake-manifest.json is "
    check "another folder that ends in core" ws [pathPackage core (up ++ "elsewhere/core")]
      (entry ++ s!"at {up}elsewhere/core, not this checkout's core")
    check "a folder under core" ws [pathPackage core (up ++ "core/copy")]
      (entry ++ s!"at {up}core/copy, not this checkout's core")
    check "a folder that is not there" ws [pathPackage core (up ++ "missing")]
      (entry ++ s!"at {up}missing, which cannot be resolved")
    check "a copy of core" ws [pathPackage core (up ++ "core") [("copy", true)]]
      (entry ++ "a copy, not this checkout's core")
    let bad := s!"{which ws} lake-manifest.json package mitos-core "
    check "core without a dir" ws [package none core "path"] (bad ++ "lacks a dir")
    check "a copy field that is not a boolean" ws [pathPackage core (up ++ "core") [("copy", "no")]]
      (bad ++ "has a copy field that is not a boolean")
    check "core from Git" ws [package (some "aaa") core] (bad ++ "is not a path package")
  check "another gate" "eval/mutants" [pathPackage "mitos" "../../elsewhere"]
    "path package mitos in the eval/mutants lake-manifest.json is at ../../elsewhere, not this checkout's ."
  check "other plugins" "eval/score" [pathPackage "acme" "../../elsewhere"]
    "path package acme in the eval/score lake-manifest.json is at ../../elsewhere, not this checkout's examples/acme"

def run (ctx : Context) : CheckM Unit :=
  withCleanSpec ctx fun spec => do
    let check (name base : String) (core : Option String) (code : UInt32)
        (terms : List String) : CheckM Unit := do
      let dir := spec.tmp / (name.map fun c => if c.isAlphanum then c else '-')
      if ← dir.pathExists then IO.FS.removeDirAll dir
      writeSpec dir
      writeFile dir "statements.lock" spec.lock
      writeFile dir "lake-manifest.json" base
      if let some content := core then writeFile dir "core/lake-manifest.json" content
      spec.check dir name code terms

    let same := manifest (some "aaa")
    let valid := "statements.lock up to date"
    let reached := "every spec module is reached"
    check "different pins" same (some (manifest (some "bbb"))) 1 ["toyext", "disagree", valid, reached]
    check "identical pins" same (some same) 0 [valid]
    let sub (v : Lean.Json) := manifestOf [package (some "aaa") (extra := [("subDir", v)])]
    let differ := "root and core manifests disagree: package toyext differs between the root and core lake-manifest.json: subDir"
    check "a subDir only in the root" (sub "sub") (some same) 1 [differ, valid, reached]
    check "a subDir only in core" same (some (sub "sub")) 1 [differ, valid, reached]
    check "different subDirs" (sub "sub") (some (sub "other")) 1 [differ, valid, reached]
    check "identical subDirs" (sub "sub") (some (sub "sub")) 0 [valid]
    check "a null subDir and none" (sub .null) (some same) 0 [valid]
    check "malformed JSON" "{not json" (some same) 1 ["not JSON", valid, reached]
    check "missing core manifest" same none 1 ["cannot be read"]
    check "missing git revision" (manifest none) (some same) 1 ["toyext", "lacks a name, url, or rev"]
    check "escaping packagesDir" (manifest (some "aaa") "../outside") (some same) 1
      ["packagesDir", "not a relative path inside the workspace"]
    for (label, packages, message) in refusals do
      let bad := manifestOf packages
      check s!"root with {label}" bad (some same) 1 [MitosGate.ciLine (message "root"), valid, reached]
      check s!"core with {label}" same (some bad) 1 [MitosGate.ciLine (message "core"), valid, reached]
    dependentCases spec
    pathCases spec

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockPackageManifest
