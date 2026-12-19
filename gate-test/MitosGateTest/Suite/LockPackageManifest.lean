module

public import Lean.Data.Json
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Run the real lock command against a package-free spec. Each manifest case reuses the
same compiled spec and clean lock in a fresh directory. A bad manifest must not hide
the independent lock and reachability diagnostics.
-/

namespace MitosGateTest.Suite.LockPackageManifest

open System (FilePath)
open Workspace (writeFile runGate runProc isolatedTimeoutMs)

/-- The package deliberately has no checkout. Only the manifests refer to it. -/
def manifest (rev : Option String) (packagesDir : String := ".lake/packages") : String :=
  let fields : List (String × Lean.Json) := [
    ("type", "git"), ("name", "toyext"), ("url", "file:///pkg"), ("scope", ""),
    ("inherited", false), ("configFile", "lakefile.toml"), ("manifestFile", "lake-manifest.json")
  ]
  let package := Lean.Json.mkObj (fields ++ rev.toList.map fun r => ("rev", Lean.Json.str r))
  (Lean.Json.mkObj [
    ("version", "1.3.0"), ("packagesDir", packagesDir), ("packages", .arr #[package]),
    ("name", "toy"), ("lakeDir", ".lake"), ("fixedToolchain", false)
  ]).compress ++ "\n"

def lake (dir : FilePath) (args : Array String) : IO String := do
  let out ← runProc "lake" args (some dir) #[("LEAN_PATH", none), ("LAKE_NO_CACHE", some "1")]
    (some isolatedTimeoutMs)
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake {args} failed (exit {out.exitCode}): {out.stdout}{out.stderr}"
  return Workspace.chomp out.stdout

def writeSpec (dir : FilePath) : IO Unit :=
  writeFile dir "core/Mitos/Core/Spec.lean"
    "namespace Mitos.Core.Spec\n\ndef cleanSpec : Nat := 1\n\nend Mitos.Core.Spec\n"

/-- Each suite has its own compiled spec. A case can prepend search paths while keeping
the same importable spec and toolchain, even when its own manifest is invalid. -/
structure CleanSpec where
  tmp : FilePath
  lock : String
  runCheck : FilePath → List String → IO IO.Process.Output

def CleanSpec.check (spec : CleanSpec) (dir : FilePath) (name : String) (code : UInt32)
    (terms : List String) (entries : List String := []) : CheckM Unit := do
  let out ← spec.runCheck dir entries
  let text := out.stdout ++ "\n" ++ out.stderr
  expect s!"{name} exits {code}" (out.exitCode == code) s!"exit {out.exitCode}\n{text}"
  expect s!"{name} handles the input without an exception"
    (!Workspace.has text "uncaught exception") text
  for term in terms do expectContains s!"{name} reports {term}" text term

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
    let workspace : Workspace.IsolatedCore := { root, dir := clean }
    let lp ← IO.ofExcept (workspace.checkLeanPath (← lake clean #["env", "printenv", "LEAN_PATH"]))
    let path ← lake clean #["env", "printenv", "PATH"]
    let env (lp : String) :=
      #[("LEAN_PATH", some lp), ("PATH", some path), ("LAKE_NO_CACHE", some "1")]
    let first ← runGate root #["lock"] (some clean) (env lp) (some isolatedTimeoutMs)
    expect "clean lock exits 0" (first.exitCode == 0) (first.stdout ++ first.stderr)
    unless first.exitCode == 0 do return
    let lock ← IO.FS.readFile (clean / "statements.lock")
    let lines := lock.splitOn "\n"
    expect "the toy spec has its own definition and no external entries"
      (lines.any (·.startsWith "def Mitos.Core.Spec.cleanSpec ") && !lines.any (·.startsWith "ext ")) lock

    let runCheck (dir : FilePath) (entries : List String) :=
      runGate root #["lock", "--check"] (some dir) (env (String.intercalate ":" (entries ++ [lp])))
        (some isolatedTimeoutMs)
    act { tmp, lock, runCheck }

def run (ctx : Context) : CheckM Unit :=
  withCleanSpec ctx fun spec => do
    let check (name base : String) (core : Option String) (code : UInt32)
        (terms : List String) : CheckM Unit := do
      let dir := spec.tmp / name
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
    check "malformed JSON" "{not json" (some same) 1 ["not JSON", valid, reached]
    check "missing core manifest" same none 1 ["cannot be read"]
    check "missing git revision" (manifest none) (some same) 1 ["toyext", "lacks a name, url, or rev"]
    check "escaping packagesDir" (manifest (some "aaa") "../outside") (some same) 1
      ["packagesDir", "not a relative path inside the workspace"]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockPackageManifest
