module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.Manifests
public import MitosGateTest.Workspace

@[expose] public section

/-!
The initializer and module origin cases of `mitos-gate manifests`. Build real local packages and
require the diagnostic for each planted module. All build destinations, even the toolchain prefix
seen by the gate, are disposable.
-/

namespace MitosGateTest.Suite.ManifestsOrigin

open System (FilePath)
open Workspace (writeFile git runOk)
open Manifests (lake lakePaths runManifests expectRun writeDependents)

structure Toy where
  root : FilePath
  repo : FilePath
  dir : FilePath

def setup (root tmp : FilePath) : IO Toy := do
  let repo := tmp / "remote"
  let dir := tmp / "ws"
  let toolchain ← IO.FS.readFile (root / "lean-toolchain")
  for d in [repo, dir, dir / "core"] do writeFile d "lean-toolchain" toolchain
  discard <| git repo #["init", "-q"]
  writeFile repo "lakefile.toml" "name = \"toyext\"
defaultTargets = [\"ToyExt\"]

[[lean_lib]]
name = \"ToyExt\"
globs = [\"ToyExt\", \"ToyExt.+\"]
"
  writeFile dir "lakefile.toml"
    "name = \"toy-root\"\n\n[[require]]\nname = \"toy-core\"\npath = \"core\"\n"
  return { root, repo, dir }

def Toy.spec (t : Toy) (modName extra : String) : IO Unit := do
  let more := if modName.isEmpty then "" else s!"import ToyExt.{modName}\n"
  writeFile t.dir "core/Mitos/Core/Spec.lean" s!"import ToyExt
{more}
namespace Mitos.Core.Spec

def used : Nat := ToyExt.box 0
def usedThm : ToyExt.box 0 ≥ 0 := ToyExt.box_ge 0
def usedWrap : Nat := ToyExt.wrapped 0
{extra}
end Mitos.Core.Spec
"

def Toy.publish (t : Toy) (file source : String) : IO Unit := do
  writeFile t.repo file source
  discard <| git t.repo #["add", "-A"]
  discard <| git t.repo #["commit", "-q", "-m", file]
  let rev ← git t.repo #["rev-parse", "HEAD"]
  let core := t.dir / "core"
  writeFile core "lakefile.toml" s!"name = \"toy-core\"
packagesDir = \"../.lake/packages\"
defaultTargets = [\"ToyCore\"]

[[require]]
name = \"toyext\"
git = \"file://{t.repo}\"
rev = \"{rev}\"

[[lean_lib]]
name = \"ToyCore\"
globs = [\"Mitos.Core.+\"]
"
  discard <| lake core #["update", "toyext"]
  discard <| lake t.dir #["update"]
  discard <| lake core #["build"]
  unless (← git (t.dir / ".lake/packages/toyext") #["rev-parse", "HEAD"]) == rev do
    throw <| IO.userError s!"Lake did not check out {file} at {rev}"

def toy (box helper : Nat) (extra : String := "") : String := s!"namespace ToyExt

def box (n : Nat) : Nat := n + {box}

theorem box_ge (n : Nat) : box n ≥ n := by
  unfold box
{extra}  exact Nat.le_add_right n _

private def helper (n : Nat) : Nat := n + {helper}

def wrapped (n : Nat) : Nat := helper n

end ToyExt
"

def build (t : Toy) (name : String) : IO Unit := do
  discard <| lake (t.dir / "core") #["update", name]
  discard <| lake t.dir #["update"]
  discard <| lake (t.dir / "core") #["build"]

def refuseWith (t : Toy) (lp path label : String) (terms : List String) : CheckM Unit := do
  expectRun label (← runManifests t.root t.dir lp path) 1 terms

def refuse (t : Toy) (label : String) (terms : List String) : CheckM Unit := do
  let (lp, path) ← lakePaths t.root t.dir
  refuseWith t lp path label terms

def refusals (t : Toy) (sentinel : FilePath) : CheckM Unit := do
  writeFile t.repo "ToyExt/InitWrite.lean"
    s!"initialize probe : Unit ← do\n  IO.FS.writeFile {repr sentinel.toString} \"ran\"\n"
  t.spec "" ""
  t.publish "ToyExt.lean" (toy 1 2)

  t.spec "InitWrite" ""
  discard <| lake (t.dir / "core") #["build"]
  expectEq "importing the toy initializer at build time writes the sentinel"
    (← IO.FS.readFile sentinel) "ran"
  IO.FS.removeFile sentinel
  let (lp, path) ← lakePaths t.root t.dir
  expectRun "a spec importing the toy initializer passes" (← runManifests t.root t.dir lp path)
    0 ["every spec module is reached"]
  expect "a toy initialize that writes a file leaves no file after manifests" (!(← sentinel.pathExists))

  writeFile t.dir "odd/lakefile.toml"
    "name = \"odd\"\ndefaultTargets = [\"Stray\"]\n\n[[lean_lib]]\nname = \"Stray\"\n"
  writeFile t.dir "odd/Stray.lean" "def strayMarker : Nat := 1\n"
  let config := t.dir / "core/lakefile.toml"
  IO.FS.writeFile config ((← IO.FS.readFile config) ++ "\n[[require]]\nname = \"odd\"\npath = \"../odd\"\n")
  t.spec "" "def usedStray : Nat := strayMarker"
  let spec := t.dir / "core/Mitos/Core/Spec.lean"
  IO.FS.writeFile spec ("import Stray\n" ++ (← IO.FS.readFile spec))
  build t "odd"
  refuse t "a module outside the toolchain, core, and packages is refused" ["Stray", "not the toolchain"]

/-- Give the package its own Git revision and make Lake fetch it from disk. -/
def plant (t : Toy) (name dir library target roots : String) : IO Unit := do
  writeFile t.repo "lakefile.toml" s!"name = \"{name}\"
{dir}defaultTargets = [\"BadName\"]

[[lean_lib]]
name = \"BadName\"
{library}
"
  discard <| git t.repo #["add", "-A"]
  discard <| git t.repo #["commit", "-q", "-m", name]
  let rev ← git t.repo #["rev-parse", "HEAD"]
  writeFile t.dir "core/lakefile.toml" s!"name = \"toy-core\"
packagesDir = \"../.lake/packages\"
defaultTargets = [\"{target}\"]

[[require]]
name = \"{name}\"
git = \"file://{t.repo}\"
rev = \"{rev}\"

[[lean_lib]]
name = \"{target}\"
{roots}
"
  build t name
  unless (← git (t.dir / ".lake/packages" / name) #["rev-parse", "HEAD"]) == rev do
    throw <| IO.userError s!"Lake did not check out {name} at {rev}"

def packageRoot (t : Toy) (name dir label : String) : CheckM Unit := do
  writeFile t.repo "Mitos/Core/X.lean" "def planted : Nat := 1\n"
  writeFile t.repo "Mitos/Core/Spec.lean" "import Mitos.Core.X\n\ndef usedPlant : Nat := planted\n"
  writeFile t.dir "core/Dummy.lean" "import Mitos.Core.Spec\n"
  let buildDir := if dir.isEmpty then "" else s!"buildDir = \"{dir}\"\n"
  plant t name buildDir "globs = [\"Mitos.Core.+\"]" "Dummy" ""
  let base := t.dir / ".lake/packages" / name
  let dest := if dir.isEmpty then ".lake/build" else dir
  expect s!"{name} builds X in its package" (← (base / dest / "lib/lean/Mitos/Core/X.olean").pathExists)
  refuse t label [s!"module Mitos.Core.X is Mitos.Core.* but its .olean is in package {name}"]

def coreRoot (t : Toy) (name dir label : String) (terms : List String) : CheckM Unit := do
  writeFile t.repo "Mitos/Core/Plant.lean" "def planted : Nat := 1\n"
  writeFile t.dir "core/Mitos/Core/Spec.lean" "import Mitos.Core.Plant
namespace Mitos.Core.Spec
def usedPlant : Nat := planted
end Mitos.Core.Spec
"
  plant t name s!"buildDir = \"../../../{dir}\"\n" "roots = [\"Mitos.Core.Plant\"]"
    "ToyCore" "roots = [\"Mitos.Core.Spec\"]"
  let modules := t.dir / dir / "lib/lean/Mitos/Core"
  expect s!"{name} builds Plant outside the package" (← (modules / "Plant.olean").pathExists)
  -- Lean looks up both modules in the first directory containing Mitos.
  if dir != "core/.lake/build" then
    runOk "cp" #[(t.dir / "core/.lake/build/lib/lean/Mitos/Core/Spec.olean").toString,
      (modules / "Spec.olean").toString]
  refuse t label ("Mitos.Core.Plant" :: terms)

/-- The compiled file is in no build that a spec module may come from. -/
def outside : String := "is not the toolchain, core's build, or a package in the root manifest"

/-- A second spec in the checkout, compiled and with its source at `other/core`, so that its path ends
as core's does (#448). Its meaning differs from core's, so the gate must not take it for core's. -/
def otherCore (t : Toy) : CheckM Unit := do
  let library := "\ndefaultTargets = [\"Spec\"]\n\n[[lean_lib]]\nname = \"Spec\"\nroots = [\"Mitos.Core.Spec\"]\n"
  let require (name dir : String) := s!"\n[[require]]\nname = \"{name}\"\npath = \"{dir}\"\n"
  let write (dir name value : String) : IO Unit := do
    writeFile t.dir s!"{dir}/lakefile.toml" (s!"name = \"{name}\"" ++ library)
    writeFile t.dir s!"{dir}/Mitos/Core/Spec.lean"
      s!"namespace Mitos.Core.Spec\ndef meaning : Nat := {value}\nend Mitos.Core.Spec\n"
    for args in [#["update"], #["build"]] do discard <| lake (t.dir / dir) args
  let refuseOther (label : String) (terms : List String) : CheckM Unit := do
    let lp ← lake t.dir #["env", "printenv", "LEAN_PATH"]
    expect s!"{label}: Lake puts other/core's build first"
      (lp.startsWith (t.dir / "other/core/.lake/build/lib/lean").toString) lp
    refuseWith t lp (← lake t.dir #["env", "printenv", "PATH"]) label ("Mitos.Core.Spec" :: outside :: terms)
  writeFile t.dir "other/core/lean-toolchain" (← IO.FS.readFile (t.root / "lean-toolchain"))
  write "core" "mitos-core" "1"
  write "other/core" "mitos-core" "2"
  let root := "name = \"toy-root\"\n" ++ require "mitos-core" "core"
  writeFile t.dir "lakefile.toml" root
  discard <| lake t.dir #["update"]
  let (lp, path) ← lakePaths t.root t.dir
  expectRun "the checkout's own core passes" (← runManifests t.root t.dir lp path) 0
    ["every spec module is reached"]

  -- The root lakefile still names core. Lake builds what the manifest names.
  let manifest := t.dir / "lake-manifest.json"
  let honest ← IO.FS.readFile manifest
  let moved := honest.replace "\"dir\": \"core\"" "\"dir\": \"other/core\""
  expect "the root manifest names core's folder once" ((honest.splitOn "\"dir\": \"core\"").length == 2) honest
  IO.FS.writeFile manifest moved
  refuseOther "a root manifest that moves mitos-core is refused"
    ["path package mitos-core in the root lake-manifest.json is at other/core, not this checkout's core"]

  -- Another package, listed first, with mitos-core where it belongs.
  write "other/core" "stranger" "2"
  writeFile t.dir "lakefile.toml"
    ("name = \"toy-root\"\n" ++ require "stranger" "other/core" ++ require "mitos-core" "core")
  discard <| lake t.dir #["update"]
  refuseOther "another package's Mitos.Core.Spec in a folder named core is refused" []

/-- Lake targets a writable scratch prefix. Only the gate sees it as LEAN_SYSROOT.
Use Init.Prelude alone so that this prefix needs just one real toolchain module. -/
def toolRoot (t : Toy) (sysroot : FilePath) : CheckM Unit := do
  let lib := sysroot / "lib/lean"
  writeFile t.dir "toolspoof/lakefile.toml" "name = \"toolspoof\"
buildDir = \"../../sysroot\"
defaultTargets = [\"ToolSpoof\"]

[[lean_lib]]
name = \"ToolSpoof\"
"
  writeFile t.dir "toolspoof/ToolSpoof.lean" "prelude\nimport Init.Prelude\ndef toolMarker : Nat := 1\n"
  writeFile t.dir "core/lakefile.toml" "name = \"toy-core\"
packagesDir = \"../.lake/packages\"
defaultTargets = [\"ToyCore\"]

[[require]]
name = \"toolspoof\"
path = \"../toolspoof\"

[[lean_lib]]
name = \"ToyCore\"
globs = [\"Mitos.Core.+\"]
"
  writeFile t.dir "core/Mitos/Core/Spec.lean" "prelude
import ToolSpoof
namespace Mitos.Core.Spec
def usedTool : Nat := toolMarker
end Mitos.Core.Spec
"
  build t "toolspoof"
  let src ← lake t.dir #["env", "lean", "--print-prefix"]
  IO.FS.createDirAll (lib / "Init")
  for f in ← (FilePath.mk src / "lib/lean/Init").readDir do
    if f.fileName.startsWith "Prelude." then
      runOk "cp" #[f.path.toString, (lib / "Init").toString]
  expect "Lake built ToolSpoof in the disposable toolchain" (← (lib / "ToolSpoof.olean").pathExists)
  let sidecars : List FilePath := [lib / "ToolSpoof.olean.hash", lib / "ToolSpoof.trace"]
  expect "Lake left both sidecars next to ToolSpoof" (← sidecars.allM (·.pathExists))
  let (lp, path) ← lakePaths t.root t.dir
  writeDependents t.dir
  let check := Workspace.runGate t.root #["manifests"] (some t.dir)
    #[("LEAN_PATH", some lp), ("PATH", some path), ("LAKE_NO_CACHE", some "1"),
      ("LEAN_SYSROOT", some sysroot.toString)] (some Workspace.isolatedTimeoutMs)
  let refused := ["ToolSpoof", "Lake .trace or .olean.hash"]
  expectRun "a package buildDir aimed at the toolchain is refused" (← check) 1 refused
  -- Lake writes both files, so each must also be enough alone.
  for p in sidecars do
    let saved ← IO.FS.readBinFile p
    IO.FS.removeFile p
    expectRun s!"the toolchain refusal needs no {p.fileName.getD ""}" (← check) 1 refused
    IO.FS.writeBinFile p saved

def run (ctx : Context) : CheckM Unit :=
  IO.FS.withTempDir fun tmp => do
    let root ← IO.FS.realPath ctx.root
    let tmp ← IO.FS.realPath tmp
    refusals (← setup root (tmp / "refusals")) (tmp / "init-sentinel")
    packageRoot (← setup root (tmp / "plain")) "badname" ""
      "a toy module named Mitos.Core.X is refused"
    packageRoot (← setup root (tmp / "nested")) "builddir" "core/.lake/build"
      "a package buildDir under the package tree is refused for Mitos.Core"
    let tool := tmp / "tool"
    toolRoot (← setup root tool) (tool / "sysroot")
    coreRoot (← setup root (tmp / "core")) "outbuild" "core/.lake/build"
      "a package buildDir at core's build is refused" ["does not exist"]
    coreRoot (← setup root (tmp / "suffix")) "suffixbuild" "x/core/.lake/build"
      "a package buildDir whose path only ends like core's build is refused" [outside]
    otherCore (← setup root (tmp / "other"))

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.ManifestsOrigin
