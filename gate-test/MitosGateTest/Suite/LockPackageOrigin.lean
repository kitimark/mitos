module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.LockPackageReach

@[expose] public section

/-!
The refusal, initializer and module origin cases of the former lock package shell suite.
Build real local packages and require the diagnostic for each planted declaration.
All build destinations, even the toolchain prefix seen by the lock, are disposable.
-/

namespace MitosGateTest.Suite.LockPackageOrigin

open System (FilePath)
open Workspace (writeFile git runOk)
open LockPackageReach (Toy setup toy)
open LockPackageManifest (lake lakePaths runLock expectLock writeDependents)

def build (t : Toy) (name : String) : IO Unit := do
  discard <| lake (t.dir / "core") #["update", name]
  discard <| lake t.dir #["update"]
  discard <| lake (t.dir / "core") #["build"]

def refuse (t : Toy) (label : String) (terms : List String) : CheckM Unit := do
  let (lp, path) ← lakePaths t.root t.dir
  let before ← IO.FS.readFile (t.dir / "statements.lock")
  expectLock label (← runLock t.root t.dir lp path #["--check"]) 1 terms
  expect s!"{label} without rewriting the lock" ((← IO.FS.readFile (t.dir / "statements.lock")) == before)

def refusals (t : Toy) (sentinel : FilePath) : CheckM Unit := do
  writeFile t.repo "ToyExt/Axiom.lean" "namespace ToyExt.Axiom\naxiom boom : Nat\nend ToyExt.Axiom\n"
  writeFile t.repo "ToyExt/Unsafe.lean" "unsafe def ToyExt.danger (n : Nat) : Nat := n\n"
  writeFile t.repo "ToyExt/Opaque.lean" "namespace ToyExt.Opaque
private opaque hidden : Nat
def usesHidden : Nat := hidden
end ToyExt.Opaque
"
  writeFile t.repo "ToyExt/InitWrite.lean"
    s!"initialize probe : Unit ← do\n  IO.FS.writeFile {repr sentinel.toString} \"ran\"\n"
  t.spec "" ""
  t.publish "ToyExt.lean" (toy 1 2)
  discard <| t.lock "prepare clean lock for refusal cases"

  let reached (label modName extra : String) (terms : List String) : CheckM Unit := do
    t.spec modName extra
    discard <| lake (t.dir / "core") #["build"]
    refuse t label terms
  reached "a reached unlisted spec opaque is refused" "" "private opaque hiddenSpec : Nat := 0
private inductive HiddenW : Type
| mk : hiddenSpec = 0 → HiddenW
def usedHiddenW : Prop := Nonempty HiddenW" ["opaque", "hiddenSpec"]
  reached "a reached toy axiom is refused" "Axiom"
    "noncomputable def usedBoom : Nat := ToyExt.Axiom.boom" ["axiom", "boom"]
  reached "a reached toy unsafe definition is refused" "Unsafe"
    "unsafe def usedDanger : Nat := ToyExt.danger 0" ["unsafe", "danger"]
  reached "a reached unlisted toy opaque is refused" "Opaque"
    "def usedHidden : Nat := ToyExt.Opaque.usesHidden" ["opaque", "hidden"]

  t.spec "InitWrite" ""
  discard <| lake (t.dir / "core") #["build"]
  expectEq "importing the toy initializer at build time writes the sentinel"
    (← IO.FS.readFile sentinel) "ran"
  IO.FS.removeFile sentinel
  let (lp, path) ← lakePaths t.root t.dir
  expectLock "lock a spec importing the toy initializer" (← runLock t.root t.dir lp path #[])
    0 ["wrote statements.lock"]
  expect "a toy initialize that writes a file leaves no file after lock" (!(← sentinel.pathExists))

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
  writeFile t.dir "statements.lock" (← IO.FS.readFile (t.root / "statements.lock"))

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

def coreRoot (t : Toy) (name dir label : String) : CheckM Unit := do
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
  refuse t label ["Mitos.Core.Plant", "does not exist"]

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
  let before ← IO.FS.readFile (t.root / "statements.lock")
  writeFile t.dir "statements.lock" before
  let (lp, path) ← lakePaths t.root t.dir
  writeDependents t.dir
  let check := Workspace.runGate t.root #["lock", "--check"] (some t.dir)
    #[("LEAN_PATH", some lp), ("PATH", some path), ("LAKE_NO_CACHE", some "1"),
      ("LEAN_SYSROOT", some sysroot.toString)] (some Workspace.isolatedTimeoutMs)
  let refused := ["ToolSpoof", "Lake .trace or .olean.hash"]
  expectLock "a package buildDir aimed at the toolchain is refused" (← check) 1 refused
  -- Lake writes both files, so each must also be enough alone.
  for p in sidecars do
    let saved ← IO.FS.readBinFile p
    IO.FS.removeFile p
    expectLock s!"the toolchain refusal needs no {p.fileName.getD ""}" (← check) 1 refused
    IO.FS.writeBinFile p saved
  expect "refusing ToolSpoof preserves the lock" ((← IO.FS.readFile (t.dir / "statements.lock")) == before)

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
      "a package buildDir at core's build is refused"
    coreRoot (← setup root (tmp / "suffix")) "suffixbuild" "x/core/.lake/build"
      "a package buildDir whose path only ends like core's build is refused"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockPackageOrigin
