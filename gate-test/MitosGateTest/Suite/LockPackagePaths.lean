module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.LockPackageManifest
public import MitosGateTest.Workspace

@[expose] public section

/-!
Exercise package LEAN_PATH entries through the real lock command. Keep the symlinks on disk
and the relative paths unnormalized so the gate must resolve them from the case directory.
-/

namespace MitosGateTest.Suite.LockPackagePaths

open Workspace (writeFile runOk)
open LockPackageManifest (withCleanSpec writeSpec manifest)

def run (ctx : Context) : CheckM Unit :=
  withCleanSpec ctx fun spec => do
    let dir := spec.tmp / "symws"
    let packages := dir / ".lake/packages"
    let outside := spec.tmp / "symout"
    let build := packages / "sympkg/.lake/build"
    writeSpec dir
    writeFile dir "statements.lock" spec.lock
    for root in [dir, dir / "core"] do writeFile root "lake-manifest.json" (manifest (some "aaa"))

    let check (name : String) (entries : List String) (code : UInt32) (terms : List String) :=
      spec.check dir name code
        (terms ++ ["statements.lock up to date", "every spec module is reached"]) entries

    IO.FS.createDirAll (outside / "lib/lean")
    IO.FS.createDirAll (packages / "sympkg/.lake")
    runOk "ln" #["-s", outside.toString, build.toString]
    runOk "ln" #["-s", outside.toString, (packages / "symroot").toString]
    let entry := (build / "lib/lean").toString
    check "symlinked build" [entry] 1 ["package sympkg resolves to", "outside"]
    IO.FS.removeFile build
    runOk "ln" #["-s", (spec.tmp / "sym-missing").toString, build.toString]
    check "dangling build" [entry] 1 ["for package sympkg", "cannot be resolved"]

    check "symlinked package" [(packages / "symroot/.lake/build/lib/lean").toString] 1
      ["package symroot at", "outside"]
    check "symlinked package via parent" ["core/../.lake/packages/symroot/.lake/build/lib/lean"] 1
      ["package symroot at", "outside"]
    IO.FS.createDirAll (packages / "inpkg/.lake/build/lib/lean")
    check "ordinary core and package"
      ["core/.lake/build/lib/lean", ".lake/packages/inpkg/.lake/build/lib/lean"] 0 []
    check "packagesDir escape" [(packages / "../outside").toString] 1 ["escapes"]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockPackagePaths
