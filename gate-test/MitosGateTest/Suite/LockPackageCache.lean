module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.LockPackageManifest
public import MitosGateTest.Workspace

@[expose] public section

/-!
Lake can unpack a local release into a package's configured build directory. Here the
directory escapes the package but stays inside the disposable workspace. Test both cache
settings, then use the actual search path from Lake for both lock commands.
-/

namespace MitosGateTest.Suite.LockPackageCache

open System (FilePath)
open Workspace (writeFile git runOk)
open LockPackageManifest (withCleanSpec writeSpec lake lakePaths runLock expectLock)

/-- A tagged package with a source module and a release containing only a marker. -/
def releasePackage (tmp : FilePath) (toolchain : String) : IO FilePath := do
  let repo := tmp / "relrepo"
  let payload := tmp / "relpayload"
  let release := repo / "releases/download/v1"
  IO.FS.createDirAll release
  IO.FS.createDirAll (payload / "lib/lean")
  writeFile payload "planted.txt" "planted\n"
  runOk "tar" #["-czf", (release / "relpkg.tar.gz").toString, "-C", payload.toString, "."]

  let pkg := tmp / "relpkg"
  writeFile pkg "lean-toolchain" toolchain
  writeFile pkg "lakefile.toml" s!"name = \"relpkg\"
buildDir = \"../../../relout\"
preferReleaseBuild = true
releaseRepo = \"file://{repo}\"
buildArchive = \"relpkg.tar.gz\"
defaultTargets = [\"RelPkg\"]

[[lean_lib]]
name = \"RelPkg\"
"
  writeFile pkg "RelPkg.lean" "def relVal : Nat := 1\n"
  discard <| git pkg #["init", "-q"]
  discard <| git pkg #["add", "-A"]
  discard <| git pkg #["commit", "-q", "-m", "relpkg"]
  discard <| git pkg #["-c", "tag.gpgSign=false", "tag", "v1"]
  return pkg

def releaseWorkspace (tmp : FilePath) (toolchain : String) : IO FilePath := do
  let pkg ← releasePackage tmp toolchain
  let rev ← git pkg #["rev-parse", "HEAD"]
  let dir := tmp / "relws"
  writeSpec dir
  for d in [dir, dir / "core"] do writeFile d "lean-toolchain" toolchain
  writeFile dir "lakefile.toml"
    "name = \"rel-root\"\n\n[[require]]\nname = \"rel-core\"\npath = \"core\"\n"
  writeFile dir "core/lakefile.toml" s!"name = \"rel-core\"
packagesDir = \"../.lake/packages\"
defaultTargets = [\"RelCore\"]

[[require]]
name = \"relpkg\"
git = \"file://{pkg}\"
rev = \"{rev}\"

[[lean_lib]]
name = \"RelCore\"
roots = [\"Mitos.Core.Spec\"]
"
  discard <| lake (dir / "core") #["update", "relpkg"] (allowCache := true)
  discard <| lake dir #["update"] (allowCache := true)
  return dir

def run (ctx : Context) : CheckM Unit :=
  withCleanSpec ctx fun spec => do
    let root ← IO.FS.realPath ctx.root
    let dir ← releaseWorkspace spec.tmp (← IO.FS.readFile (root / "lean-toolchain"))
    let core := dir / "core"
    let build := dir / "relout"
    let marker := build / "planted.txt"
    discard <| lake core #["build", "relpkg"]
    discard <| lake core #["build"]
    expect "LAKE_NO_CACHE=1 builds the source module"
      (← (build / "lib/lean/RelPkg.olean").pathExists)
    expect "LAKE_NO_CACHE=1 skips the local release archive" (!(← marker.pathExists))

    for d in [build, dir / ".lake/packages/relpkg/.lake"] do
      if ← d.pathExists then IO.FS.removeDirAll d
    discard <| lake core #["build", "relpkg"] (allowCache := true)
    let contents ← if ← marker.pathExists then IO.FS.readFile marker else pure ""
    expectEq "without LAKE_NO_CACHE the local release lands outside the package" contents "planted\n"

    let (lp, path) ← lakePaths root dir
    let terms := ["relpkg/../../../relout/lib/lean", "for package relpkg resolves to", "outside"]
    let lock := dir / "statements.lock"
    expect "the release workspace starts without a lock" (!(← lock.pathExists))
    expectLock "lock with escaping buildDir" (← runLock root dir lp path #[]) 1 terms
    expect "lock refuses to create statements.lock" (!(← lock.pathExists))

    IO.FS.writeFile lock spec.lock
    expectLock "lock --check with escaping buildDir" (← runLock root dir lp path #["--check"]) 1
      (terms ++ ["statements.lock up to date", "every spec module is reached"])
    expect "lock --check preserves the clean lock" ((← IO.FS.readFile lock) == spec.lock)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockPackageCache
