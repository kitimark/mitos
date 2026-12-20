module

public import MitosGate.CoreBuild
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The shared build of core (#1166): `CoreBuild.ensure` builds core once for each set of inputs, and a
judging directory mounts that build read-only.

The pure half checks the cache key: a change to any byte of core's files, the toolchain pin or
core's manifest gives other inputs, so another entry, and an entry serves only its own inputs.

The program half runs `ensure` on a small core of two modules and no packages, under a root of its
own: a second call serves the same entry without building; a change to a core file, the toolchain
pin or the manifest builds a new entry; an entry whose build did not finish is built again; and an
entry that holds other inputs is not used. Like the other suites that build, it needs `bwrap` and
`lake`.
-/

namespace MitosGateTest.Suite.CoreBuild

open MitosGate MitosGate.CoreBuild MitosGate.CacheEntry
open System (FilePath)

def toolchain : String := "leanprover/lean4:v4.36.0\n"

def coreManifest : String :=
  "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": []}\n"

def lakefile : String :=
  "name = \"judge_core\"\npackagesDir = \"packages\"\n\n[[lean_lib]]\nname = \"JudgeCore\"\n" ++
    "globs = [\"Mitos.Core\", \"Mitos.Core.+\"]\n"

def manifest : String :=
  "{\"version\": \"1.3.0\", \"packagesDir\": \"packages\", \"packages\": [], \"name\": \"judge_core\"}\n"

def core (n : Nat) : Array (String × String) :=
  #[("Mitos/Core.lean", s!"import Mitos.Core.A\ndef Mitos.Core.answer : Nat := Mitos.Core.A.base + {n}\n"),
    ("Mitos/Core/A.lean", "def Mitos.Core.A.base : Nat := 0\n")]

/-- The inputs and files of a core whose one module defines `answer` as `n`. -/
def of (n : Nat) (tc := toolchain) (cm := coreManifest) : List (String × String) × List (String × String) :=
  (inputs "g" tc cm lakefile manifest (core n), files tc lakefile manifest (core n))

def keys : CheckM Unit := do
  let base := (of 1).1
  let changed : List (String × List (String × String)) :=
    [("a core file", (of 2).1), ("the toolchain pin", (of 1 (tc := toolchain ++ "\n")).1),
     ("core's manifest", (of 1 (cm := coreManifest ++ " ")).1),
     ("the gate's Lean", inputs "h" toolchain coreManifest lakefile manifest (core 1)),
     ("the package's lakefile", inputs "g" toolchain coreManifest (lakefile ++ "\n") manifest (core 1)),
     ("a core file's path",
       inputs "g" toolchain coreManifest lakefile manifest
         #[("Mitos/Core/B.lean", (core 1)[0]!.2), (core 1)[1]!])]
  for (what, other) in changed do
    expect s!"core build key: a change to {what} gives other inputs" (other != base)
    expect s!"core build key: an entry of the old inputs does not serve a change to {what}"
      (!cacheHit (entryText base) other)
    expect s!"core build key: a change to {what} names another entry"
      ((← entryName other) != (← entryName base))
  expect "core build key: an entry serves its own inputs" (cacheHit (entryText base) base)
  expectEq "core build key: the inputs hold every core file, the pin and the manifest"
    ((of 1).1.map (·.1)) ["format", "gate-lean-githash", "lean-toolchain", "core-lake-manifest",
      "lakefile.toml", "lake-manifest.json", "Mitos/Core.lean", "Mitos/Core/A.lean"]

/-- The `.olean` of `Mitos.Core` in an entry. -/
def olean (entry : FilePath) : IO ByteArray :=
  IO.FS.readBinFile (entry / ".lake" / "build" / "lib" / "lean" / "Mitos" / "Core.olean")

def builds (root packages : FilePath) : CheckM Unit := do
  let (i1, f1) := of 1
  let prepare (entry : FilePath) : IO Unit := do
    if ← (entry / "inputs.json").pathExists then throw <| IO.userError "already published"
    IO.FS.writeFile (entry / "prepared") "ready"
  let r ← ensure root packages i1 f1 prepare
  let .ok a := r
    | expect "core build: a small core builds" false (match r with | .error w => w | .ok _ => "")
  expect "core build: the entry holds the build's object files"
    (← (a / ".lake" / "build" / "ir" / "Mitos" / "Core.c.o.export").pathExists)
  let stamp ← (a / "inputs.json").metadata
  let first ← olean a
  expectEq "core build: preparation finished before publication"
    (← IO.FS.readFile (a / "prepared")) "ready"
  match ← ensure root packages i1 f1 prepare with
  | .ok a' =>
    expect "core build: a second call serves the same entry" (a' == a)
    expect "core build: a second call does not build again"
      ((← (a / "inputs.json").metadata).modified == stamp.modified && (← olean a) == first)
  | .error why => expect "core build: a second call serves the same entry" false why
  let changes : List (String × (List (String × String) × List (String × String))) :=
    [("a core file", of 2), ("the toolchain pin", of 1 (tc := toolchain ++ "\n")),
     ("core's manifest", of 1 (cm := coreManifest ++ " "))]
  for (what, (i, f)) in changes do
    match ← ensure root packages i f with
    | .ok e =>
      expect s!"core build: a change to {what} builds a new entry" (e != a && (← olean e).size > 0)
    | .error why => expect s!"core build: a change to {what} builds a new entry" false why
  match ← ensure root packages (of 2).1 (of 2).2 with
  | .ok e => expect "core build: the changed core file is what the new entry built" ((← olean e) != first)
  | .error why => expect "core build: the changed core file is what the new entry built" false why
  -- A build that did not finish leaves an entry with no `inputs.json`.
  let (i3, f3) := of 3
  let unfinished := root / (← entryName i3)
  let failed ← try
    discard <| ensure root packages i3 f3 fun entry => do
      IO.FS.writeFile (entry / "junk") ""
      throw <| IO.userError "interrupted preparation"
    pure false
  catch _ => pure true
  expect "core build: failed preparation leaves no publication marker"
    (failed && (← (unfinished / "junk").pathExists) && !(← (unfinished / "inputs.json").pathExists))
  match ← ensure root packages i3 f3 with
  | .ok e =>
    expect "core build: an entry whose build did not finish is built again"
      (!(← (e / "junk").pathExists) && (← (e / "inputs.json").pathExists))
  | .error why => expect "core build: an entry whose build did not finish is built again" false why
  -- An entry whose `inputs.json` holds other inputs, as a collision of names would.
  let (i4, f4) := of 4
  let other := root / (← entryName i4)
  IO.FS.createDirAll other
  IO.FS.writeFile (other / "inputs.json") (entryText i1)
  match ← ensure root packages i4 f4 with
  | .ok _ => expect "core build: an entry that holds other inputs is not used" false
  | .error why =>
    expectContains "core build: an entry that holds other inputs is not used" why "holds other inputs"

/-- The gate passes `.lake/judge-core` under a relative Mitos root, as CI runs it. -/
def relativeRoot (packages : FilePath) : CheckM Unit := do
  let root : FilePath := ".lake" / s!"core-build-test-{← IO.Process.getPID}"
  try
    let (i, f) := of 5
    match ← ensure root packages i f with
    | .ok e => expect "core build: a relative root builds" (e.isAbsolute && (← olean e).size > 0)
    | .error why => expect "core build: a relative root builds" false why
  finally
    if ← root.pathExists then IO.FS.removeDirAll root

def run (_ : Context) : CheckM Unit := do
  keys
  let tmp ← IO.FS.createTempDir
  try
    let packages := tmp / "packages"
    IO.FS.createDirAll packages
    builds (tmp / "root") packages
    relativeRoot packages
  finally
    IO.FS.removeDirAll tmp

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CoreBuild
