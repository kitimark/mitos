module

public import MitosGate.Util
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.LockPackageManifest
public import MitosGateTest.Workspace

@[expose] public section

/-!
The reach check of `mitos-gate lock` and `lock --check`: every module of `core/Mitos/Core.lean` and
`core/Mitos/Core/` is reached from `Mitos.Core.Spec`, or the run fails and names each module it
missed. These are the cases of the retired `gate/lock-reach-test.sh`, in its order and under its
names.

Most cases run the binary in a copy of the spec's sources (`tree`): `statements.lock`, the root and
core `lake-manifest.json`, `core/Mitos/Core.lean` and `core/Mitos/Core/`, with `core/.lake/packages`
and `core/.lake/build` links to the repository's. The binary reads the compiled spec from the `LEAN_PATH` that `lake test`
gives the driver, as in `Suite.LockHeader`, so a source file that a case adds was never built. The
toy cases build a small Lake workspace with `LEAN_PATH` unset: a root that requires a `core` package
whose library has the globs of `core/lakefile.toml`. They run the binary there with the `LEAN_PATH`
that `lake env` gives in it. Nothing under the repository is written.

The script checked an exit code, a line of standard output and error that matched one extended
regular expression, and no line that matched another. A `Pat` here is such a pattern: literal pieces
and runs of digits, with an optional `^` and `$`, so it reads a `.` of the script's patterns as a
`.`. The script printed its check that the toy core builds once Spec imports the root file only on a
failure; here it is a check of its own.
-/

namespace MitosGateTest.Suite.LockReach

open System (FilePath)
open Workspace (has)

/-- How long one gate or Lake call may run. A `lock --check` takes about ten seconds. -/
def childMs : Nat := 600000

/-- A piece of a pattern: literal text, or one or more decimal digits. -/
inductive Piece where
  | lit (s : String)
  | digits

/-- A line pattern of `grep -E`: its pieces in order, anchored at the line's start (`^`) or end
(`$`) or not. -/
structure Pat where
  start : Bool := false
  stop : Bool := false
  pieces : List Piece

/-- `cs` starts with a match of `ps`, which ends at the end of `cs` when `stop`. -/
def matchAt (stop : Bool) : List Piece → List Char → Bool
  | [], cs => !stop || cs.isEmpty
  | .lit s :: ps, cs => s.toList.isPrefixOf cs && matchAt stop ps (cs.drop s.length)
  | .digits :: ps, cs =>
    (List.range (cs.takeWhile Char.isDigit).length).any fun i => matchAt stop ps (cs.drop (i + 1))

def Pat.matchLine (p : Pat) (l : String) : Bool :=
  let cs := l.toList
  if p.start then matchAt p.stop p.pieces cs
  else (List.range (cs.length + 1)).any fun i => matchAt p.stop p.pieces (cs.drop i)

/-- Some line of `text` matches. -/
def Pat.found (p : Pat) (text : String) : Bool := (text.splitOn "\n").any p.matchLine

def lit (s : String) : Pat := { pieces := [.lit s] }

/-- `^s`, `s$` or `^s$`. -/
def line (s : String) (start stop : Bool) : Pat := { start, stop, pieces := [.lit s] }

def reached : String := "every spec module is reached from Mitos.Core.Spec"
def missed : String := "not reached from Mitos.Core.Spec"
def spec : String := "core/Mitos/Core/Spec.lean"

/-- `$reached \([0-9]+ modules in <places>\)$`. -/
def reachedIn (places : String) : Pat :=
  { stop := true, pieces := [.lit s!"{reached} (", .digits, .lit s!" modules in {places})"] }

#guard (reachedIn "x/").found s!"a\n{reached} (12 modules in x/)\n"
#guard !(reachedIn "x/").found s!"{reached} ( modules in x/)"
#guard !(reachedIn "x/").found s!"{reached} (12 modules in x/) more"
#guard (line "ab" true false).found "c\nabc" && !(line "ab" true false).found "cab"
#guard (line "ab" false true).found "cab" && !(line "ab" false true).found "abc"

/-- The scratch folder of one run, and the repository whose gate binary runs. -/
structure Fx where
  root : FilePath
  tmp : FilePath

/-- The binary with `args` in `dir`, its standard output and error together. -/
def Fx.gate (fx : Fx) (dir : FilePath) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO (UInt32 × String) := do
  let o ← Workspace.runGate fx.root args (some dir) env (some childMs)
  return (o.exitCode, o.stdout ++ "\n" ++ o.stderr)

/-- The script's `expect` on one run of the binary: it exited `code`, printed a line that matches
`want`, none that matches `forbid`, and no uncaught exception. -/
def judge (name : String) (ran : UInt32 × String) (code : UInt32) (want : Pat)
    (forbid : Option Pat) : CheckM Unit := do
  let (got, text) := ran
  let problem :=
    if got != code then some s!"exit {got}, expected {code}"
    else if !want.found text then some "no line matches the expected pattern"
    else if forbid.any (·.found text) then some "a line matches the forbidden pattern"
    else if has text "uncaught exception" then some "an uncaught exception"
    else none
  expect name problem.isNone s!"{problem.getD ""}; output: {text}"

/-- The script's `tree`: a copy of the spec's sources and manifests at `tmp/name`, with core's
packages and build linked. -/
def tree (fx : Fx) (name : String) : IO FilePath := do
  let d := fx.tmp / name
  IO.FS.createDirAll (d / "core" / "Mitos")
  for rel in ["statements.lock", "lake-manifest.json", "core/lake-manifest.json", "core/Mitos/Core.lean"] ++
      Workspace.dependentManifests do
    MitosGate.copyFile (fx.root / rel) (d / rel)
  Workspace.runOk "cp" #["-R", (fx.root / "core/Mitos/Core").toString, (d / "core/Mitos/Core").toString]
  packages fx d
  return d
where
  packages (fx : Fx) (d : FilePath) : IO Unit := do
    IO.FS.createDirAll (d / "core" / ".lake")
    Workspace.runOk "ln" #["-s", (fx.root / "core/.lake/packages").toString,
      (d / "core/.lake/packages").toString]
    Workspace.linkCoreBuild fx.root d

/-! ## Copies of the repository's spec

A case that the script ran on the same tree with the same arguments as the case before it is judged
on that run's output.
-/

def copies (fx : Fx) : CheckM Unit := do
  let check := #["lock", "--check"]
  let main ← tree fx "main"
  judge "lock --check passes on a copy of the tree" (← fx.gate main check) 0
    (reachedIn "core/Mitos/Core.lean and core/Mitos/Core/") (lit missed)

  let noroot ← tree fx "noroot"
  IO.FS.removeFile (noroot / "core/Mitos/Core.lean")
  judge "the pass line names the folder alone where core/Mitos/Core.lean is absent"
    (← fx.gate noroot check) 0 (reachedIn "core/Mitos/Core/") (lit "core/Mitos/Core.lean")

  let top ← tree fx "top"
  IO.FS.writeFile (top / "core/Mitos/Core/Unreached.lean")
    "namespace Mitos\n\ndef unreachedSpec : Nat := 1\n\nend Mitos\n"
  let ran ← fx.gate top check
  judge "lock --check fails on an unreached module" ran 1
    (line "core/Mitos/Core/Unreached.lean: Mitos.Core.Spec does not import Mitos.Core.Unreached" true false)
    (lit reached)
  judge "the lock lines alone still match, so the reach check is what fails" ran 1
    (lit "statements.lock up to date") (lit "statements.lock is out of date")
  judge "lock --check names how many modules it missed" ran 1
    (line s!"1 spec module is not reached from Mitos.Core.Spec: import it from {spec}, which is a spec change, or delete it" true true)
    none

  let nested ← tree fx "nested"
  Workspace.writeFile nested "core/Mitos/Core/Spec/Nested.lean" "def nestedSpec : Nat := 1\n"
  IO.FS.writeFile (nested / "core/Mitos/Core/Other.lean") "def otherSpec : Nat := 1\n"
  let ran ← fx.gate nested check
  judge "lock --check fails on unreached modules in a subfolder and at the top" ran 1
    (line s!"2 spec modules are not reached from Mitos.Core.Spec: import each from {spec}, which is a spec change, or delete it" true true)
    (lit reached)
  judge "the nested module is named" ran 1
    (line "core/Mitos/Core/Spec/Nested.lean: Mitos.Core.Spec does not import Mitos.Core.Spec.Nested" true false)
    none

  let dotted ← tree fx "dotted"
  IO.FS.writeFile (dotted / "core/Mitos/Core/A.B.lean") "def dottedSpec : Nat := 1\n"
  judge "lock --check fails on a module whose file name holds a dot" (← fx.gate dotted check) 1
    (line "core/Mitos/Core/A.B.lean: Mitos.Core.Spec does not import" true false) (lit reached)

  let write ← tree fx "write"
  IO.FS.writeFile (write / "core/Mitos/Core/Written.lean") "def writtenSpec : Nat := 1\n"
  judge "lock fails on an unreached module when it writes the file too" (← fx.gate write #["lock"]) 1
    (line "core/Mitos/Core/Written.lean: Mitos.Core.Spec does not import" true false) (lit reached)
  let want ← IO.FS.readBinFile (fx.root / "statements.lock")
  let got ← IO.FS.readBinFile (write / "statements.lock")
  expect "lock writes the same statements.lock, so the unreached module has no line" (want == got)
    "the written statements.lock differs"

  let nocore := fx.tmp / "nocore"
  IO.FS.createDirAll (nocore / "core")
  for rel in ["statements.lock", "lake-manifest.json", "core/lake-manifest.json"] ++
      Workspace.dependentManifests do
    MitosGate.copyFile (fx.root / rel) (nocore / rel)
  tree.packages fx nocore
  judge "lock --check fails where core/Mitos/Core is not a folder" (← fx.gate nocore check) 1
    (lit "core/Mitos/Core is not a folder here") (lit reached)

/-- The library line that `core/lakefile.toml` gives `MitosCore`. -/
def globs : String := "globs = [\"Mitos.Core\", \"Mitos.Core.+\"]"

/-- The script's `grep -A1 '^name = "MitosCore"$' | grep -qxF`: the line `name = "MitosCore"` or the
line after it is `globs`. -/
def buildsCore (lakefile : String) : Bool :=
  let ls := lakefile.splitOn "\n"
  (List.range ls.length).any fun i =>
    ls[i]! == "name = \"MitosCore\"" && (ls[i]! == globs || ls[i + 1]?.getD "" == globs)

#guard buildsCore s!"[[lean_lib]]\nname = \"MitosCore\"\n{globs}\n"
#guard !buildsCore s!"name = \"MitosCore\"\nroots = []\n{globs}\n"

/-! ## A toy core, built with Lake -/

/-- Run `cmd` with `LEAN_PATH` unset. -/
def proc (cmd : String) (args : Array String) (cwd : FilePath) : IO IO.Process.Output :=
  Workspace.runProc cmd args (some cwd) #[("LEAN_PATH", none)] (some childMs)

/-- The script's `toy_build`: Spec with `header` before its declaration, then `lake update` and
`lake build` in the toy's core and `lake update` in the toy, stopping at the first failure. -/
def toyBuild (toy : FilePath) (header : String) : IO (Bool × String) := do
  IO.FS.writeFile (toy / "core/Mitos/Core/Spec.lean")
    (header ++ "namespace Mitos\n\ndef specOnly : Nat := 2\n\nend Mitos\n")
  let mut log := ""
  for (dir, args) in [(toy / "core", #["update"]), (toy / "core", #["build"]), (toy, #["update"])] do
    let o ← proc "lake" args dir
    log := log ++ o.stdout ++ o.stderr
    unless o.exitCode == 0 do return (false, log)
  LockPackageManifest.writeDependents toy
  return (true, log)

def toyCases (fx : Fx) : CheckM Unit := do
  let toy := fx.tmp / "toy"
  IO.FS.createDirAll (toy / "core/Mitos/Core")
  MitosGate.copyFile (fx.root / "lean-toolchain") (toy / "lean-toolchain")
  MitosGate.copyFile (fx.root / "lean-toolchain") (toy / "core/lean-toolchain")
  IO.FS.writeFile (toy / "lakefile.toml")
    "name = \"toy-root\"\n\n[[require]]\nname = \"toy-core\"\npath = \"core\"\n"
  IO.FS.writeFile (toy / "core/lakefile.toml")
    ("name = \"toy-core\"\ndefaultTargets = [\"ToyCore\"]\n\n[[lean_lib]]\nname = \"ToyCore\"\n" ++
      globs ++ "\n")
  IO.FS.writeFile (toy / "core/Mitos/Core.lean") "namespace Mitos\n\ndef rootOnly : Nat := 1\n\nend Mitos\n"
  let (built, log) ← toyBuild toy ""
  let olean ← (toy / "core/.lake/build/lib/lean/Mitos/Core.olean").pathExists
  expect "Lake builds core/Mitos/Core.lean in a toy core whose Spec does not import it" (built && olean)
    s!"built {built}, Mitos/Core.olean {olean}: {log}"
  unless built && olean do return
  let lp := MitosGate.trim (← proc "lake" #["env", "printenv", "LEAN_PATH"] toy).stdout
  let env := #[("LEAN_PATH", some lp)]
  let rootLine := line "core/Mitos/Core.lean: Mitos.Core.Spec does not import Mitos.Core," true false
  judge "lock fails when Mitos.Core.Spec does not import core/Mitos/Core.lean"
    (← fx.gate toy #["lock"] env) 1 rootLine (lit reached)
  let lock ← lockText toy
  expect "the lock it wrote has a line for Spec's declaration and none for the root file's"
    ((lock.splitOn "\n").any (·.startsWith "def Mitos.specOnly ") && !has lock "Mitos.rootOnly") lock
  let ran ← fx.gate toy #["lock", "--check"] env
  judge "lock --check fails on that lock too, and names the root file" ran 1 rootLine (lit reached)
  judge "the lock lines match there, so the reach check is what fails" ran 1
    (lit "statements.lock up to date") (lit "statements.lock is out of date")
  judge "the hint for the root file alone does not offer to delete it" ran 1
    (line s!"1 spec module is not reached from Mitos.Core.Spec: import it from {spec}, which is a spec change" true true)
    (lit "delete")
  IO.FS.writeFile (toy / "core/Mitos/Core/Extra.lean") "def extraSpec : Nat := 1\n"
  judge "with a folder module unreached too, the hint offers to delete only a module under the folder"
    (← fx.gate toy #["lock", "--check"] env) 1
    (line s!"2 spec modules are not reached from Mitos.Core.Spec: import each from {spec}, which is a spec change, or delete it if it is under core/Mitos/Core/" true true)
    (line "delete it" false true)
  IO.FS.removeFile (toy / "core/Mitos/Core/Extra.lean")
  let (built, log) ← toyBuild toy "import Mitos.Core\n"
  expect "the toy core builds once Spec imports the root file" built log
  unless built do return
  judge "lock passes on the same toy core once Spec imports the root file" (← fx.gate toy #["lock"] env)
    0 (lit reached) (lit missed)
  judge "lock --check passes there too" (← fx.gate toy #["lock", "--check"] env) 0 (lit reached)
    (lit missed)
  let lock ← lockText toy
  expect "the root file's declaration then has a line"
    ((lock.splitOn "\n").any (·.startsWith "def Mitos.rootOnly ")) lock
where
  lockText (toy : FilePath) : IO String := do
    let p := toy / "statements.lock"
    if ← p.pathExists then IO.FS.readFile p else pure ""

def run (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let fx : Fx := { root := ← IO.FS.realPath ctx.root, tmp := ← IO.FS.realPath tmp }
    copies fx
    let lakefile ← IO.FS.readFile (fx.root / "core/lakefile.toml")
    expect "core/lakefile.toml builds Mitos.Core and Mitos.Core.+, the modules the reach check lists"
      (buildsCore lakefile) lakefile
    toyCases fx

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockReach
