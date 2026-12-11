module

public import MitosGateTest.Discover
public import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
How the driver finds its suites (`MitosGateTest.Discover`): what stops it before any suite runs, on
`problems` and on planted suite files. Each planted case runs this driver (`IO.appPath`) in a scratch
root whose `gate-test/MitosGateTest/Suite/` holds the case's files, so what that driver imports goes
when it exits. The planted modules are compiled with `lean -o` into a scratch folder, which goes
first on the search path. Lean finds every module of one root in the first folder of the search
path that holds the root's folder, so the scratch `MitosGateTest/` links every module of the
build's, other than its suites.
-/

namespace MitosGateTest.Suite.Discover

open Lean MitosGateTest.Discover
open System (FilePath)

def found (m : Name) (declared : Bool) (names : Option Name) : Found := { module := m, declared, names }

/-- The prefix of every planted module's text. -/
def header (imports : List Name) (ns : Name) : String :=
  "module\n\n" ++ String.join (imports.map (s!"public import {·}\n")) ++
    s!"\n@[expose] public section\n\nnamespace {ns}\n\n"

/-- A planted module that declares `body` in the namespace `ns`. -/
def planted (imports : List Name) (ns : Name) (body : String) : String :=
  header imports ns ++ body ++ s!"\n\nend {ns}\n"

/-- The planted modules, in the order they compile: a suite file's module that declares its suite,
one that declares no suite, one whose `suite` has another type, one whose suite names another
module, and one whose `suite` another module declares. -/
def modules : List (Name × String) :=
  [ (`MitosGateTest.Suite.Good, planted [`MitosGateTest.Suite] `MitosGateTest.Suite.Good
      "def suite : MitosGateTest.Suite :=\n  { module := this_module%, run := fun _ =>\n    MitosGateTest.expect \"planted\" (MitosGate.ciLine \"a\" == \"a\") }"),
    (`MitosGateTest.Suite.Missing, planted [`MitosGateTest.Suite] `MitosGateTest.Suite.Missing
      "def notTheSuite : MitosGateTest.Suite := { module := this_module%, run := fun _ => pure () }"),
    (`MitosGateTest.Suite.WrongType, planted [`MitosGateTest.Suite] `MitosGateTest.Suite.WrongType
      "def suite : Nat := 0"),
    (`MitosGateTest.Suite.Other, planted [`MitosGateTest.Suite] `MitosGateTest.Suite.Other
      "def suite : MitosGateTest.Suite := { module := `MitosGateTest.Suite.Good, run := fun _ => pure () }"),
    (`MitosGateTest.PlantedHelper, planted [`MitosGateTest.Suite] `MitosGateTest.Suite.Imp
      "def suite : MitosGateTest.Suite := { module := `MitosGateTest.Suite.Imp, run := fun _ => pure () }"),
    (`MitosGateTest.Suite.Imp, planted [`MitosGateTest.PlantedHelper] `MitosGateTest.Suite.Imp
      "def other : Nat := 0") ]

def outText (out : IO.Process.Output) : String := s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

/-- The build's folder of `MitosGateTest` modules: the first folder of the search path that
`lake test` gives this driver that holds one. -/
def buildDir : IO FilePath := do
  let sp := System.SearchPath.parse ((← IO.getEnv "LEAN_PATH").getD "")
  match ← sp.findM? fun p => (p / "MitosGateTest").isDir with
  | some p => IO.FS.realPath (p / "MitosGateTest")
  | none => throw <| IO.userError "no folder of LEAN_PATH holds MitosGateTest/"

/-- The search path of a planted case: the scratch folder, then this driver's. -/
def leanPath (tmp : FilePath) : IO String :=
  return s!"{tmp / "lib"}{System.SearchPath.separator}{(← IO.getEnv "LEAN_PATH").getD ""}"

/-- This driver, run in a scratch root whose suite folder holds the files of `names`. -/
def driveIn (tmp : FilePath) (case : String) (names : List String) (args : Array String) :
    IO IO.Process.Output := do
  let root := tmp / "cases" / case
  IO.FS.createDirAll (root / suiteDir)
  for n in names do IO.FS.writeFile (root / suiteDir / s!"{n}.lean") ""
  Workspace.runProc (← IO.appPath).toString args (some root)
    (env := #[("LEAN_PATH", some (← leanPath tmp))]) (timeoutMs := some 600000)

/-- The driver stopped before any suite ran, with a line on standard error that names every part of
`parts`. -/
def expectStops (name : String) (out : IO.Process.Output) (parts : List String) : CheckM Unit :=
  expect name (out.exitCode == 1 && Workspace.has out.stderr "mitos-test: no suite ran" &&
      (out.stderr.splitOn "\n").any fun l => parts.all (Workspace.has l ·))
    (outText out)

def run (ctx : Context) : CheckM Unit := do
  let a := `MitosGateTest.Suite.A
  let b := `MitosGateTest.Suite.B
  expectEq "a file whose module declares its suite, naming its own module, is no problem"
    (problems [found a true (some a), found b true (some b)]) []
  expectEq "a file whose module declares no suite is a problem"
    (problems [found a true (some a), found b false none])
    [s!"{b} declares no {b}.suite : MitosGateTest.Suite, so lake test cannot run its file"]
  expectEq "a suite that names another module is a problem"
    (problems [found a true (some b)])
    [s!"{a}.suite names the module {b}, not its own; write module := this_module%"]
  expectEq "each file with a problem is named"
    ((problems [found a false none, found b true (some a)]).length) 2
  IO.FS.withTempDir fun tmp => do
    let lib := tmp / "lib" / "MitosGateTest"
    IO.FS.createDirAll (tmp / "lib")
    let cp ← Workspace.runProc "cp" #["-as", (← buildDir).toString, lib.toString]
    let rm ← Workspace.runProc "rm" #["-r", (lib / "Suite").toString]
    expect "the scratch folder links the build's modules, other than its suites"
      (cp.exitCode == 0 && rm.exitCode == 0) s!"{outText cp}; {outText rm}"
    for (m, text) in modules do
      let src := modToFilePath (tmp / "src") m "lean"
      let olean := modToFilePath (tmp / "lib") m "olean"
      for p in [src, olean] do
        if let some d := p.parent then IO.FS.createDirAll d
      IO.FS.writeFile src text
      let out ← Workspace.runProc "lean" #["-R", (tmp / "src").toString, "-o", olean.toString, src.toString]
        (some ctx.root) (env := #[("LEAN_PATH", some (← leanPath tmp))]) (timeoutMs := some 600000)
      expect s!"the planted module {m} compiles" (out.exitCode == 0) (outText out)
    let good ← driveIn tmp "good" ["Good"] #[]
    expect "a suite file whose module declares its suite is loaded and runs, and calls the gate's code"
      (good.exitCode == 0 && Workspace.has good.stdout "ok   planted" &&
        Workspace.has good.stdout "mitos-test: 1 suites, 0 failed")
      (outText good)
    let bad ← driveIn tmp "bad" ["Good", "Missing", "WrongType", "Other", "Imp"] #["--list"]
    expect "each bad file is one problem, and the good file none"
      (((bad.stderr.splitOn "\n").filter (Workspace.has · ".suite")).length == 4)
      (outText bad)
    expectStops "a suite file whose module declares no suite stops the driver" bad
      ["MitosGateTest.Suite.Missing.suite", "declares no"]
    expectStops "a suite whose type is not MitosGateTest.Suite stops the driver" bad
      ["MitosGateTest.Suite.WrongType.suite", "declares no"]
    expectStops "a suite that names another module stops the driver" bad
      ["MitosGateTest.Suite.Other.suite", "names the module"]
    expectStops "a suite that another module declares stops the driver" bad
      ["MitosGateTest.Suite.Imp.suite", "declares no"]
    expectStops "a folder with no suite file stops the driver" (← driveIn tmp "empty" [] #[])
      ["holds no suite file"]

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Discover
