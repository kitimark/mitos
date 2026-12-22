module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate lock --check-header` accepts exactly a `statements.lock` that starts with
`MitosGate.Lock.header`, `lock --check` fails on a changed header, and a run given both
`--check-header` and `--check` is a usage error that writes nothing. The header cases run on copies
of the repository's lock in scratch directories. The two `lock --check` cases also copy
`core/Mitos/Core/` and the manifests, link `core/.lake/packages` and `core/.lake/build`, and read the spec's compiled
modules from the `LEAN_PATH` that `lake test` gives the driver, so nothing under the repository is
written.
-/

namespace MitosGateTest.Suite.LockHeader

open System (FilePath)

/-- How long one gate run may take. A `lock --check` takes about ten seconds. -/
def gateTimeoutMs : Nat := 600000

def gate (root dir : FilePath) (args : Array String) : IO IO.Process.Output :=
  Workspace.runGate root args (some dir) (timeoutMs := some gateTimeoutMs)

def matchLine : String := "header matches MitosGate.Lock.header"
def differLine : String := "header does not match MitosGate.Lock.header"

/-- `lock --check-header` in `dir` exits `code` and prints the line that goes with it. -/
def expectHeader (root : FilePath) (name : String) (code : UInt32) (dir : FilePath) :
    CheckM Unit := do
  let out ← gate root dir #["lock", "--check-header"]
  let text := out.stdout ++ out.stderr
  let pat := if code == 0 then matchLine else differLine
  expect name (out.exitCode == code && Workspace.has text pat)
    s!"exit {out.exitCode}, want {code} and {repr pat}; output: {text}"

/-- The lock text with line `n` (from 1) replaced, as `sed 'ns/.*/…/'` does. -/
def replaceLine (lock : String) (n : Nat) (line : String) : String :=
  "\n".intercalate ((lock.splitOn "\n").set (n - 1) line)

/-- A run given both checks exits 2, writes nothing to the lock it was given and says it wrote
nothing. The lock is the repository's with a sentinel line added, so a rewrite would change it. -/
def checkOnly (root : FilePath) (name : String) (dir : FilePath) (args : Array String) :
    CheckM Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "statements.lock") ((← IO.FS.readFile (root / "statements.lock")) ++ "\n# sentinel\n")
  let before ← IO.FS.readBinFile (dir / "statements.lock")
  let out ← gate root dir args
  let after ← IO.FS.readBinFile (dir / "statements.lock")
  let text := out.stdout ++ out.stderr
  expect name (out.exitCode == 2 && before == after && !Workspace.has text "wrote statements.lock")
    s!"exit {out.exitCode}, lock unchanged: {before == after}; output: {text}"

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let lock ← IO.FS.readFile (root / "statements.lock")
  IO.FS.withTempDir fun tmp => do
    let put (d : String) (text : String) : IO Unit := Workspace.writeFile tmp s!"{d}/statements.lock" text
    put "good" lock
    put "line1" (replaceLine lock 1 "# edited by hand")
    put "line2" (replaceLine lock 2 "# edited by hand")
    put "line3" (replaceLine lock 3 "# edited by hand")
    put "drop" ("\n".intercalate ((lock.splitOn "\n").drop 3))
    put "empty" ""
    put "nonl" ("\n".intercalate ((lock.splitOn "\n").take 3))
    for d in ["good", "line1"] do
      IO.FS.createDirAll (tmp / d / "core" / "Mitos")
      Workspace.runOk "cp" #["-R", (root / "core/Mitos/Core").toString, (tmp / d / "core/Mitos/Core").toString]
      for rel in ["lake-manifest.json", "core/lake-manifest.json"] ++ Workspace.dependentManifests do
        MitosGate.copyFile (root / rel) (tmp / d / rel)
      IO.FS.createDirAll (tmp / d / "core" / ".lake")
      Workspace.runOk "ln" #["-s", (root / "core/.lake/packages").toString, (tmp / d / "core/.lake/packages").toString]
      Workspace.linkCoreBuild root (tmp / d)

    expectHeader root "the repository header matches" 0 root
    expectHeader root "a copy of the header matches" 0 (tmp / "good")
    expectHeader root "a changed first line fails" 1 (tmp / "line1")
    expectHeader root "a changed second line fails" 1 (tmp / "line2")
    expectHeader root "a changed format line fails" 1 (tmp / "line3")
    expectHeader root "a file with the header removed fails" 1 (tmp / "drop")
    expectHeader root "an empty file fails" 1 (tmp / "empty")
    expectHeader root "the header with no newline after the format line fails" 1 (tmp / "nonl")

    let out ← gate root (tmp / "good") #["lock", "--check"]
    let text := out.stdout ++ out.stderr
    expect "lock --check accepts a copy"
      (out.exitCode == 0 && Workspace.has text "statements.lock up to date" &&
        !Workspace.has text "uncaught exception")
      s!"exit {out.exitCode}; output: {text}"

    let out ← gate root (tmp / "line1") #["lock", "--check"]
    let text := out.stdout ++ out.stderr
    expect "lock --check fails when the first line changed"
      (out.exitCode == 1 && Workspace.has text differLine &&
        Workspace.has text "statements.lock is out of date" && !Workspace.has text "uncaught exception")
      s!"exit {out.exitCode}; output: {text}"

    checkOnly root "lock --check-header --check does not write" (tmp / "both")
      #["lock", "--check-header", "--check"]
    checkOnly root "lock --check --check-header does not write" (tmp / "swap")
      #["lock", "--check", "--check-header"]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockHeader
