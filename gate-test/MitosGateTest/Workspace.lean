import MitosGate.Util

/-!
The operating-system side of the suites: the gate binary that `lake test` built, child processes,
and Git in a scratch repository. A suite that writes files does so under `IO.FS.withTempDir`, which
removes the directory when the suite's block ends, also when it throws.
-/

namespace MitosGateTest.Workspace

/-- The gate binary. `lake test` builds it before the driver (`needs = ["mitos-gate"]` on the
`mitos-test` executable in `lakefile.toml`), and the driver runs from the repository root. -/
def gateBin (root : System.FilePath) : System.FilePath :=
  root / ".lake" / "build" / "bin" / "mitos-gate"

/-- Run `cmd` with no stdin and the given environment changes, and return its exit code and
output. -/
def runProc (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output := do
  MitosGate.flushParentStdoutBeforeChild
  IO.Process.output { cmd, args, cwd, env }

/-- Run the gate binary of `root`. -/
def runGate (root : System.FilePath) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  runProc (gateBin root).toString args cwd env

/-- Run Git in `dir` with a fixed identity, no signing and no hooks, and fail on a non-zero exit. -/
def git (dir : System.FilePath) (args : Array String) : IO String := do
  let out ← runProc "git" (#["-C", dir.toString, "-c", "user.name=mitos-test",
    "-c", "user.email=mitos-test@example.invalid", "-c", "commit.gpgsign=false",
    "-c", "core.hooksPath=/dev/null", "-c", "init.defaultBranch=main"] ++ args)
  unless out.exitCode == 0 do
    throw <| IO.userError s!"git {args.toList.headD ""} failed (exit {out.exitCode}): {out.stderr}"
  return MitosGate.trim out.stdout

/-- Write `text` to `root / rel`, creating its directory. -/
def writeFile (root : System.FilePath) (rel : String) (text : String) : IO Unit := do
  let p := root / rel
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p text

end MitosGateTest.Workspace
