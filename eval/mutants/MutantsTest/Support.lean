module

public import MitosGateTest.Suite
public import Mutants

@[expose] public section

/-!
What the suites of `lake --dir eval/mutants test` share. A suite's checks are those of
`MitosGateTest.Suite`: they record results and print nothing.
-/

namespace MutantsTest

open MitosGateTest
open System (FilePath)

/-- Cleared for every program the suite starts, which the script started from a shell. `lake test`
sets both for its driver, and Lean puts `LEAN_PATH` ahead of the search path that `mitos-mutants`
builds, so the checkout's built modules would come before the copy's. -/
def env : Array (String × Option String) := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]

structure Ran where
  code : UInt32
  out  : String
  err  : String

def exec (cmd : String) (args : Array String) (cwd : FilePath)
    (extra : Array (String × Option String) := #[]) : IO Ran := do
  let o ← IO.Process.output { cmd, args, cwd, env := env ++ extra }
  return { code := o.exitCode, out := o.stdout, err := o.stderr }

/-- `expect`, then stop the suite when the check failed, because what follows needs it to hold. -/
def check (name : String) (ok : Bool) (why : String := "") : CheckM Unit := do
  expect name ok why
  unless ok do throw <| IO.userError s!"the suite stops at the failed check {name}"

def has (text pat : String) : Bool := (text.splitOn pat).length > 1

def lines (s : String) : List String := s.splitOn "\n"

/-- A program that `eval/mutants/lakefile.toml` builds before the test driver, from the driver's own
folder. -/
def program (name : String) : IO FilePath := do
  let some bin := (← IO.appPath).parent | throw <| IO.userError "no folder for the test binary"
  let exe := bin / name
  unless ← exe.pathExists do throw <| IO.userError s!"no {exe}: build eval/mutants first"
  return exe

end MutantsTest
