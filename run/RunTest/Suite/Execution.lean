module

import MitosRun.Cli

/-!
Scheduling across gate calls. The pure bounds and flattening theorems live in Execution.
These checks exercise command-line limits and actual task overlap, order and failure cleanup.
-/

namespace RunTest.Suite.Execution

open MitosRun

private def jobsFor (extra : List String) : Option Nat :=
  (MitosRun.parseArgs (["graph", "--repos", "r", "--out", "o"] ++ extra)).toOption.map (·.jobs)

/-- Require the second group to run while the first is waiting. Bound the wait so an
accidentally sequential implementation fails the test instead of hanging the suite. -/
private def overlap : IO Bool := do
  let started ← IO.Promise.new (α := Unit)
  let got ← runGroups ["first", "second"] fun i label => do
    if i == 0 then
      for _ in [0:500] do
        if ← started.isResolved then break
        IO.sleep 10
      unless ← started.isResolved do return "no overlap"
    else
      started.resolve ()
    return s!"{i}:{label}"
  return got == ["0:first", "1:second"]

private def drained : IO Bool := do
  let done ← IO.Promise.new (α := Unit)
  try
    let _ ← runGroups [0, 1] fun i _ => do
      if i == 0 then throw (IO.userError "first failed")
      IO.sleep 50
      done.resolve ()
    return false
  catch e =>
    return (← done.isResolved) && e.toString == "first failed"

public def checks : IO (List (String × Bool)) := do
  let sizes := fun jobs n => (jobGroups jobs (List.range n)).map List.length
  return [
    ("graph defaults to four jobs", jobsFor [] == some 4),
    ("graph accepts each supported job count",
      [1, 2, 3, 4].all fun n => jobsFor ["--jobs", toString n] == some n),
    ("graph rejects malformed, out-of-range and duplicate job counts",
      ["0", "5", "-1", "2.5", "", "two"].all (fun v => (jobsFor ["--jobs", v]).isNone) &&
      (jobsFor ["--jobs", "2", "--jobs", "1"]).isNone),
    ("small and empty inputs avoid extra calls",
      sizes 4 0 == [] && sizes 4 1 == [1] && sizes 4 95 == [95] && sizes 4 96 == [48,48]),
    ("balanced groups respect the job limit and preserve the tail",
      sizes 4 193 == [49,48,48,48] && sizes 2 193 == [97,96] && sizes 1 193 == [193]),
    ("groups overlap and return in input order", ← overlap),
    ("a failed gate waits for its sibling before returning", ← drained)]

end RunTest.Suite.Execution
