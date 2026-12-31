module

public import Cli.Around
public import Cli.Look
public import Cli.Passed
public import Cli.Run.Job

public section

/-!
# The process that runs the checks of a job, one at a time
-/

namespace Cli
open System (FilePath)

/-- The process that runs the checks of one job. It holds the lock as long as it lives, so there is one at a time. -/
def work (root : String) (dir : String) : IO UInt32 := do
  let runs ← runsDir root
  let lock ← lockOf runs
  lock.lock
  -- Lean closes a file after its last use, and that frees the lock. So the last use has to come at the end.
  try steps finally lock.unlock
where
  -- A file that goes away in the middle of a look is an edit. Nothing has the empty name.
  look (at_ : String) : IO Look := try lookAt at_ catch _ => return ⟨"", []⟩
  steps : IO UInt32 := do
    let some first ← Job.load dir | return 1
    -- The commands get the variables of this process.
    let env ← try envName first.at_ first.asked catch _ => pure ""
    for _ in [0:first.todo.length + 1] do
      let some j ← Job.load dir | return 1
      if j.over then return 0
      let first ← look j.at_
      match j.next first.name env with
      | .nothing => return 0
      | .stop => put (j.dir / "stopped") ""
      | .run c =>
        let i := j.ends.length
        let start ← IO.monoMsNow
        put (j.dir / s!"{i}.start") s!"{start}"
        -- In `lake build | tail` the shell only takes the end of `tail`, if nobody says `pipefail`.
        let child ← IO.Process.spawn { cmd := "bash", args := #["-c", "exec >\"$0\" 2>&1; exec bash -o pipefail -c \"$1\"", (j.log i).toString, c], cwd := some j.at_, stdin := .null }
        let code ← child.wait
        let time := ((← IO.monoMsNow) - start + 500) / 1000
        let last ← look j.at_
        let e := j.ended code.toNat time first last
        unless e.same do put (j.dir / s!"{i}.wrote") ("\n".intercalate (first.wrote last))
        changePasses root (j.pass · c e)
        j.record e
    return 0

/-- The process of a job, if it lives. A number that another program has by now is not taken for it. -/
def runner (dir : FilePath) : IO (Option String) := do
  let some pid ← read? (dir / "pid") | return none
  let ps ← IO.Process.output { cmd := "ps", args := #["-ww", "-o", "command=", "-p", pid] }
  return if (ps.stdout.splitOn s!"run-worker {dir}").length > 1 then some pid else none

def Job.launch (root : String) (j : Job) : IO Unit := do
  let child ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := #["run-worker", j.dir.toString], cwd := some root, stdin := .null, stdout := .null, stderr := .null, setsid := true }
  put (j.dir / "pid") s!"{child.pid}"

/-- Stop the runs that `which` picks, with all that they started, and say how many there were. -/
def stopRuns (root : String) (which : Job → IO Bool := fun _ => return true) : IO Nat := do
  let runs ← runsDir root
  unless ← runs.pathExists do return 0
  let mut found := #[]
  for e in ← runs.readDir do
    let some pid ← runner e.path | continue
    let some j ← Job.load e.path | continue
    if ← which j then found := found.push (pid, e.path)
  if found.isEmpty then return 0
  -- All with one signal. If they ended one after the other, the next in line would start.
  discard <| IO.Process.output { cmd := "kill", args := #["-TERM", "--"] ++ found.map (s!"-{·.1}") }
  for (pid, dir) in found do
    for _ in [0:50] do
      if (← runner dir).isNone then break
      IO.sleep 100
    if (← runner dir).isSome then throw (.userError s!"the run {pid} does not stop")
  return found.size

end Cli
