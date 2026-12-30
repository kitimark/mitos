module

public import Cli.Around
public import Cli.Look
public import Cli.Run.Worker
public import Cli.Run.Errors

public section

/-!
# Watch a run, and say each result once
-/

namespace Cli

private def time (s : Nat) : String := if s < 60 then s!"{s} s" else s!"{s / 60} min {s % 60} s"

private def Job.show (j : Job) (root : String) (i : Nat) (c : String) (e : Ended) : IO Unit := do
  let log := (((j.log i).toString.dropPrefix? (root ++ "/")).map (·.copy)).getD (j.log i).toString
  let wrote := lines ((← read? (j.dir / s!"{i}.wrote")).getD "")
  let which := if wrote.isEmpty then "Files changed" else s!"Somebody wrote {", ".intercalate (wrote.take 3)}{if wrote.length > 3 then s!" and {wrote.length - 3} more" else ""}"
  if e.good then IO.println s!"[passed] {c}  ({time e.seconds})"
  else if e.code == 0 then
    IO.println s!"[does not count] {c}  ({time e.seconds})\n    It passed, but not on these files alone. {which} while it ran, and that counts also if all is as before."
  else
    IO.println s!"[FAILED] {c}  (exit {e.code}, {time e.seconds})"
    for l in firstErrors ((← read? (j.log i)).getD "") do IO.println s!"    {l}"
    unless e.same do IO.println s!"    {which} while it ran, so this can be about other files."
    IO.println s!"    whole log: {log}"

/-- Watch a job until it ends or until `wait` milliseconds are over, and say each result once. -/
private def Job.watch (root : String) (first : Job) (wait : Nat) : IO Job := do
  let begun ← IO.monoMsNow
  let mut j := first
  let mut told := 0
  let mut looks := 0
  let mut again := false
  for _ in [0:wait / 200 + 100000000] do
    let some now ← Job.load first.dir | throw (.userError s!"the folder of the run is gone: {first.dir}")
    j := now
    for (c, e) in (j.todo.zip j.ends).drop told do
      j.show root told c e
      told := told + 1
    if j.over || (← IO.monoMsNow) - begun ≥ wait then break
    looks := looks + 1
    -- The job is not done and nobody works on it: its process was killed, for example with the machine.
    if looks % 5 == 0 && (← runner j.dir).isNone && !((← Job.load j.dir).any (·.over)) then
      if again then throw (.userError s!"the process that runs the checks ends too early. Its folder is {j.dir}")
      again := true
      j.launch root
    IO.sleep 200
  let rest := j.todo.drop told
  if j.over then
    for c in rest do IO.println s!"[not run] {c}"
    if !rest.isEmpty then IO.println "    The files changed since this run began. `mitos run` starts a new one."
    put (j.dir / "told") ""
  else
    for (c, i) in rest.zipIdx told do
      match (← read? (j.dir / s!"{i}.start")).bind (·.toNat?) with
      | some s => IO.println s!"[running] {c}  ({time (((← IO.monoMsNow) - s) / 1000)} so far)"
      | none => IO.println s!"[waiting] {c}"
    IO.println "NOT DONE. It goes on by itself: give the same command again to wait for it. `mitos run --stop` ends it."
  return j

/-- Run the commands that did not pass on these exact files yet, or go on watching a run of the same ones. -/
def runChecks (root : String) (commands : List String) (wait : Nat) (at_ : String := root) : IO Verdict := do
  let runs ← runsDir root
  -- A look that is not possible is an error here, where somebody reads it, and never a pass in the worker.
  let tree := (← lookAt at_).name
  let env ← envName at_ commands
  let dir := runs / s!"{hash (tree, env, at_, commands)}"
  if ← (dir / "told").pathExists then IO.FS.removeDirAll dir
  let j ← match (← Job.load dir).filter fun j => j.tree == tree && j.env == env && j.asked == commands && j.at_ == at_ with
    | some j => pure j
    | none =>
      let j : Job := { Folder.new (← passesOf root) tree env commands with dir, at_ }
      j.save
      pure j
  for c in commands do unless j.todo.contains c do IO.println s!"[passed] {c}  (before, on these files, apart from what Git ignores)"
  -- A run on files that are not there any more tells nothing.
  if (← stopRuns root fun o => return o.tree != (← try (·.1) <$> nameOf o.at_ catch _ => pure "")) > 0 then
    IO.println "Stopped an earlier run, because the files changed since it began."
  unless j.over do if (← runner dir).isNone then j.launch root
  -- The logs of a few runs are enough.
  let mut others := #[]
  for e in ← runs.readDir do
    if e.path != dir && (← (e.path / "told").pathExists) then others := others.push (e.path, (← (e.path / "told").metadata).modified)
  for (p, _) in (others.qsort fun a b => compare a.2 b.2 == .gt).toList.drop 4 do IO.FS.removeDirAll p
  return (← j.watch root wait).verdict tree env commands

end Cli
