module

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
  if e.good then IO.println s!"[passed] {c}  ({time e.seconds})"
  else if e.code == 0 then
    IO.println s!"[does not count] {c}  ({time e.seconds})\n    It passed, but files changed while it ran."
  else
    IO.println s!"[FAILED] {c}  (exit {e.code}, {time e.seconds})"
    for l in firstErrors ((← read? (j.log i)).getD "") do IO.println s!"    {l}"
    IO.println s!"    whole log: {log}"

/-- What the caller gets to know. -/
inductive Verdict where
  | passed | failed | unknown
  deriving BEq

/-- Watch a job until it ends or until `wait` milliseconds are over, and say each result once. -/
private def Job.watch (root : String) (j : Job) (wait : Nat) : IO Verdict := do
  let begun ← IO.monoMsNow
  let mut ends : Array Ended := #[]
  let mut looks := 0
  let mut again := false
  let mut over := false
  for _ in [0:wait / 200 + 100000000] do
    while ends.size < j.commands.length do
      let some e ← j.ended ends.size | break
      j.show root ends.size (j.commands.getD ends.size "") e
      ends := ends.push e
    if ends.size == j.commands.length then over := true; break
    if ← (j.dir / "stopped").pathExists then
      -- The last result can be written between the two looks.
      if (← j.ended ends.size).isSome then continue
      over := true; break
    if (← IO.monoMsNow) - begun ≥ wait then break
    looks := looks + 1
    -- The job is not done and nobody works on it: its process was killed, for example with the machine.
    if looks % 5 == 0 && (← runner j.dir).isNone && !(← j.over) then
      if again then throw (.userError s!"the process that runs the checks ends too early. Its folder is {j.dir}")
      again := true
      j.launch root
    IO.sleep 200
  let failed := ends.any (·.code != 0)
  let rest := j.commands.drop ends.size
  if over then
    for c in rest do IO.println s!"[not run] {c}"
    if !rest.isEmpty then IO.println "    The files changed since this run began. `mitos run` starts a new one."
    put (j.dir / "told") ""
    return if failed then .failed else if rest.isEmpty && ends.all (·.good) then .passed else .unknown
  for (c, i) in rest.zipIdx ends.size do
    match (← read? (j.dir / s!"{i}.start")).bind (·.toNat?) with
    | some s => IO.println s!"[running] {c}  ({time (((← IO.monoMsNow) - s) / 1000)} so far)"
    | none => IO.println s!"[waiting] {c}"
  IO.println "NOT DONE. It goes on by itself: give the same command again to wait for it. `mitos run --stop` ends it."
  return if failed then .failed else .unknown

/-- Run the commands that did not pass on these exact files yet, or go on watching a run of the same ones. -/
def runChecks (root : String) (commands : List String) (wait : Nat) (at_ : String := root) : IO Verdict := do
  let runs ← runsDir root
  let tree ← treeOf at_
  let dir := runs / s!"{hash (tree, at_, commands)}"
  if ← (dir / "told").pathExists then IO.FS.removeDirAll dir
  let j ← match ← Job.load dir with
    | some j => pure j
    | none =>
      let old ← passed root tree
      let j : Job := ⟨dir, tree, at_, commands.filter (!old.contains ·)⟩
      j.save
      pure j
  for c in commands do unless j.commands.contains c do IO.println s!"[passed] {c}  (before, on these files, apart from what Git ignores)"
  -- A run on files that are not there any more tells nothing.
  if (← stopRuns root fun o => return o.tree != (← try treeOf o.at_ catch _ => pure "")) > 0 then
    IO.println "Stopped an earlier run, because the files changed since it began."
  unless ← j.over do if (← runner dir).isNone then j.launch root
  -- The logs of a few runs are enough.
  let mut others := #[]
  for e in ← runs.readDir do
    if e.path != dir && (← (e.path / "told").pathExists) then others := others.push (e.path, (← (e.path / "told").metadata).modified)
  for (p, _) in (others.qsort fun a b => compare a.2 b.2 == .gt).toList.drop 4 do IO.FS.removeDirAll p
  j.watch root wait

end Cli
