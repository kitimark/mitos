module

public import Cli.Passed
public import Lean.Data.Json

public section

/-!
# Running checks, with a short result

Another process runs the checks, one at a time, and this one only watches it. So nothing is lost when the caller is cut
off, and the next call goes on watching the same run. All that is known of a run is in its folder under `.git`:

- `job`: the tree of the files, then one line for each command
- `<n>.start` and `<n>.end`: when command `n` started, and how it ended
- `<n>.log`: all that it printed
- `stopped`: the files changed, so the rest was not run
- `told`: somebody has read the result
-/

set_option autoImplicit false

namespace Cli
open System (FilePath)

/-- How a check ended. A pass counts only if the files were the same before and after it. -/
structure Ended where
  code : Nat
  seconds : Nat
  same : Bool
  deriving BEq, Repr

def Ended.good (e : Ended) : Bool := e.code == 0 && e.same

def Ended.text (e : Ended) : String := s!"{e.code} {e.seconds} {e.same}"

/-- Anything that cannot be read is no result, and never a pass. -/
def Ended.parse (s : String) : Option Ended :=
  match s.trimAscii.copy.splitOn " " with
  | [c, t, "true"] => return ⟨← c.toNat?, ← t.toNat?, true⟩
  | [c, t, "false"] => return ⟨← c.toNat?, ← t.toNat?, false⟩
  | _ => none

#guard Ended.parse (Ended.text ⟨7, 3, true⟩) == some ⟨7, 3, true⟩
#guard Ended.parse "" == none
#guard Ended.parse "0 3" == none

structure Job where
  dir : FilePath
  tree : String
  commands : List String

private def read? (f : FilePath) : IO (Option String) := do
  try return some (← IO.FS.readFile f) catch _ => return none

/-- Nobody ever sees half of a file. -/
private def put (f : FilePath) (text : String) : IO Unit := do
  let tmp := f.toString ++ s!".{← IO.Process.getPID}"
  IO.FS.writeFile tmp text
  IO.FS.rename tmp f

private def runsDir (root : String) : IO FilePath := do
  return (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-run"] root).trimAscii.copy

private def Job.load (dir : FilePath) : IO (Option Job) := do
  let some text ← read? (dir / "job") | return none
  let some (.arr all) := (Lean.Json.parse text).toOption | return none
  match all.toList.filterMap (·.getStr?.toOption) with
  | tree :: commands => return some ⟨dir, tree, commands⟩
  | [] => return none

private def Job.save (j : Job) : IO Unit := do
  IO.FS.createDirAll j.dir
  put (j.dir / "job") (Lean.Json.arr ((j.tree :: j.commands).map Lean.Json.str).toArray).compress

private def Job.ended (j : Job) (i : Nat) : IO (Option Ended) := return (← read? (j.dir / s!"{i}.end")).bind Ended.parse
private def Job.log (j : Job) (i : Nat) : FilePath := j.dir / s!"{i}.log"

private def lockOf (runs : FilePath) : IO IO.FS.Handle := IO.FS.Handle.mk (runs / "lock") .append

/-- The process that runs the checks of one job. It holds the lock as long as it lives, so there is one at a time. -/
def work (root : String) (dir : String) : IO UInt32 := do
  let runs ← runsDir root
  let lock ← lockOf runs
  lock.lock
  -- Lean closes a file after its last use, and that frees the lock. So the last use has to come at the end.
  try steps runs finally lock.unlock
where
  steps (runs : FilePath) : IO UInt32 := do
    let some j ← Job.load dir | return 1
    put (runs / "holder") s!"{← IO.Process.getPID}\n{dir}"
    for (c, i) in j.commands.zipIdx do
      if (← j.ended i).isSome then continue
      if (← treeOf root) != j.tree then
        put (j.dir / "stopped") ""
        return 0
      let start ← IO.monoMsNow
      put (j.dir / s!"{i}.start") s!"{start}"
      let child ← IO.Process.spawn { cmd := "bash", args := #["-c", "exec >\"$0\" 2>&1; exec bash -c \"$1\"", (j.log i).toString, c], cwd := some root, stdin := .null }
      let code ← child.wait
      let same := (← treeOf root) == j.tree
      if code == 0 && same then keepPass root j.tree c
      put (j.dir / s!"{i}.end") (Ended.text ⟨code.toNat, ((← IO.monoMsNow) - start + 500) / 1000, same⟩)
    return 0

/-- The runner that holds the lock, if one does. A number that another program has by now is not taken for it. -/
private def holder (runs : FilePath) : IO (Option (String × FilePath)) := do
  let some text ← read? (runs / "holder") | return none
  let [pid, dir] := lines text | return none
  let ps ← IO.Process.output { cmd := "ps", args := #["-o", "command=", "-p", pid] }
  return if (ps.stdout.splitOn "run-worker").length > 1 then some (pid, dir) else none

/-- Stop the runner and what it started. -/
def stopRun (root : String) : IO Bool := do
  let runs ← runsDir root
  let some (pid, _) ← holder runs | return false
  discard <| IO.Process.output { cmd := "kill", args := #["-TERM", "--", s!"-{pid}"] }
  let lock ← lockOf runs
  for _ in [0:50] do
    if ← lock.tryLock then lock.unlock; return true
    IO.sleep 100
  throw (.userError s!"the run {pid} does not stop")

private def Job.launch (root : String) (j : Job) : IO Unit := do
  discard <| IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := #["run-worker", j.dir.toString], cwd := some root, stdin := .null, stdout := .null, stderr := .null, setsid := true }

/-! ### The short result -/

private def plain (s : String) : String := Id.run do
  let mut out := ""
  let mut inside := false
  for c in s.toList do
    if c == '\x1b' then inside := true
    else if inside then inside := !c.isAlpha
    else out := out.push c
  return out

private def marks (l : String) : Bool :=
  let has (p : String) := (l.splitOn p).length > 1
  let t := l.trimAscii.copy
  has "error:" || has "error[" || has "Error:" || has "panic:" || has "PANIC" || has "fatal:" || t.startsWith "FAIL" || t.startsWith "--- FAIL" || t.startsWith "Traceback"

/-- What a build tool says after the errors themselves. -/
private def echoes (l : String) : Bool :=
  ["error: build failed", "error: Lean exited", "error: some build steps failed", "error: recipe for target"].any (l.trimAscii.copy.startsWith ·)

/-- What went well, and what only a program reads. -/
private def noise (l : String) : Bool := ["trace:", "ok ", "✔", "::group::", "::endgroup::"].any (l.startsWith ·)

/-- The first errors of a log with the lines below them. If none is found, its last lines, because those are something. -/
def firstErrors (log : String) (room : Nat := 12) : List String := Id.run do
  let all := ((log.splitOn "\n").map plain).filter fun l => !l.trimAscii.isEmpty && !noise l
  let hits := all.filter marks
  let real := hits.filter (!echoes ·)
  let short (l : String) := if l.length > 200 then (l.take 200).copy ++ " …" else l
  if hits.isEmpty then
    return if all.isEmpty then ["it printed nothing"] else "no line looks like an error; the last ones are:" :: (all.drop (all.length - (room - 2))).map short
  if real.isEmpty then return (all.drop (all.length - room)).map short
  let mut out := #[]
  let mut shown := 0
  let mut below := 0
  for l in all do
    if out.size ≥ room then break
    if marks l && !echoes l then
      out := out.push (short l); shown := shown + 1; below := 4
    else if below > 0 && !echoes l then
      out := out.push (short l); below := below - 1
  return out.toList ++ if real.length > shown then [s!"… and {real.length - shown} more"] else []

#guard firstErrors "✔ a\nerror: x.lean:1:2: bad\n  got 1\ntrace: long\nerror: Lean exited with code 1\nerror: build failed" == ["error: x.lean:1:2: bad", "  got 1"]
#guard firstErrors "\x1b[31mFAIL\x1b[0m a" == ["FAIL a"]
#guard firstErrors "FAIL b\n  got 1\nok   c" == ["FAIL b", "  got 1"]
#guard firstErrors "" == ["it printed nothing"]
#guard firstErrors "one\ntwo" == ["no line looks like an error; the last ones are:", "one", "two"]
#guard (firstErrors ("\n".intercalate ((List.range 40).map fun i => s!"error: {i}"))).getLast? == some "… and 28 more"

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
private def Job.watch (root : String) (runs : FilePath) (j : Job) (wait : Nat) : IO Verdict := do
  let lock ← lockOf runs
  let begun ← IO.monoMsNow
  let mut ends : Array Ended := #[]
  let mut idle := 0
  let mut again := false
  let mut over := false
  for _ in [0:wait / 200 + 100000000] do
    while ends.size < j.commands.length do
      let some e ← j.ended ends.size | break
      j.show root ends.size (j.commands.getD ends.size "") e
      ends := ends.push e
      idle := 0
    if ends.size == j.commands.length then over := true; break
    if ← (j.dir / "stopped").pathExists then
      -- The last result can be written between the two looks.
      if (← j.ended ends.size).isSome then continue
      over := true; break
    if (← IO.monoMsNow) - begun ≥ wait then break
    -- Nobody holds the lock, and the job is not done: its process was killed, for example with the machine.
    if ← lock.tryLock then
      lock.unlock
      idle := idle + 1
      if idle > 15 then
        if again then throw (.userError s!"the process that runs the checks ends too early. Its folder is {j.dir}")
        again := true; idle := 0
        j.launch root
    else idle := 0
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
def runChecks (root : String) (commands : List String) (wait : Nat) : IO Verdict := do
  let runs ← runsDir root
  let tree ← treeOf root
  let dir := runs / s!"{hash (tree, commands)}"
  if ← (dir / "told").pathExists then IO.FS.removeDirAll dir
  let j ← match ← Job.load dir with
    | some j => pure j
    | none =>
      let old ← passed root
      let j : Job := ⟨dir, tree, commands.filter (!old.contains ·)⟩
      j.save
      pure j
  for c in commands do unless j.commands.contains c do IO.println s!"[passed] {c}  (before, on these files)"
  if let some (_, other) ← holder runs then
    -- A run on other files tells nothing about these.
    if other != dir then if let some o ← Job.load other then if o.tree != tree then
      if ← stopRun root then IO.println "Stopped an earlier run, because the files changed since it began."
  let lock ← lockOf runs
  -- The runner skips what has a result, so one too many does no harm.
  if (← lock.tryLock) then
    lock.unlock
    unless j.commands.isEmpty do j.launch root
  else if (← holder runs).all (·.2 != dir) then j.launch root
  -- The logs of a few runs are enough.
  let mut others := #[]
  for e in ← runs.readDir do
    if e.path != dir && (← (e.path / "told").pathExists) then others := others.push (e.path, (← (e.path / "told").metadata).modified)
  for (p, _) in (others.qsort fun a b => compare a.2 b.2 == .gt).toList.drop 4 do IO.FS.removeDirAll p
  j.watch root runs wait

end Cli
