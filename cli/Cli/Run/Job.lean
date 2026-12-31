module

public import Cli.Run.Verdict
public import Lean.Data.Json

public section

/-!
# What is known of a run, on disk

All of it is in a folder under `.git`:

- `job`: the tree of the files, the variables, the folder that they are in, what was asked, and the commands that are to run
- `<n>.start` and `<n>.end`: when command `n` started, and how it ended
- `<n>.log`: all that it printed
- `<n>.wrote`: the files that somebody wrote while it ran
- `pid`: the process that runs it, or waits for its turn
- `stopped`: the files changed, so the rest was not run
- `told`: somebody has read the result
-/

namespace Cli
open System (FilePath)

structure Job extends Folder where
  dir : FilePath
  /-- Where the commands run: the user's folder, or a copy with other files. -/
  at_ : String

def read? (f : FilePath) : IO (Option String) := do
  try return some (← IO.FS.readFile f) catch _ => return none

/-- Nobody ever sees half of a file. -/
def put (f : FilePath) (text : String) : IO Unit := do
  let tmp := f.toString ++ s!".{← IO.Process.getPID}"
  IO.FS.writeFile tmp text
  IO.FS.rename tmp f

def runsDir (root : String) : IO FilePath := do
  return (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-run"] root).trimAscii.copy

private def endOf (dir : FilePath) (i : Nat) : FilePath := dir / s!"{i}.end"

/-- The run in a folder, as far as it is by now. -/
def Job.load (dir : FilePath) : IO (Option Job) := do
  let some text ← read? (dir / "job") | return none
  let strings (j : Lean.Json) := (Lean.fromJson? j : Except String (List String)).toOption
  let some (.arr #[.str tree, .str env, .str at_, asked, todo]) := (Lean.Json.parse text).toOption | return none
  let (some asked, some todo) := (strings asked, strings todo) | return none
  -- Before the ends: the worker writes the last end first, and then that it stopped.
  let stopped ← (dir / "stopped").pathExists
  let mut ends := #[]
  for i in [0:todo.length] do
    let some e := (← read? (endOf dir i)).bind Ended.parse | break
    ends := ends.push e
  return some { dir, tree, env, at_, asked, todo, ends := ends.toList, stopped }

/-- Write a new one. What an older one left in the folder is not about it. -/
def Job.save (j : Job) : IO Unit := do
  if ← j.dir.pathExists then IO.FS.removeDirAll j.dir
  IO.FS.createDirAll j.dir
  put (j.dir / "job") (Lean.Json.arr #[j.tree, j.env, j.at_, Lean.toJson j.asked, Lean.toJson j.todo]).compress

def Job.record (j : Job) (e : Ended) : IO Unit := put (endOf j.dir j.ends.length) e.text
def Job.log (j : Job) (i : Nat) : FilePath := j.dir / s!"{i}.log"

/-- Whether nothing of it is left to run. -/
def Job.over (j : Job) : Bool := j.stopped || j.ends.length == j.todo.length

def lockOf (runs : FilePath) : IO IO.FS.Handle := IO.FS.Handle.mk (runs / "lock") .append

end Cli
