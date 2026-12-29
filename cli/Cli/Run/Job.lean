module

public import Cli.Repo
public import Lean.Data.Json

public section

/-!
# What is known of a run, on disk

All of it is in a folder under `.git`:

- `job`: the tree of the files, the folder that they are in, then each command
- `<n>.start` and `<n>.end`: when command `n` started, and how it ended
- `<n>.log`: all that it printed
- `pid`: the process that runs it, or waits for its turn
- `stopped`: the files changed, so the rest was not run
- `told`: somebody has read the result
-/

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
  /-- Where the commands run: the user's folder, or a copy with other files. -/
  at_ : String
  commands : List String

def read? (f : FilePath) : IO (Option String) := do
  try return some (← IO.FS.readFile f) catch _ => return none

/-- Nobody ever sees half of a file. -/
def put (f : FilePath) (text : String) : IO Unit := do
  let tmp := f.toString ++ s!".{← IO.Process.getPID}"
  IO.FS.writeFile tmp text
  IO.FS.rename tmp f

def runsDir (root : String) : IO FilePath := do
  return (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-run"] root).trimAscii.copy

def Job.load (dir : FilePath) : IO (Option Job) := do
  let some text ← read? (dir / "job") | return none
  let some (.arr all) := (Lean.Json.parse text).toOption | return none
  match all.toList.filterMap (·.getStr?.toOption) with
  | tree :: at_ :: commands => return some ⟨dir, tree, at_, commands⟩
  | _ => return none

def Job.save (j : Job) : IO Unit := do
  IO.FS.createDirAll j.dir
  put (j.dir / "job") (Lean.Json.arr ((j.tree :: j.at_ :: j.commands).map Lean.Json.str).toArray).compress

def Job.ended (j : Job) (i : Nat) : IO (Option Ended) := return (← read? (j.dir / s!"{i}.end")).bind Ended.parse
def Job.log (j : Job) (i : Nat) : FilePath := j.dir / s!"{i}.log"

/-- Whether nothing of it is left to run. -/
def Job.over (j : Job) : IO Bool := do
  if ← (j.dir / "stopped").pathExists then return true
  (List.range j.commands.length).allM fun i => return (← j.ended i).isSome

def lockOf (runs : FilePath) : IO IO.FS.Handle := IO.FS.Handle.mk (runs / "lock") .append

end Cli
