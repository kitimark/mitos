module

public import Cli.Passed
public import Cli.Run.Held
meta import Cli.Repo

public section

/-!
# What a run does next, and what it says at its end

These functions decide, and read and write nothing. `Run.Worker` and `Run.Watch` do what they say. `Run.Truth` proves that
`PASSED` is true.
-/

namespace Cli

/-- How a check ended. A pass counts only if the files stood still from before it until after it. -/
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

/-- What the caller gets to know. -/
inductive Verdict where
  | passed | failed | unknown
  deriving BEq, DecidableEq

/-- One run, as its folder on disk has it. -/
structure Folder where
  /-- The files that it is about, as `lookAt` names them. -/
  tree : String
  /-- The variables that can matter, as `envName` names them. -/
  env : String
  /-- What the caller asked for. -/
  asked : List String
  /-- Those of them that had not passed on these files. -/
  todo : List String
  /-- How the first of them ended. -/
  ends : List Ended := []
  stopped : Bool := false

/-- `passes` is the text of the file of passes. -/
def Folder.new (passes tree env : String) (asked : List String) : Folder :=
  { tree, env, asked, todo := asked.filter fun c => !(readPasses passes).contains (tree, env, c) }

inductive Next where
  | run (command : String) | stop | nothing

/-- What the worker does, when the files are `now` and its own variables are `env`. -/
def Folder.next (f : Folder) (now env : String) : Next :=
  if f.stopped then .nothing else match f.todo[f.ends.length]? with
  | none => .nothing
  | some c => if now == f.tree && env == f.env then .run c else .stop

/-- How a command ended, with a look at the files before it and one after it. -/
def Folder.ended (f : Folder) (code seconds : Nat) (before after : Look) : Ended := ⟨code, seconds, before.name == f.tree && before.held after⟩

/-- The file of passes, after a command ended like this. -/
def Folder.pass (f : Folder) (passes command : String) (e : Ended) : String :=
  if e.good then addPass passes (f.tree, f.env, command) else passes

/-- A command that runs nothing passes in each shell, and says nothing. So nobody runs it, and with one of them the end is never `passed`. -/
def Verdict.with (v : Verdict) (nothing : List String) : Verdict := match v, nothing with
  | .passed, _ :: _ => .unknown
  | v, _ => v

/-- What the caller gets to know. A folder that is for another question says nothing. -/
def Folder.verdict (f : Folder) (tree env : String) (asked : List String) : Verdict :=
  if f.tree != tree || f.env != env || f.asked != asked then .unknown
  else if f.ends.any (·.code != 0) then .failed
  else if f.ends.length == f.todo.length && f.ends.all (·.good) then .passed
  else .unknown

end Cli
