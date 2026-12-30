import Lean.Data.Json

/-!
# What this reader asks the disk

Each question is a line of the output, and `mitos` asks them again before it uses what was found. `../README.md` says what they mean. All other files of the
reader go to the disk through this one, and the suite `Reader` checks that. Only the compiled files are read elsewhere: the trace of Lake has a hash of each.

A path is from the root.
-/

set_option autoImplicit false

open Lean

private def asks (fields : List (String × Json)) : IO Unit := do (← IO.getStdout).putStrLn (Json.mkObj fields).compress

private def quiet {α : Type} (act : IO α) : IO (Option α) := try some <$> act catch _ => pure none

/-- What a file has. What the project says rests on it. -/
def bytesOf (root path : String) : IO (Option ByteArray) := do
  asks [("unit", "lean"), ("asked", "file"), ("path", path)]
  quiet (IO.FS.readBinFile s!"{root}/{path}")

/-- The text of a file, or nothing if it is not there or no UTF-8. -/
def textOf (root path : String) : IO (Option String) := return (← bytesOf root path).bind String.fromUTF8?

/-- Whether something is there. -/
def isThere (root path : String) : IO Bool := do
  asks [("asked", "there"), ("path", path)]
  System.FilePath.pathExists s!"{root}/{path}"

/-- Whether a folder is there, also behind a link. -/
def isFolder (root path : String) : IO Bool := do
  asks [("asked", "there"), ("path", path)]
  System.FilePath.isDir s!"{root}/{path}"

/-- Whether links lead to another place than the path says. -/
def isReal (root path : String) : IO Bool := do
  asks [("asked", "real"), ("path", path)]
  let whole := if path == "." then root else s!"{root}/{path}"
  return (← quiet (IO.FS.realPath whole)).map toString == some whole

/-- What is in a folder, or nothing if it is none or a link. A file counts only if it is one of Lean. -/
def namesIn (root path : String) : IO (Option (List String)) := do
  let folder := System.FilePath.mk s!"{root}/{path}"
  unless (← folder.symlinkMetadata).type == .dir do return none
  asks [("asked", "folder"), ("path", path), ("ends", toJson #[".lean"])]
  return some ((← folder.readDir).toList.map (·.fileName))

/-- The root without links. `mitos` gives it, so it is no question. -/
def wholeOf (root : String) : IO String := return (← IO.FS.realPath root).toString

/-- Whether a search with Git finds something. -/
def gitFinds (root : String) (args : Array String) : IO Bool := do
  asks [("asked", "command"), ("run", toJson (#["git"] ++ args))]
  return (← IO.Process.output { cmd := "git", args, cwd := some root }).exitCode == 0

/-- What Git says of the repository. -/
def git (root : String) (args : Array String) : IO String := do
  asks [("asked", "command"), ("run", toJson (#["git"] ++ args))]
  let out ← IO.Process.output { cmd := "git", args, cwd := some root }
  if out.exitCode != 0 then throw (.userError s!"git: {out.stderr}")
  return out.stdout

/-- Whether `git grep` finds something in the repository. It has to print where, since `mitos` compares what a command prints. -/
def gitFinds (root : String) (args : Array String) : IO Bool := do
  asks [("asked", "command"), ("run", toJson (#["git"] ++ args))]
  return (← IO.Process.output { cmd := "git", args, cwd := some root }).exitCode == 0
