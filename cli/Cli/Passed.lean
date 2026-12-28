module

public import Cli.Repo

public section

/-!
# Which checks passed on exactly these files

A pass is kept with the Git tree of the whole working copy, so any edit makes it old. It lives under `.git`.
-/

set_option autoImplicit false

namespace Cli

/-- The tree of the working copy, new files included. The real index is not touched. -/
def treeOf (root : String) : IO String := IO.FS.withTempDir fun tmp => do
  let index := (tmp / "index").toString
  let real := (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "index"] root).trimAscii.copy
  if ← System.FilePath.pathExists real then IO.FS.writeBinFile index (← IO.FS.readBinFile real)
  let env := #[("GIT_INDEX_FILE", some index)]
  discard <| sh "git" #["add", "-A"] root env
  return (← sh "git" #["write-tree"] root env).trimAscii.copy

def passedFile (root : String) : IO String :=
  return (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-passed"] root).trimAscii.copy

/-- The commands that passed on this tree. -/
def passed (root tree : String) : IO (List String) := do
  let file ← passedFile root
  if !(← System.FilePath.pathExists file) then return []
  return (lines (← IO.FS.readFile file)).filterMap fun l => match l.splitOn "\t" with
    | [t, c] => if t == tree then some c else none
    | _ => none

/-- Keep that a check passed on this tree. -/
def keepPass (root tree command : String) : IO Unit := do
  let file ← passedFile root
  let old ← if ← System.FilePath.pathExists file then pure (lines (← IO.FS.readFile file)) else pure []
  let new := s!"{tree}\t{command}"
  IO.FS.writeFile file ("\n".intercalate (((old.filter (· != new)) ++ [new]).reverse.take 200).reverse ++ "\n")

end Cli
