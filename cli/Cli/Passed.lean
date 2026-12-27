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

def passed (root : String) : IO (List String) := do
  let file ← passedFile root
  if !(← System.FilePath.pathExists file) then return []
  let tree ← treeOf root
  return (lines (← IO.FS.readFile file)).filterMap fun l => match l.splitOn "\t" with
    | [t, c] => if t == tree then some c else none
    | _ => none

/-- Run one check from the root and keep the pass. If the check changed a file, there is nothing to keep. -/
def runCheck (root command : String) : IO UInt32 := do
  let before ← treeOf root
  let child ← IO.Process.spawn { cmd := "bash", args := #["-c", command], cwd := some root }
  let code ← child.wait
  if code == 0 then
    if (← treeOf root) == before then
      let file ← passedFile root
      let old ← if ← System.FilePath.pathExists file then pure (lines (← IO.FS.readFile file)) else pure []
      let new := s!"{before}\t{command}"
      IO.FS.writeFile file ("\n".intercalate (((old.filter (· != new)) ++ [new]).reverse.take 200).reverse ++ "\n")
    else IO.eprintln "The check passed, but it changed files, so the pass is not kept."
  return code

end Cli
