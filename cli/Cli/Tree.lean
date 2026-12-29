module

public import Cli.Repo

public section

/-!
# One name for all files of the working copy

What is kept for these files, such as a pass or what a reader found, is kept with this name.
-/

namespace Cli

/-- Give `act` an index of its own. It has the time of the real one: Git reads a file again if it changed in the second of the
index or later, and else trusts its size and time. A hard link has the same time, and Git puts a new file in its place when it
writes. -/
private def withIndex {α : Type} (real : String) (act : String → IO α) : IO α := do
  let link := s!"{real}.mitos-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  let linked ← try IO.FS.hardLink real link; pure true catch _ => pure false
  if linked then try act link finally IO.FS.removeFile link
  else IO.FS.withTempDir fun tmp => do
    let index := (tmp / "index").toString
    -- `.git` can be read-only. A new repository has no index.
    if ← System.FilePath.pathExists real then discard <| sh "cp" #["-p", real, index]
    act index

/-- Give `act` what Git needs to find the objects of the repository and to write new ones into a folder that is deleted
afterwards. To name a file Git makes an object with all of its text. In the repository it would stay there after the file is
gone, also for a file that nobody wanted in Git. -/
private def withObjects {α : Type} (root : String) (act : Array (String × Option String) → IO α) : IO α := do
  let real := (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "objects"] root).trimAscii.copy
  -- Git separates the folders with a colon, so one whose name has a colon needs quotes.
  let quoted := "\"" ++ (real.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
  let others := ((← IO.getEnv "GIT_ALTERNATE_OBJECT_DIRECTORIES").map (":" ++ ·)).getD ""
  IO.FS.withTempDir fun tmp =>
    act #[("GIT_OBJECT_DIRECTORY", some tmp.toString), ("GIT_ALTERNATE_OBJECT_DIRECTORIES", some (quoted ++ others))]

/-- The tree of the working copy, new files included, and of each submodule that is there. The real index is not touched, and
the repository gets no new object. -/
partial def treeOf (root : String) : IO String := do
  let real := (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "index"] root).trimAscii.copy
  let (tree, modules) ← withObjects root fun objects => withIndex real fun index => do
    let env := objects.push ("GIT_INDEX_FILE", some index)
    -- The objects are deleted right after, so Git need not make them small.
    discard <| sh "git" #["-c", "core.looseCompression=0", "add", "-A"] root env
    let tree := (← sh "git" #["write-tree"] root env).trimAscii.copy
    -- Of a submodule the tree has only the commit.
    let modules := ((← sh "git" #["ls-files", "-s", "-z"] root env).splitOn "\x00").filterMap fun l =>
      if l.startsWith "160000 " then some ("\t".intercalate ((l.splitOn "\t").drop 1)) else none
    return (tree, modules)
  let there ← modules.filterM fun m => System.FilePath.pathExists s!"{root}/{m}/.git"
  if there.isEmpty then return tree
  return s!"{tree}-{hash (← there.mapM fun m => return (m, ← treeOf s!"{root}/{m}"))}"

end Cli
