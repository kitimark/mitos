module

public import Cli.Repo

public section

/-!
# One name for all files of the working copy

What is kept for these files, such as a pass or what an extension found, is kept with this name.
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

/-- Where Git writes the files that it reads for a tree: a folder that is deleted afterwards, and not the repository. A file that
nobody has added can be a secret, and a copy in `.git` would stay after the file is gone. -/
private def withObjects {α : Type} (root : String) (act : Array (String × Option String) → IO α) : IO α := IO.FS.withTempDir fun tmp => do
  let real := (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "objects"] root).trimAscii.copy
  let quoted := "\"" ++ (real.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
  let others := match ← IO.getEnv "GIT_ALTERNATE_OBJECT_DIRECTORIES" with | some o => ":" ++ o | none => ""
  act #[("GIT_OBJECT_DIRECTORY", some tmp.toString), ("GIT_ALTERNATE_OBJECT_DIRECTORIES", some (quoted ++ others))]

/-- Git with these settings reads each file as it is, whatever a user told it to take on trust. -/
def trusting : Array String :=
  #["core.ignoreStat=false", "core.trustctime=true", "core.checkStat=default", "core.fileMode=true", "core.fsmonitor=false", "core.untrackedCache=false",
    "core.sparseCheckout=false", "core.looseCompression=0", "core.quotePath=false"].flatMap (#["-c", ·])

/-- Whether something is there under this path, also a link without a target. -/
def onDisk (path : String) : IO Bool := do
  try discard <| (path : System.FilePath).symlinkMetadata; return true catch _ => return false

/-- The files that Git was told not to look at: those that are there, and those that are not. A sparse checkout marks each file
that it leaves out. -/
def markedFiles (root : String) (env : Array (String × Option String) := #[]) : IO (List String × List String) := do
  let marked := ((← sh "git" (trusting ++ #["ls-files", "-v", "-z"]) root env).splitOn "\x00").filterMap fun l =>
    if (l.take 1).copy.any (fun c => c.isLower || c == 'S') then some (l.drop 2).copy else none
  let there ← marked.filterM fun f => onDisk s!"{root}/{f}"
  let known := Std.HashSet.ofList there
  return (there, marked.filter (!known.contains ·))

/-- Give `act` an index in which no file that is there is marked as unchanged (`--assume-unchanged`, `--skip-worktree`). Git does not look at such a file. One that is not there keeps its mark, or a
sparse checkout would look like a change of all that it leaves out. -/
def withPlainIndex {α : Type} (root : String) (act : Array (String × Option String) → IO α) : IO α := do
  let real := (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "index"] root).trimAscii.copy
  withIndex real fun index => do
    let env := #[("GIT_INDEX_FILE", some index)]
    let (marked, _) ← markedFiles root env
    unless marked.isEmpty do
      for flag in ["--no-assume-unchanged", "--no-skip-worktree"] do
        discard <| sh "git" (trusting ++ #["update-index", "-z", flag, "--stdin"]) root env ("\x00".intercalate marked)
    act env

/-- A file as Git lists it. `160000` is the mode of a submodule and `120000` of a link. -/
structure InTree where
  mode : String
  path : String

/-- The tree of the working copy, new files included, and all that is in it. The repository is not touched, so nobody can read the
tree by its name. -/
def listed (root : String) : IO (String × List InTree) :=
  withPlainIndex root fun env => withObjects root fun objects => do
    let env := env ++ objects
    discard <| sh "git" (trusting ++ #["add", "-A"]) root env
    let tree := (← sh "git" #["write-tree"] root env).trimAscii.copy
    return (tree, ((← sh "git" #["ls-files", "-s", "-z"] root env).splitOn "\x00").filterMap fun l =>
      match l.splitOn "\t" with
      | meta_ :: p :: ps => some ⟨(meta_.take 6).copy, "\t".intercalate (p :: ps)⟩
      | _ => none)

/-- The submodules that are there. Of one the tree has only the commit. -/
def modulesOf (root : String) (all : List InTree) : IO (List String) :=
  ((all.filter (·.mode == "160000")).map (·.path)).filterM fun m => System.FilePath.pathExists s!"{root}/{m}/.git"

/-- The tree of the working copy, and of each submodule that is there. -/
partial def treeOf (root : String) : IO String := do
  let (tree, all) ← listed root
  let there ← modulesOf root all
  if there.isEmpty then return tree
  return s!"{tree}-{hash (← there.mapM fun m => return (m, ← treeOf s!"{root}/{m}"))}"

/-- What the working tree changes since it left `base`: committed, not committed and new files. A renamed
file counts under both names, because what used the old one may break. -/
def changed (root base : String) : IO (List String) := do
  let since := (← sh "git" #["merge-base", base, "HEAD"] root).trimAscii.copy
  let names (s : String) := (s.splitOn "\x00").filter (· != "")
  -- Git looks at a file again if its mode is another one, so the user's own setting for modes stays.
  let diff ← withPlainIndex root fun env => sh "git" #["diff", "--name-only", "-z", "--no-renames", "--ignore-submodules=none", since] root env
  let new ← sh "git" #["ls-files", "-o", "-z", "--exclude-standard"] root
  return (names diff ++ names new).eraseDups

end Cli
