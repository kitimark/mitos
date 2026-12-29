module

public import Cli.Repo

public section

/-!
# Which checks passed on exactly these files

A pass is kept with the Git tree of the whole working copy, so any edit that Git sees makes it old, also one in a
submodule. A file that Git ignores is not compared. The passes live under `.git`.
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

/-- The tree of the working copy, new files included, and of each submodule that is there. The real index is not touched. -/
partial def treeOf (root : String) : IO String := do
  let real := (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "index"] root).trimAscii.copy
  let (tree, modules) ← withIndex real fun index => do
    let env := #[("GIT_INDEX_FILE", some index)]
    discard <| sh "git" #["add", "-A"] root env
    let tree := (← sh "git" #["write-tree"] root env).trimAscii.copy
    -- Of a submodule the tree has only the commit.
    let modules := ((← sh "git" #["ls-files", "-s", "-z"] root env).splitOn "\x00").filterMap fun l =>
      if l.startsWith "160000 " then some ("\t".intercalate ((l.splitOn "\t").drop 1)) else none
    return (tree, modules)
  let there ← modules.filterM fun m => System.FilePath.pathExists s!"{root}/{m}/.git"
  if there.isEmpty then return tree
  return s!"{tree}-{hash (← there.mapM fun m => return (m, ← treeOf s!"{root}/{m}"))}"

def passedFile (root : String) : IO String :=
  return (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-passed"] root).trimAscii.copy

/-! ### The text of that file: a tree, a tab and a command on each line -/

/-- A command that does not fit on one line of the file is not kept, so it only runs again. -/
def fits (s : String) : Bool := !s.toList.contains '\n' && !s.toList.contains '\t'

def lineOfPass (p : String × String) : String := "\t".intercalate [p.1, p.2]

def parsePass (l : String) : Option (String × String) :=
  match (l.split '\t').toList.map (·.copy) with
  | [t, c] => some (t, c)
  | _ => none

def readPasses (text : String) : List (String × String) :=
  ((text.split '\n').toList.map (·.copy)).filterMap parsePass

/-- The text with one more pass. The last 200 are enough. -/
def addPass (text : String) (p : String × String) : String :=
  let all := ((readPasses text).filter (· != p) ++ [p]).filter fun q => fits q.1 && fits q.2
  "\n".intercalate ((all.reverse.take 200).reverse.map lineOfPass)

#guard readPasses (addPass (addPass "" ("T", "a")) ("T", "b c")) == [("T", "a"), ("T", "b c")]
#guard readPasses (addPass "" ("T", "./bad.sh\ntrue")) == []

private def readFile (file : String) : IO String := do
  if ← System.FilePath.pathExists file then IO.FS.readFile file else return ""

/-- The commands that passed on this tree. -/
def passed (root tree : String) : IO (List String) := do
  return (readPasses (← readFile (← passedFile root))).filterMap fun (t, c) => if t == tree then some c else none

/-- Keep that a check passed on this tree. -/
def keepPass (root tree command : String) : IO Unit := do
  let file ← passedFile root
  IO.FS.writeFile file (addPass (← readFile file) (tree, command))

end Cli
