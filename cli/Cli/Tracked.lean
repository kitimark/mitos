module

public import Cli.Named
public import Cli.Shell
public import Cli.Word
meta import Cli.Named
meta import Cli.Shell
meta import Cli.Word
meta import Cli.Repo
public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# The tracked files that a path can mean
-/

namespace Cli

structure Files where
  all : Std.HashSet String
  folders : Std.HashSet String
  /-- Scripts by the last part of their path. -/
  scripts : Std.HashMap String (List String)

def Files.of (fs : List String) : Files where
  all := Std.HashSet.ofList fs
  folders := fs.foldl (init := ∅) fun s f => up s ((f.splitOn "/").dropLast.reverse)
  scripts := (fs.filter scriptFile).foldl (init := ∅) fun m f =>
    let base := (f.splitOn "/").getLast!
    m.insert base (f :: m.getD base [])
where
  /-- A folder, by its names from the last one on, and those around it. -/
  up (s : Std.HashSet String) : List String → Std.HashSet String
    | [] => s
    | d :: ds => let path := "/".intercalate (d :: ds).reverse
      if s.contains path then s else up (s.insert path) ds

/-- The tracked files that a path in `file` can mean: from the root, from its own folder, or each script with that end. More
than one means that nobody knows which. Then all of them count, since any of them can be the one that runs. -/
def Files.find (fs : Files) (file path : String) (part : Bool) : List String :=
  let own := join ("/".intercalate (file.splitOn "/").dropLast) path
  if !part && fs.all.contains (clean path) && !path.startsWith "/" then [clean path]
  else if (part || path.contains '/') && fs.all.contains own then [own]
  else if part && fs.all.contains (clean path) then [clean path]
  else if scriptFile path then
    (fs.scripts.getD (path.splitOn "/").getLast! []).filter fun s => s == clean path || s.endsWith ("/" ++ clean path)
  else []

/-- The tracked files that a command starts under this name, from one of these folders, whatever the name ends in. If a part
of it is in a variable, each file with that end can be the one. -/
def Files.program (fs : Files) (dirs : List String) (file word : String) : List String :=
  let own := "/".intercalate (file.splitOn "/").dropLast
  -- A word in single quotes still has the first of them.
  let word := word.replace "'" ""
  let there (w : String) := ((dirs ++ ["", own]).map (join · w)).eraseDups.filter fs.all.contains
  if (word.splitOn "$").length == 1 then if word.startsWith "/" then [] else there word else
  match ((word.splitOn "$").getLast!).splitOn "/" with
  | _ :: rest@(_ :: _) =>
    let part := "/".intercalate rest
    if part == "" then [] else match there part with
      | [] => fs.all.toList.filter (·.endsWith ("/" ++ clean part))
      | fs => fs
  | _ => []

/-- Whether one of them has this path from one of these folders, also as a folder. -/
def Files.there (fs : Files) (dirs : List String) (path : String) : Bool :=
  let path := path.replace "'" ""
  !path.startsWith "/" && path != "" && (dirs ++ [""]).any fun d => let p := join d path; p == "" || fs.all.contains p || fs.folders.contains p

/-- Programs that run the file after them. -/
def interpreters : List String := ["bash", "sh", "zsh", "dash", "ksh", "source", ".", "python", "python3"]

/-- The tracked files that a command starts. -/
def Files.starts (fs : Files) (dirs : List String) (file : String) (words : List String) : List String :=
  match started words with
  | [] => []
  | w :: ws =>
    if interpreters.contains ((w.splitOn "/").getLast!) then (ws.find? fun a => !a.startsWith "-" && a != "<").elim [] (fs.program dirs file)
    else if w.contains '/' then fs.program dirs file w else []

/-- The folders that a script can be in, by its `cd`. -/
def foldersOf (dir : String) (cs : List ShellCommand) : List String :=
  (cs.foldl (init := (dir, [dir])) fun (now, all) c => match c.words with
    | ["cd", d] | ["pushd", d] => let next := folder now (d.replace "'" ""); (next, next :: all)
    | _ => (now, all)).2

/-- The tracked files that these commands start, each with its line. -/
def Files.startedIn (fs : Files) (dirs : List String) (file : String) (cs : List ShellCommand) : List (String × Nat) :=
  (cs.flatMap fun c => (fs.starts dirs file c.words).map (·, c.line)).eraseDups

/-- The tracked files that a text for the shell starts. -/
def Files.startedBy (fs : Files) (dir file text : String) : List (String × Nat) :=
  let cs := withTexts 3 (shell text)
  fs.startedIn (foldersOf dir cs) file cs

section
private def fs := Files.of ["ci/check", "ci/a b.sh", "b/ci/other", "x/run"]
#guard fs.startedBy "" ".github/ci.yml" "./ci/check --all\nbash \"ci/a b.sh\"\n\"$here/run\"" == [("ci/check", 1), ("ci/a b.sh", 2), ("x/run", 3)]
#guard fs.startedBy "" "" "cd b && bash -c './ci/other'; cat ci/check; ci/gone" == [("b/ci/other", 1)]
end

end Cli
