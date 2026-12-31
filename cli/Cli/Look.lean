module

public import Cli.Tree
public import Cli.Run.Held

public section

/-!
# A look at the files

`treeOf` names what Git would commit. A check reads more than that: the bytes on disk, before Git changes line ends or a filter such as
LFS puts a short text in place of a file, and what is behind a link that leads out of the repository. `lookAt` names that too, and
takes the stamp of each file for `Look.held`.
-/

namespace Cli

/-- A path and its stamp from a line of `stat`: the time of the last change, the number of the file, its size and its mode. GNU writes the time as
`2026-12-30 14:03:37.260775517 +0000`, and BSD, which macOS has, as `1767103417.260775517`. Any other line is no stamp. -/
def stampOf (line : String) : Option (String × String) :=
  match line.splitOn " /" with
  | stamp :: path@(_ :: _) =>
    let number (w : String) (more : String := "") := w != "" && w.any Char.isDigit && w.all fun (c : Char) => c.isDigit || more.contains c
    match (stamp.splitOn " ").reverse with
    | mode :: size :: file :: time =>
      let timed := match time with
        | [t] => number t "." && t.contains '.'
        | [zone, t, day] => number zone "+-" && number t ":." && t.contains '.' && number day "-"
        | _ => false
      if timed && number file && number size && number mode "abcdef" then some (" /".intercalate path, stamp) else none
    | _ => none
  | _ => none

#guard stampOf "2026-12-30 14:03:37.260775517 +0000 884766 2 81a4 /a b /c" == some ("a b /c", "2026-12-30 14:03:37.260775517 +0000 884766 2 81a4")
#guard stampOf "1767103417.260775517 884766 2 100644 /a.txt" == some ("a.txt", "1767103417.260775517 884766 2 100644")
-- Without the time to less than a second, or with a sign that `stat` does not know, there is no stamp.
#guard ["1767103417 884766 2 100644 /a", "%Fc 884766 2 100644 /a", "?c 884766 2 100644 /a", "2026-12-30 14:03:37 +0000 884766 2 81a4 /a", "884766 2 100644 /a", "a", ""].all (stampOf · == none)

/-- The files that are there and have no stamp. An edit of one would not be seen, so then there is no look. -/
def unstamped (there : List String) (stamps : List (String × String)) : List String :=
  let known := Std.HashSet.ofList (stamps.map (·.1))
  -- A name with a line end is on two lines, and the first one has the stamp.
  there.filter fun p => !known.contains ((p.splitOn "\n").headD "")

#guard unstamped ["a", "b"] [("a", "1")] == ["b"] && unstamped ["a", "b\nc"] [("a", "1"), ("b", "1")] == [] && unstamped ["a"] [] == ["a"]

/-- The stamp of each path. One that is not there has none, and one that is there without a stamp is an error. -/
private def stampsOf (root : String) (follow : Bool) (paths : List String) : IO (List (String × String)) := do
  if paths.isEmpty then return []
  let gnu := (← IO.Process.output { cmd := "stat", args := #["--version"] }).exitCode == 0
  let form := if gnu then #["-c", "%z %i %s %f /%n"] else #["-f", "%Fc %i %z %p /%N"]
  -- `xargs` ends with an error if one is gone. Then its line is missing.
  let out ← IO.Process.output { cmd := "xargs", cwd := some root, args := #["-0", "stat"] ++ (if follow then #["-L"] else #[]) ++ form }
    (some ("\x00".intercalate paths))
  let stamps := (lines out.stdout).filterMap stampOf
  let full (p : String) := if p.startsWith "/" then p else s!"{root}/{p}"
  if let p :: _ ← (unstamped paths stamps).filterM fun p => if follow then System.FilePath.pathExists (full p) else onDisk (full p) then
    throw (.userError s!"`stat` did not say when {p} was last changed, so nobody can know if it stands still while a check runs: {((lines (out.stderr ++ out.stdout)).headD "it printed nothing")}")
  return stamps

/-- Whether Git can write another text into a commit than the one on disk, for each of these files. -/
private def converted (root : String) (paths : List String) : IO (List String) := do
  let auto := ((← IO.Process.output { cmd := "git", cwd := some root, args := #["config", "core.autocrlf"] }).stdout.trimAscii.copy).toLower
  if !["", "false", "no", "off", "0"].contains auto then return paths
  let out ← sh "git" #["check-attr", "-z", "--stdin", "-a"] root (input := some ("\x00".intercalate paths))
  let rec go : List String → Std.HashSet String → Std.HashSet String
    | p :: a :: v :: rest, seen => go rest <|
      if v != "unset" && ["text", "eol", "crlf", "filter", "ident", "working-tree-encoding"].contains a then seen.insert p else seen
    | _, seen => seen
  let some_ := go (out.splitOn "\x00") {}
  return paths.filter some_.contains

/-- What is behind the links that lead out of the repository, by its stamps. -/
private def outside (root : String) (links : List String) : IO (List (String × String)) := do
  let here := (← IO.FS.realPath root).toString
  let away ← links.filterM fun l => do
    let some to ← (some <$> IO.FS.realPath s!"{root}/{l}") <|> pure none | return true
    return to.toString != here && !to.toString.startsWith (here ++ "/") || to.toString.startsWith s!"{here}/.git/"
  let all ← away.mapM fun l => do
    -- Without a target there is nothing to list, and the link itself is in the tree.
    let to ← (toString <$> IO.FS.realPath s!"{root}/{l}") <|> pure ""
    let found ← IO.Process.output { cmd := "find", cwd := some root, args := #["-L", s!"./{l}", "-print0"] }
    return (s!"{l} -> {to}", found.stderr) :: (← stampsOf root true ((found.stdout.splitOn "\x00").filter (· != "")))
  return all.flatten

/-- One name for what is in all files that Git does not ignore, and in what they lead to. The stamps outside are a part of it. -/
partial def nameOf (root : String) : IO (String × List (String × String)) := do
  let (tree, all) ← listed root
  let (links, others) := all.partition (·.mode == "120000")
  let away ← outside root (links.map (·.path))
  let bytes ← converted root ((others.filter (·.mode != "160000")).map (·.path))
  -- A name with a line end, or with a quote at its start, is no line for Git.
  let (odd, even) := bytes.partition fun p => p.contains '\n' || p.startsWith "\""
  let raw := (← odd.mapM fun p => sh "git" #["hash-object", "--no-filters", "--", s!"./{p}"] root) ++
    [← if even.isEmpty then pure "" else sh "git" #["hash-object", "--no-filters", "--stdin-paths"] root (input := some ("\n".intercalate even ++ "\n"))]
  let modules ← (← modulesOf root all).mapM fun m => return (m, (← nameOf s!"{root}/{m}").1)
  -- Git does not say if a marked file is gone.
  let (_, gone) ← markedFiles root
  -- The number is for passes that an older version kept, which looked at less.
  let more := if away.isEmpty && bytes.isEmpty && modules.isEmpty && gone.isEmpty then "" else s!"-{hash (away, bytes, raw, modules, gone)}"
  return (s!"2-{tree}{more}", away)

/-- The stamps of all files that Git does not ignore, also in submodules, and of the branch. -/
private partial def stamps (root : String) : IO (List (String × String)) := do
  let head := (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "HEAD"] root).trimAscii.copy
  -- A switch to another branch and back can bring new files and take them away. Then the stamp of `HEAD` is another one.
  let branch := (← stampsOf root false [head]).map fun (_, s) => ("the branch", s)
  let first := (((← sh "git" #["ls-files", "-co", "-z", "--exclude-standard"] root).splitOn "\x00").filter (· != "")).eraseReps
  -- A folder is a submodule. The number of its mode begins with 4, in each of the two forms.
  let (folders, files) := (← stampsOf root false first).partition fun (_, s) => ((s.splitOn " ").getLast?.getD "").startsWith "4"
  let there ← (folders.map (·.1)).filterM fun m => System.FilePath.pathExists s!"{root}/{m}/.git"
  return branch ++ files ++ (← there.mapM fun m => return (← stamps s!"{root}/{m}").map fun (p, s) => (s!"{m}/{p}", s)).flatten

/-- Look at all files that Git does not ignore. The stamps are taken first. An edit between them and the name shows in the next look. -/
def lookAt (root : String) : IO Look := do
  let first ← stamps root
  -- An older system writes one time for all that happens in some milliseconds.
  IO.sleep 20
  let (name, away) ← nameOf root
  return { name, stamps := first ++ away }

end Cli
