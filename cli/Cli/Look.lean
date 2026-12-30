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

/-- The stamp of each path: the time of its last change, its number, its size and its mode. One that is not there has no stamp. -/
private def stampsOf (root : String) (follow : Bool) (paths : List String) : IO (List (String × String)) := do
  if paths.isEmpty then return []
  let gnu := (← IO.Process.output { cmd := "stat", args := #["--version"] }).exitCode == 0
  let form := if gnu then #["-c", "%z %i %s %f /%n"] else #["-f", "%Fc %i %z %p /%N"]
  -- `xargs` ends with an error if one is gone. Then its line is missing.
  let out ← IO.Process.output { cmd := "xargs", cwd := some root, args := #["-0", "stat"] ++ (if follow then #["-L"] else #[]) ++ form }
    (some ("\x00".intercalate paths))
  return (lines out.stdout).map fun l => match l.splitOn " /" with
    | stamp :: path => (" /".intercalate path, stamp)
    | [] => (l, "")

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
  -- The number is for passes that an older version kept, which looked at less.
  let more := if away.isEmpty && bytes.isEmpty && modules.isEmpty then "" else s!"-{hash (away, bytes, raw, modules)}"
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
