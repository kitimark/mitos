import Cli.Passed
import Cli.Setup
import Cli.Show

open Cli

def usage : String := "mitos-next: which checks can a change to a Lean project break?

  mitos-next checks [<file>...] [--base <branch>] [--json] [--all]
      The checks that the given files can affect. Without files: all that changed since the main branch.
  mitos-next run '<command>'
      Run a check from the root of the repository, and remember if it passed on these exact files.
  mitos-next setup [--force]
      Draft mitos.toml from CI and install the skill for agents. It never replaces a mitos.toml.
  mitos-next doctor
      What the tool cannot read here, and which Lean files no check builds.

`checks` exits 0 when the answer is complete, 3 when it is open, and 1 on an error."

/-- A path as the user wrote it, from the root of the repository. -/
def fromRoot (root path : String) : IO String := do
  let here ← IO.currentDir
  let full := if path.startsWith "/" then path else here.toString ++ "/" ++ path
  let full := "/" ++ clean full
  -- Git resolves links in the name of the root, so the folder has to be resolved too.
  let full ← if let some dir := (full : System.FilePath).parent then
      if ← dir.pathExists then pure ((← IO.FS.realPath dir) / ((full : System.FilePath).fileName.getD "")).toString else pure full
    else pure full
  unless full.startsWith (root ++ "/") do throw (.userError s!"{path} is not in {root}")
  return (full.drop (root.length + 1)).copy

partial def checks (args : List String) : IO UInt32 := do
  let root ← root
  let rec go (as : List String) (fs : List String) (base : Option String) (json all : Bool) : IO UInt32 := do
    match as with
    | "--base" :: b :: as => go as fs (some b) json all
    | "--json" :: as => go as fs base true all
    | "--all" :: as => go as fs base json true
    | a :: as =>
      if a.startsWith "-" then throw (.userError s!"unknown option {a}")
      go as (fs ++ [← fromRoot root a]) base json all
    | [] =>
      let known ← files root
      for f in fs do
        unless known.contains f || !(← lines <$> sh "git" #["log", "-1", "--format=%h", "--", f] root).isEmpty do
          throw (.userError s!"{f} is not a file of this repository")
      let fs ← if fs.isEmpty then changed root (← base.getDM (defaultBase root)) else pure fs
      if fs.isEmpty then IO.println "Nothing changed."; return 0
      let facts ← gather root fs
      let some r := reply facts (← passed root) | throw (.userError "the search did not pass its check")
      IO.println (if json then r.json.pretty else r.text (if all then 100000 else 10))
      return if r.complete then 0 else 3
  go args [] none false false

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "checks" :: as => checks as
    | ["run", c] => runCheck (← root) c
    | ["setup"] => setup (← root) false; discard <| doctor (← root); return 0
    | ["setup", "--force"] => setup (← root) true; discard <| doctor (← root); return 0
    | ["doctor"] => doctor (← root)
    | ["--help"] | ["help"] | [] => IO.println usage; return 0
    | _ => IO.eprintln usage; return 1
  catch e => IO.eprintln s!"mitos-next: {e}"; return 1
