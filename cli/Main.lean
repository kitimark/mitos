module

public import Cli.Ask
public import Cli.Passed
public import Cli.Setup
public import Cli.Show

public section

open Cli

def usage : String := "mitos: follow the links of a project, and say when some may be missing

  mitos checks [<file>...] [--base <branch>] [--json] [--all]
      The checks that the given files can affect. Without files: all that changed since the main branch.
  mitos run '<command>'
      Run a check from the root of the repository, and remember if it passed on these exact files.
  mitos setup [--force]
      Draft mitos.toml from CI and install the skills for agents. It never replaces a mitos.toml.
  mitos doctor
      What the tool cannot read here, and which Lean files no check builds.

  mitos ask <name> [--back] [--use grpc] [--json] [--all]
      What a function, an operation or another named thing reaches. With --back: what reaches it.
      The end of a name is enough, such as Server.Get. The wiring is in mitos.toml, or --use names one.
  mitos rules [--use grpc] [--all]
      Whether the [[rule]] rows of mitos.toml hold.

`checks` and `ask` exit 0 when the answer is complete, 3 when it is open, and 1 on an error.
`rules` exits 0 when all hold, 3 when one is not known, and 1 when one is broken or on an error."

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
      let base ← base.getDM (defaultBase root)
      let fs ← if fs.isEmpty then changed root base else pure fs
      if fs.isEmpty then IO.println "Nothing changed."; return 0
      let facts ← gather root fs
      let some r := reply facts (← passed root) (← usesOf root base facts.changed) | throw (.userError "the search did not pass its check")
      IO.println (if json then r.json.pretty else r.text (if all then 100000 else 10))
      return if r.complete then 0 else 3
  go args [] none false false

structure Options where
  use : List String := []
  back : Bool := false
  json : Bool := false
  all : Bool := false
  names : List String := []
  deriving Inhabited

partial def options (known : List String) : List String → Options → IO Options
  | [], o => pure o
  | a :: as, o => do
    if a.startsWith "-" && !known.contains a then throw (.userError s!"unknown option {a}")
    match a, as with
    | "--use", u :: as => options known as { o with use := o.use ++ [u] }
    | "--use", [] => throw (.userError "--use needs a name")
    | "--back", _ => options known as { o with back := true }
    | "--json", _ => options known as { o with json := true }
    | "--all", _ => options known as { o with all := true }
    | _, _ => options known as { o with names := o.names ++ [a] }

def askNamed (args : List String) : IO UInt32 := do
  let o ← options ["--use", "--back", "--json", "--all"] args {}
  let [name] := o.names | throw (.userError "ask takes one name")
  let w ← wired (← root) o.use
  match w.find name with
  | [] =>
    let doubts := (w.ledger.reports.flatMap (·.holes)).map (·.why) |>.eraseDups
    throw (.userError ("\n".intercalate (s!"nothing is named {name}" :: (doubts.take 5).map ("  ? " ++ ·))))
  | [s] =>
    let a ← w.walk s o.back
    IO.println (if o.json then a.json.pretty else a.text w.config (if o.all then 100000 else 10))
    return if a.answer.complete then 0 else 3
  | many =>
    IO.eprintln s!"mitos: {many.length} things are named {name}. Which one?"
    for (p, n) in many.take (if o.all then many.length else 20) do IO.eprintln s!"  {p}:{n}"
    if many.length > 20 && !o.all then IO.eprintln s!"  … and {many.length - 20} more (--all)"
    return 1

def rules (args : List String) : IO UInt32 := do
  let o ← options ["--use", "--all"] args {}
  let w ← wired (← root) o.use
  if w.config.rules.isEmpty then throw (.userError "mitos.toml has no [[rule]]")
  let js ← w.config.rules.mapM w.judge
  for j in js do IO.println (j.text (if o.all then 100000 else 5))
  return if js.any (·.verdict == .broken) then 1 else if js.any (·.verdict == .unknown) then 3 else 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "checks" :: as => checks as
    | "ask" :: as => askNamed as
    | "rules" :: as => rules as
    | ["run", c] => runCheck (← root) c
    | ["setup"] => setup (← root) false; discard <| doctor (← root); return 0
    | ["setup", "--force"] => setup (← root) true; discard <| doctor (← root); return 0
    | ["doctor"] => doctor (← root)
    | ["--help"] | ["help"] | [] => IO.println usage; return 0
    | _ => IO.eprintln usage; return 1
  catch e => IO.eprintln s!"mitos: {e}"; return 1
