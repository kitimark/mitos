module

public import Cli.Rules
public import Cli.Before
public import Cli.Run
public import Cli.Setup
public import Cli.Show
public import Cli.Lead
public import Cli.DirectText

public section

open Cli

def usage : String := "mitos: follow the links of a project, and say when some may be missing

  mitos checks [<file>...] [--base <branch>] [--json] [--all]
      The checks that the given files can affect. Without files: all that changed since the main branch.
  mitos run ['<command>'...] [--base <branch>] [--wait <minutes>]
      Run all that `mitos checks` lists, or these commands, one at a time from the root of the repository. It shows one
      line for a pass, and for a failure the first errors and where the whole log is. What passed on these exact files
      is not run again. The run goes on without this command: after 9 minutes it stops waiting, and the same command
      again waits for the rest. `mitos run --stop` ends the run.
  mitos run --before '<command>' [--base <branch>] [--wait <minutes>]
      Whether a check also fails without the change. It runs in a copy of the files from where the change began.
  mitos setup [--force]
      Draft mitos.toml for the languages that are here, for Lean also with the checks of CI, and install the skills for
      agents. It never replaces a mitos.toml.
  mitos doctor
      What the tool cannot read here, which programs it misses, and which Lean files no check builds.

  mitos uses <name> [--in <folder>] [--use grpc] [--json] [--all]
      All that use it directly, in the project or in one folder or file. Ask this before you change it. A function of Go that uses
      it twice has one line, the first.
      It is short for `mitos ask <name> --back --direct`. `COMPLETE` is then said of these uses and of this folder.
  mitos ask <name> [--back] [--direct] [--in <folder>] [--use grpc] [--json] [--all]
      What a function, an operation or another named thing reaches. With --back: what reaches it.
      --direct stops after one step. --in shows only what is in a folder.
      The end of a name is enough, such as Server.Get. The wiring is in mitos.toml, or --use names one.
  mitos ask <name> --to <name> [--use grpc] [--json]
      Whether the first leads to the second, with each step of a shortest way. `NO` is said only if no link can be missing.
      A name with a * stands for all that it fits, also in a file that cannot be read.
  mitos rules [--use grpc] [--all]
      Whether the [[rule]] rows of mitos.toml hold.

`run` exits 0 when all passed, 1 when one failed, and 3 when that is not known yet, when more checks can be needed, or when no
check builds or reads what changed.
`checks`, `uses` and `ask` exit 0 when the answer is complete, 3 when it is open, and 1 on an error.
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
  if full == root then return ""
  unless full.startsWith (root ++ "/") do throw (.userError s!"{path} is not in {root}")
  return (full.drop (root.length + 1)).copy

def answer (root base : String) (fs : List String) : IO Reply := do
  let facts ← gather root fs
  let some r := reply facts (← passed root (← treeOf root)) (← usesOf root base facts.changed) | throw (.userError "the search did not pass its check")
  return r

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
      let r ← answer root base fs
      IO.println (if json then r.json.pretty else r.text (if all then 100000 else 10))
      return if r.complete then 0 else 3
  go args [] none false false

structure Options where
  use : List String := []
  back : Bool := false
  to : Option String := none
  json : Bool := false
  all : Bool := false
  base : Option String := none
  /-- Minutes. A tool that agents use ends a call after 10. -/
  wait : Nat := 9
  stop : Bool := false
  before : Option String := none
  direct : Bool := false
  within : Option String := none
  names : List String := []
  deriving Inhabited

partial def options (known : List String) : List String → Options → IO Options
  | [], o => pure o
  | a :: as, o => do
    if a.startsWith "-" && !known.contains a then throw (.userError s!"unknown option {a}")
    match a, as with
    | "--use", u :: as => options known as { o with use := o.use ++ [u] }
    | "--use", [] => throw (.userError "--use needs a name")
    | "--in", f :: as => options known as { o with within := some f }
    | "--direct", _ => options known as { o with direct := true }
    | "--to", t :: as => options known as { o with to := some t }
    | "--base", b :: as => options known as { o with base := some b }
    | "--wait", n :: as => match n.toNat? with
      | some n => options known as { o with wait := n }
      | none => throw (.userError s!"--wait needs a number of minutes, not {n}")
    | "--before", c :: as => options known as { o with before := some c }
    | "--in", [] | "--before", [] | "--to", [] | "--base", [] | "--wait", [] => throw (.userError s!"{a} needs a value")
    | "--stop", _ => options known as { o with stop := true }
    | "--back", _ => options known as { o with back := true }
    | "--json", _ => options known as { o with json := true }
    | "--all", _ => options known as { o with all := true }
    | _, _ => options known as { o with names := o.names ++ [a] }

/-- Why nothing is found under a name. -/
def nothing (w : Wired) (root name : String) : IO String := do
  -- With a reader that read nothing, nobody knows what is there.
  unless w.failed.isEmpty do return s!"it is not known if anything is named {name}: {"; ".intercalate w.failed}"
  -- A file that cannot be read can only have it if its text has each part of the name.
  let parts := (((name.splitOn ":").getLastD "").splitOn "/").flatMap (·.splitOn ".") |>.filter (· != "")
  let mut doubts := []
  let holes := w.graph.ledger.parts.flatMap (·.holes)
  -- The file says more than a group with its names.
  let filed := Std.HashSet.ofList (holes.filterMap fun h => h.src.name?.map fun _ => h.why)
  for h in holes.filter fun h => h.src.name?.isSome || !filed.contains h.why do
    let file := h.src.name?.getD ""
    if doubts.length < 5 && !doubts.contains h.why then
      let text ← (IO.FS.readFile (root / file)).toBaseIO
      if name.contains '*' || (match text with | .ok t => parts.all (hasWord · t) | .error _ => h.src.name?.isNone) then
        doubts := doubts ++ [h.why]
  return "\n".intercalate (s!"nothing is named {name}" :: doubts.map ("  ? " ++ ·))

def which (name : String) (found : List Mitos.State) (all : Bool) : String :=
  "\n".intercalate <| s!"{found.length} things are named {name}. Which one?" ::
    (found.take (if all then found.length else 20)).map (fun s => s!"  {s.point}:{s.name}") ++
    if found.length > 20 && !all then [s!"  … and {found.length - 20} more (--all)"] else []

/-- The reader for Lean gives the name of a file to its commands, such as `#guard`. Nothing uses these, and who imports the
file is no link. So "nothing uses it" would be true and would mislead. In TypeScript an import is a link. -/
def refuseFile (w : Wired) (s : Mitos.State) : IO Unit := do
  if s.name.endsWith ".lean" && w.files.contains s.name && w.read.any (·.names.any (·.2 == s.name)) then
    throw (.userError s!"{s.name} is a file, and who imports it is not followed here. `mitos checks {s.name}` counts the files that import it. \
      Or ask about a name in it")

def askNamed (args : List String) : IO UInt32 := do
  let o ← options ["--use", "--back", "--to", "--direct", "--in", "--json", "--all"] args {}
  let [name] := o.names | throw (.userError "ask takes one name")
  let root ← root
  if o.to.isSome && (o.direct || o.within.isSome) then throw (.userError "--to asks about each way, so --direct and --in do not go with it")
  let folder ← o.within.mapM (fromRoot root)
  let w ← wired root o.use
  let scope : Scope := { at_ := folder.getD "", isFile := folder.any w.files.contains }
  unless w.files.any scope.hasFile do throw (.userError s!"no file of this repository is in {folder.getD ""}")
  let find (n : String) (several : Bool) : IO (List Mitos.State) := do
    match w.find n with
    | [] => throw (.userError (← nothing w root n))
    | [s] => return [s]
    | many => if several && n.contains '*' then return many else throw (.userError (which n many o.all))
  if let some goal := o.to then
    let (starts, goals) := (← find name true, ← find goal true)
    -- Nobody asks if a thing leads to itself, so a pattern stands for the others.
    let (starts, goals) := if let [g] := goals then (starts.filter (· != g), goals)
      else if let [s] := starts then (starts, goals.filter (· != s)) else (starts, goals)
    if let [g] := if o.back then starts else goals then unless (if o.back then name else goal).contains '*' do refuseFile w g
    if starts.isEmpty || goals.isEmpty then throw (.userError s!"{name} and {goal} are the same thing")
    if let some s := starts.find? goals.contains then
      throw (.userError s!"{name} and {goal} both have {s.name}. Ask about names that only one of them has")
    let l ← w.lead name goal starts goals o.back
    let code ← l.code w root
    IO.println (if o.json then l.json.pretty else l.text code (if o.all then 100000 else 5))
    return l.exit
  let [s] ← find name false | return 1
  if o.back then refuseFile w s
  if o.direct then
    let d ← w.direct root s o.back scope
    let code ← if o.json then pure {} else d.code w root
    IO.println (if o.json then d.json.pretty else d.text code (if o.all then 100000 else 10))
    return if d.complete then 0 else 3
  let a ← w.walk s o.back
  let homes ← w.homes root
  let a := { a with within := fun n => scope.at_ == "" || homes.inScope scope n, folder := scope.at_ }
  let code ← if o.json then pure {} else w.code root a
  IO.println (if o.json then a.json.pretty else a.text w.config code (if o.all then 100000 else 10))
  return if a.answer.complete then 0 else 3

def rules (args : List String) : IO UInt32 := do
  let o ← options ["--use", "--all"] args {}
  let w ← wired (← root) o.use
  if w.config.rules.isEmpty then throw (.userError "mitos.toml has no [[rule]]")
  let js ← w.config.rules.mapM w.judge
  for j in js do IO.println (j.text (if o.all then 100000 else 5))
  -- A way that nobody follows can break `never`, and makes `must` no less true.
  if js.any fun j => j.verdict == .holds && !j.rule.never.isEmpty then w.config.notFollowed.forM IO.println
  return if js.any (·.verdict == .broken) then 1 else if js.any (·.verdict == .unknown) then 3 else 0

def run (args : List String) : IO UInt32 := do
  let o ← options ["--base", "--wait", "--stop", "--before"] args {}
  let root ← root
  if o.stop then
    IO.println (if (← stopRuns root) > 0 then "Stopped." else "Nothing runs.")
    dropBefore root
    return 0
  if let some c := o.before then
    unless o.names.isEmpty do throw (.userError "--before takes one command, in quotes")
    return match ← runBefore root (← o.base.getDM (defaultBase root)) c (o.wait * 60000) with | .passed => 0 | .failed => 1 | .unknown => 3
  let (commands, reply) ← if o.names.isEmpty then do
      let base ← o.base.getDM (defaultBase root)
      let fs ← changed root base
      if fs.isEmpty then IO.println "Nothing changed."; return 0
      let r ← answer root base fs
      pure (r.plan.all.map (·.run), some r)
    else pure (o.names, none)
  let more := reply.elim [] fun r => (if r.complete then [] else r.verdict 5) ++ r.unchecked 5
  if commands.isEmpty then
    let stuck := reply.any (!·.stuck.isEmpty)
    IO.println (if stuck then "NOTHING RAN, so nothing is known about these files." else "Nothing ran, because no check of mitos.toml needs these files.")
    for l in more do IO.println l
    return if !stuck && reply.all (·.complete) then 0 else 3
  let v ← runChecks root commands.eraseDups (o.wait * 60000)
  if v == .passed then IO.println s!"PASSED on exactly these files: {commands.eraseDups.length} of {commands.eraseDups.length}."
  for l in more do IO.println l
  return match v with | .passed => if reply.all (·.complete) then 0 else 3 | .failed => 1 | .unknown => 3

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "checks" :: as => checks as
    | "ask" :: as => askNamed as
    | "uses" :: as => askNamed ("--back" :: "--direct" :: as)
    | "rules" :: as => rules as
    | "run" :: as => run as
    | ["run-worker", dir] => work (← root) dir
    | ["setup"] => setup (← root) false; discard <| doctor (← root); return 0
    | ["setup", "--force"] => setup (← root) true; discard <| doctor (← root); return 0
    | ["doctor"] => doctor (← root)
    | ["--help"] | ["help"] | [] => IO.println usage; return 0
    | _ => IO.eprintln usage; return 1
  catch e => IO.eprintln s!"mitos: {e}"; return 1
