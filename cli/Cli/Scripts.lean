module

public import Cli.CiCalls
public import Cli.Shell
public import Cli.Tracked

public section

/-!
# The scripts that CI runs, and the files that they name

From each `run:` of a workflow to the scripts that it names, and on from there. What a command starts is a script, whatever its name
ends in. One in a language other than the shell is searched for paths only.
-/

namespace Cli

structure Scripts where
  /-- Each script that was followed, with the first place that names it. -/
  found : List (String × Spot) := []
  /-- The files that each script names. -/
  names : Std.HashMap String (List (String × Nat)) := {}
  /-- Commands that cannot be read, with the text. -/
  unread : List (Spot × String) := []
  /-- `lake` commands of scripts outside of `.github/`. -/
  uses : List Call := []
  /-- The commands with which a workflow starts a script, whole, to run from the root of the repository. -/
  starts : List (String × Spot × String) := []
  /-- The commands of the steps themselves, by their words. -/
  steps : List (Spot × List String) := []

/-- Variables that the script sets to a program of Lake. That line is read where it stands. -/
private def ofLake (text : String) : List String :=
  (scriptLines text).filterMap fun (_, l) => match l.trimAsciiStart.copy.splitOn "=" with
    | v :: _ :: _ => if (commandsOf l).isEmpty then none else some ("$" ++ v)
    | _ => none

/-- What a command is called, if a part of that is in a variable and it does not end in the name of a script. -/
private def hidden (fs : Files) (file : String) (vars : List String) (c : ShellCommand) : Option String :=
  let loose (w : String) (anywhere : Bool := true) :=
    -- The shell reads no variable in single quotes, and `shell` leaves the first of them in the word.
    let open_ := (w.takeWhile (· != '\'')).copy
    (open_.startsWith "$" || anywhere && open_.contains '$') && !vars.contains w &&
    -- The script itself, or what its caller gives it, which is written where it is called.
    !(w.startsWith "$@" || w.startsWith "$*" || (w.length == 2 && (w.drop 1).all Char.isDigit)) &&
    (fs.program [] file w).isEmpty && !(pathsIn w).any fun (p, part) => (fs.find file p part).any scriptFile
  match started c.words with
  | [] => none
  | w :: ws =>
    let show_ := some (((" ".intercalate (w :: ws)).splitOn "\n").headD "")
    let given := ws.any fun a => a == "-" || a == "-c"
    let args := ws.filter (!·.startsWith "-")
    if loose w then show_
    else if ["bash", "sh", "eval", "source", ".", "python3", "lake"].contains w && !(w == "python3" && given) &&
      -- The text of a command can have a variable in it. Only its beginning says what runs.
      args.head?.any (loose · (anywhere := !given && w != "eval")) then show_
    else none

/-- The same for a command that runs in the folder `dir`. -/
private def Files.from_ (fs : Files) (dir file path : String) (part : Bool) : List String :=
  if dir != "" && !part && !path.startsWith "/" && fs.all.contains (join dir path) then [join dir path] else fs.find file path part

/-- The scripts that a step starts. One with a value that only CI knows is not whole. -/
private def Files.drafts (fs : Files) (file : String) (step : Step) : List (String × Spot × String) := Id.run do
  let mut dir := step.dir
  let mut out : List (String × Spot × String) := []
  for (n, l) in scriptLines step.run do
    let (ps, next) := pieces dir l
    dir := next
    for p in ps.filter (·.sure) do
      let words : List String := p.words.dropWhile fun w => before w && !assigned w
      let script? := match words.dropWhile before with
        | w :: ws => if interpreters.contains w then ws.find? (fun (a : String) => !a.startsWith "-") else if w.contains '/' then some w else none
        | [] => none
      let text := " ".intercalate words
      if let some [f] := script?.map fun w => fs.program [p.dir] file (unquote w) then
        let text := if p.dir == "" then text else s!"cd {p.dir} && {text}"
        if !ciOnly text then out := out ++ [(f, ⟨file, step.line + n - 1⟩, text)]
  return out

/-- Follow every script, from these places on. -/
partial def follow (root : String) (fs : Files) (starts : List (String × Spot)) (workflows : List String) : IO Scripts := do
  let mut out : Scripts := {}
  let mut todo := starts
  -- A workflow gives its scripts, a script gives itself.
  let look (file : String) (offset : Nat) (dir text : String) (out : Scripts) : Scripts × List (String × Spot) := Id.run do
    let mut out := out
    let mut named := #[]
    let isShell := ofCi file || workflows.contains file || shellText file text
    let started := if isShell then (fs.startedBy dir file text).filter (·.1 != file) else []
    for (f, n) in started do named := named.push (f, n + offset)
    for (n, l) in scriptLines text do
      for (p, part) in pathsIn l do
        for f in fs.from_ dir file p part do if f != file then named := named.push (f, n + offset)
    -- `callsOfCi` has read the other ones.
    if !workflows.contains file && !(file.startsWith ".github/" && file.endsWith ".sh") && isShell then out := { out with uses := out.uses ++ callsOfText file false 1 "" text }
    if isShell then
      let vars := ofLake text
      let (commands, lost) := shellAll text
      out := { out with unread := out.unread ++ lost.map fun (n, t) => (⟨file, n + offset⟩, t) }
      for c in commands do
        if let some t := hidden fs file vars c then out := { out with unread := out.unread ++ [(⟨file, c.line + offset⟩, t)] }
    else
      for (n, l) in scriptLines text do
        if ["\"lake\"", "'lake'", "\"lake ", "'lake "].any fun q => (l.splitOn q).length > 1 then
          out := { out with unread := out.unread ++ [(⟨file, n⟩, l.trimAscii.copy)] }
    out := { out with names := out.names.insert file (out.names.getD file [] ++ named.toList) }
    return (out, (named.toList.filter fun (f, _) => scriptFile f || started.any (·.1 == f)).map fun (f, n) => (f, ⟨file, n⟩))
  for w in workflows do
    let es := yaml (← IO.FS.readFile s!"{root}/{w}")
    out := { out with unread := out.unread ++ (es.filter (·.closed)).map fun e => (⟨w, e.line⟩, e.value) }
    for step in runsOf es do
      let (o, more) := look w (step.line - 1) step.dir step.run out
      out := { o with starts := o.starts ++ fs.drafts w step
                      steps := o.steps ++ (shell step.run).map fun c => (⟨w, c.line + step.line - 1⟩, started c.words) }
      todo := todo ++ more
  let rec go (todo : List (String × Spot)) (seen : Std.HashSet String) (out : Scripts) : IO Scripts := do
    match todo with
    | [] => return out
    | (f, at_) :: rest =>
      if seen.contains f then go rest seen out else
      let out := { out with found := out.found ++ [(f, at_)] }
      if testFile f then go rest (seen.insert f) out else
      let (out, more) := look f 0 "" (← IO.FS.readFile s!"{root}/{f}") out
      go (rest ++ more) (seen.insert f) out
  go todo ∅ out

/-- All files that a script names, also through others, each with the place that names it. -/
partial def Scripts.reach (s : Scripts) (from_ : List String) : List (String × Spot) :=
  go from_ (Std.HashSet.ofList from_) #[]
where
  go (todo : List String) (seen : Std.HashSet String) (out : Array (String × Spot)) : List (String × Spot) :=
    match todo with
    | [] => out.toList
    | f :: rest =>
      let new := (s.names.getD f []).filter (!seen.contains ·.1)
      let new := new.foldl (init := ([] : List (String × Nat))) (fun a x => if a.any (·.1 == x.1) then a else x :: a) |>.reverse
      go (rest ++ new.map (·.1)) (seen.insertMany (new.map (·.1))) (out ++ (new.map fun (g, n) => (g, ⟨f, n⟩)).toArray)

end Cli
