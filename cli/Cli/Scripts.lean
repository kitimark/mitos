module

public import Cli.Ci
public import Cli.Shell
public import Std.Data.HashMap
public import Std.Data.HashSet
meta import Cli.Repo

public section

/-!
# The scripts that CI runs, and the files that they name

From each `run:` of a workflow to the scripts that it names, and on from there. A script in a language other than the
shell is searched for paths only.
-/

set_option autoImplicit false

namespace Cli

/-- Where a script or a command is. -/
structure Spot where
  file : String
  line : Nat
  deriving BEq, Repr, Inhabited

def Spot.text (s : Spot) : String := s!"{s.file}:{s.line}"

private def shellFile (f : String) : Bool := f.endsWith ".sh" || f.endsWith ".bash"
def scriptFile (f : String) : Bool := shellFile f || f.endsWith ".py"
/-- The commands in the tests of a script are made up. -/
def testFile (f : String) : Bool := (f.splitOn ".test.").length > 1

/-- The paths on a line. One after a variable has only its end, and is marked. -/
def pathsIn (l : String) : List (String × Bool) := Id.run do
  let mut out := #[]
  let mut w := ""
  let mut before := ' '
  let mut last := ' '
  for c in l.toList ++ [' '] do
    if c.isAlphanum || "_-./@+".contains c then
      if w == "" then before := last
      w := w.push c
    else
      let w' := (w.dropEndWhile fun (c : Char) => c == '.').copy
      if before == '$' then
        -- `$dir/a.sh`: what is before the first slash is the name of the variable.
        match w'.splitOn "/" with
        | _ :: rest@(_ :: _) => out := out.push ("/".intercalate rest, true)
        | _ => pure ()
      else if w' != "" then
        if (before == '}' || before == ')') && w'.startsWith "/" then out := out.push ((w'.drop 1).copy, true) else out := out.push (w', false)
      w := ""
    last := c
  return out.toList.filter fun (p, _) => (p.splitOn ".").length > 1

#guard pathsIn "bash \"$here/a.sh\" ./b/c.py ${x}/../d.sh e." == [("a.sh", true), ("./b/c.py", false), ("../d.sh", true)]

/-- Lines without comments, and with those that go on after a `\` put together. -/
def scriptLines (text : String) : List (Nat × String) := Id.run do
  let mut out := #[]
  let mut n := 0
  let mut start := 0
  let mut held := ""
  for l in text.splitOn "\n" do
    n := n + 1
    if held == "" then
      if l.trimAsciiStart.startsWith "#" then continue
      start := n
    if l.endsWith "\\" then held := held ++ l.dropEnd 1 ++ " " else
      out := out.push (start, held ++ l)
      held := ""
  return out.toList

/-- The scripts in the `run:` keys of a workflow or an action, each with the line before its first one. -/
def runsOf (text : String) : List (Nat × String) := Id.run do
  let indent (l : String) := l.length - l.trimAsciiStart.copy.length
  let mut out := #[]
  let mut block : Option (Nat × Nat × List String) := none
  let mut n := 0
  -- The keys around a line, the inner one first. `run` is also the name of an output of a job.
  let mut keys : List (Nat × String) := []
  for l in text.splitOn "\n" do
    n := n + 1
    if let some (i, start, ls) := block then
      if l.trimAscii == "" || indent l > i then block := some (i, start, l :: ls); continue
      out := out.push (start, "\n".intercalate ls.reverse)
      block := none
    let (i, rest) := match l.trimAsciiStart.copy.splitOn "run:" with
      | "" :: r => (indent l, some ("run:".intercalate r))
      | "- " :: r => (indent l + 2, some ("run:".intercalate r))
      | _ => (0, none)
    if l.trimAscii != "" && !l.trimAsciiStart.startsWith "#" then
      keys := keys.dropWhile fun k => k.1 > indent l || k.1 == indent l && !l.trimAsciiStart.startsWith "-"
      if !l.trimAsciiStart.startsWith "-" then keys := (indent l, l.trimAscii.copy) :: keys
    if let some rest := rest then
      unless keys.any (·.2 == "steps:") do continue
      let rest := rest.trimAscii.copy
      if rest.startsWith "|" || rest.startsWith ">" then block := some (i, n, []) else out := out.push (n - 1, rest)
  if let some (_, start, ls) := block then out := out.push (start, "\n".intercalate ls.reverse)
  return out.toList

#guard runsOf "steps:\n- run: x" == [(1, "x")]
#guard runsOf "o:\n  run: w\nsteps:\n  - run: x\n  - name: y\n    run: |\n      p\n\n      q\n  - z: 1" == [(3, "x"), (6, "      p\n\n      q")]

structure Files where
  all : Std.HashSet String
  /-- Scripts by the last part of their path. -/
  scripts : Std.HashMap String (List String)

def Files.of (fs : List String) : Files where
  all := Std.HashSet.ofList fs
  scripts := (fs.filter scriptFile).foldl (init := ∅) fun m f =>
    let base := (f.splitOn "/").getLast!
    m.insert base (f :: m.getD base [])

/-- The tracked file that a path in `file` means: from the root, from its own folder, or the only script with that end. -/
def Files.find (fs : Files) (file path : String) (part : Bool) : Option String :=
  let own := join ("/".intercalate (file.splitOn "/").dropLast) path
  if !part && fs.all.contains (clean path) && !path.startsWith "/" then some (clean path)
  else if (part || path.contains '/') && fs.all.contains own then some own
  else if part && fs.all.contains (clean path) then some (clean path)
  else if scriptFile path then
    match (fs.scripts.getD (path.splitOn "/").getLast! []).filter fun s => s == clean path || s.endsWith ("/" ++ clean path) with
    | [s] => some s
    | _ => none
  else none

structure Scripts where
  /-- Each script that was followed, with the first place that names it. -/
  found : List (String × Spot) := []
  /-- The files that each script names. -/
  names : Std.HashMap String (List (String × Nat)) := {}
  /-- Commands that cannot be read, with the text. -/
  unread : List (Spot × String) := []
  /-- `lake` commands of scripts outside of `.github/`. -/
  uses : List Use := []

/-- Variables that the script sets to a program of Lake. That line is read where it stands. -/
private def ofLake (text : String) : List String :=
  (scriptLines text).filterMap fun (_, l) => match l.trimAsciiStart.copy.splitOn "=" with
    | v :: _ :: _ => if (commandsOf l).isEmpty then none else some ("$" ++ v)
    | _ => none

/-- What a command is called, if that is in a variable and does not end in the name of a script. -/
private def hidden (fs : Files) (file : String) (vars : List String) (c : ShellCommand) : Option String :=
  let loose (w : String) := w.startsWith "$" && !vars.contains w &&
    -- The script itself, or what its caller gives it, which is written where it is called.
    !(w.startsWith "$@" || w.startsWith "$*" || (w.length == 2 && (w.drop 1).all Char.isDigit)) &&
    !(pathsIn w).any fun (p, part) => (fs.find file p part).any scriptFile
  let given := c.words.tail.any fun a => a == "-" || a == "-c"
  let args := c.words.tail.filter (!·.startsWith "-")
  let show_ := some (((" ".intercalate c.words).splitOn "\n").headD "")
  match c.words.head? with
  | none => none
  | some w =>
    if loose w then show_
    else if ["bash", "sh", "eval", "source", ".", "python3", "lake"].contains w && !(w == "python3" && given) && args.head?.any loose then show_
    else none

/-- Follow every script, from these places on. -/
partial def follow (root : String) (fs : Files) (starts : List (String × Spot)) (workflows : List String) : IO Scripts := do
  let mut out : Scripts := {}
  let mut todo := starts
  -- A workflow gives its scripts, a script gives itself.
  let look (file : String) (offset : Nat) (text : String) (out : Scripts) : Scripts × List (String × Spot) := Id.run do
    let mut out := out
    let mut named := #[]
    for (n, l) in scriptLines text do
      for (p, part) in pathsIn l do
        if let some f := fs.find file p part then if f != file then named := named.push (f, n + offset)
      if !file.startsWith ".github/" && shellFile file then
        out := { out with uses := out.uses ++ (commandsOf l).map (⟨·, file, n + offset⟩) }
    if !file.endsWith ".py" then
      let vars := ofLake text
      for c in shell text do
        if let some t := hidden fs file vars c then out := { out with unread := out.unread ++ [(⟨file, c.line + offset⟩, t)] }
    else
      for (n, l) in scriptLines text do
        if ["\"lake\"", "'lake'"].any fun q => (l.splitOn q).length > 1 then
          out := { out with unread := out.unread ++ [(⟨file, n⟩, l.trimAscii.copy)] }
    out := { out with names := out.names.insert file (out.names.getD file [] ++ named.toList) }
    return (out, (named.toList.filter fun (f, _) => scriptFile f).map fun (f, n) => (f, ⟨file, n⟩))
  for w in workflows do
    for (offset, text) in runsOf (← IO.FS.readFile s!"{root}/{w}") do
      let (o, more) := look w offset text out
      out := o
      todo := todo ++ more
  let rec go (todo : List (String × Spot)) (seen : Std.HashSet String) (out : Scripts) : IO Scripts := do
    match todo with
    | [] => return out
    | (f, at_) :: rest =>
      if seen.contains f then go rest seen out else
      let out := { out with found := out.found ++ [(f, at_)] }
      if testFile f then go rest (seen.insert f) out else
      let (out, more) := look f 0 (← IO.FS.readFile s!"{root}/{f}") out
      go (rest ++ more) (seen.insert f) out
  go todo ∅ out

def ofCi (f : String) : Bool := f.startsWith ".github/" && (f.endsWith ".yml" || f.endsWith ".yaml")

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
