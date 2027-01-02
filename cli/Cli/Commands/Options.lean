module

public import Cli.Commands.Help
public import Cli.Repo

public section

/-!
# The words of a command line
-/

namespace Cli.Commands

/-- A path as the user wrote it, from the root of the repository. -/
def fromRoot (root path : String) : IO String := do
  let here ← IO.currentDir
  -- Answers write paths from the root. So one that is not here and is there means that.
  if !path.startsWith "/" && !(← System.FilePath.pathExists path) && (← System.FilePath.pathExists s!"{root}/{path}") then return clean path
  let full := if path.startsWith "/" then path else here.toString ++ "/" ++ path
  let full := "/" ++ clean full
  -- Git resolves links in the name of the root, so the folder has to be resolved too.
  let full ← if let some dir := (full : System.FilePath).parent then
      if ← dir.pathExists then pure ((← IO.FS.realPath dir) / ((full : System.FilePath).fileName.getD "")).toString else pure full
    else pure full
  if full == root then return ""
  unless full.startsWith (root ++ "/") do throw (.userError s!"{path} is not in {root}")
  return (full.drop (root.length + 1)).copy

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
  force : Bool := false
  agents : Bool := false
  before : Option String := none
  direct : Bool := false
  within : List String := []
  signature : Bool := false
  /-- The languages to read, and no other. None means all that are here. -/
  lang : List String := []
  /-- The form of the answer: `text`, `name`, `line` or `json`. -/
  form : String := "text"
  /-- At most so many lines. -/
  max : Option Nat := none
  /-- Where to start. -/
  from_ : List String := []
  names : List String := []
  deriving Inhabited

/-- The words after `mitos <command>`. Its help says which options it has. `also` are more, for a command that has its own answer to them. -/
partial def options (command : String) (args : List String) (o : Options := {}) (also : List String := []) : IO Options :=
  go (((commands.find? (·.name == command)).map (·.options)).getD [] ++ also) args o
where
  go (known : List String) : List String → Options → IO Options
  | [], o => pure o
  | a :: as, o => do
    -- A `-` stands for standard input.
    if a.startsWith "-" && a != "-" && !known.contains a then throw (.userError (unknownOption command a))
    match a, as with
    | "--use", u :: as => go known as { o with use := o.use ++ [u] }
    | "--use", [] => throw (.userError "--use needs a name")
    | "--lang", l :: as => go known as { o with lang := o.lang ++ [l] }
    | "-o", f :: as =>
      unless ["text", "name", "line", "json"].contains f do throw (.userError s!"-o takes name, line or json, not {f}")
      go known as { o with form := f, json := f == "json" }
    | "--max", n :: as => match n.toNat? with
      | some n => go known as { o with max := some n }
      | none => throw (.userError s!"--max needs a number of lines, not {n}")
    | "--lang", [] | "-o", [] | "--max", [] => throw (.userError s!"{a} needs a value")
    | "--from", f :: as => go known as { o with from_ := o.from_ ++ [f] }
    | "--from", [] => throw (.userError "--from needs a name")
    | "--in", f :: as => go known as { o with within := o.within ++ [f] }
    | "--signature", _ => go known as { o with signature := true }
    | "--direct", _ => go known as { o with direct := true }
    | "--to", t :: as => go known as { o with to := some t }
    | "--base", b :: as => go known as { o with base := some b }
    | "--wait", n :: as => match n.toNat? with
      | some n => go known as { o with wait := n }
      | none => throw (.userError s!"--wait needs a number of minutes, not {n}")
    | "--before", c :: as => go known as { o with before := some c }
    | "--in", [] | "--before", [] | "--to", [] | "--base", [] | "--wait", [] => throw (.userError s!"{a} needs a value")
    | "--force", _ => go known as { o with force := true }
    | "--agents", _ => go known as { o with agents := true }
    | "--stop", _ => go known as { o with stop := true }
    | "--back", _ => go known as { o with back := true }
    | "--json", _ => go known as { o with json := true, form := "json" }
    | "--all", _ => go known as { o with all := true }
    | _, _ => go known as { o with names := o.names ++ [a] }

end Cli.Commands
