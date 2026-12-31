module

public import Cli.Repo

public section

/-!
# The words of a command line
-/

namespace Cli.Commands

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
  before : Option String := none
  direct : Bool := false
  within : Option String := none
  signature : Bool := false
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
    | "--signature", _ => options known as { o with signature := true }
    | "--direct", _ => options known as { o with direct := true }
    | "--to", t :: as => options known as { o with to := some t }
    | "--base", b :: as => options known as { o with base := some b }
    | "--wait", n :: as => match n.toNat? with
      | some n => options known as { o with wait := n }
      | none => throw (.userError s!"--wait needs a number of minutes, not {n}")
    | "--before", c :: as => options known as { o with before := some c }
    | "--in", [] | "--before", [] | "--to", [] | "--base", [] | "--wait", [] => throw (.userError s!"{a} needs a value")
    | "--force", _ => options known as { o with force := true }
    | "--stop", _ => options known as { o with stop := true }
    | "--back", _ => options known as { o with back := true }
    | "--json", _ => options known as { o with json := true }
    | "--all", _ => options known as { o with all := true }
    | _, _ => options known as { o with names := o.names ++ [a] }

end Cli.Commands
