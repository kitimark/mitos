module

public import Cli.Around
public import Cli.Commands.Options
public import Cli.Show
public import Cli.Look
public import Cli.Passed

public section

/-!
# `mitos checks`
-/

namespace Cli.Commands

/-- On the main branch itself, a commit is no change. So it says with what it compared. -/
def unchanged (base : String) : String := s!"Nothing changed. This compared the files with {base}. `--base` names another branch or commit."

def answer (root base : String) (fs : List String) : IO Reply := do
  let facts ← gather root fs
  let some r := reply facts (← passed root (← nameOf root).1 (← envName root [])) (← usesOf root base facts.changed) | throw (.userError "the search did not pass its check")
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
      -- With files, the base only decides what comes first.
      let base ← base.getDM (if fs.isEmpty then defaultBase root else try defaultBase root catch _ => pure "HEAD")
      let fs ← if fs.isEmpty then changed root base else pure fs
      if fs.isEmpty then IO.println (unchanged base); return 0
      let r ← answer root base fs
      IO.println (if json then r.json.pretty else r.text (if all then 100000 else 10))
      return if r.complete then 0 else 3
  go args [] none false false

end Cli.Commands
