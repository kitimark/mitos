module

public import Cli.Facts

public section

/-!
# Setting up a project
-/

set_option autoImplicit false

namespace Cli

/-- The skills for agents. Each has one job, so that an agent loads only the one that it needs. -/
def skills : List (String × String) :=
  [("mitos-checks", include_str "../skills/mitos-checks/SKILL.md"),
   ("mitos-ask", include_str "../skills/mitos-ask/SKILL.md"),
   ("mitos-setup", include_str "../skills/mitos-setup/SKILL.md")]

/-- Write a file, but never over a different one unless told to. -/
def place (root path text : String) (force : Bool) : IO Bool := do
  let full : System.FilePath := s!"{root}/{path}"
  if ← full.pathExists then
    if (← IO.FS.readFile full) == text then IO.println s!"  same     {path}"; return true
    unless force do IO.println s!"  kept     {path} (it differs. --force replaces it)"; return false
  if let some d := full.parent then IO.FS.createDirAll d
  IO.FS.writeFile full text
  IO.println s!"  written  {path}"
  return true

def setup (root : String) (force : Bool) : IO Unit := do
  let f ← gather root []
  -- A table that a person improved is never replaced.
  if !f.written then discard <| place root "mitos.toml" f.table.toToml false
  else IO.println "  kept     mitos.toml"
  let dirs := [".claude/skills"] ++ (if ← System.FilePath.pathExists s!"{root}/.agents" then [".agents/skills"] else [])
  for d in dirs do for (name, text) in skills do discard <| place root s!"{d}/{name}/SKILL.md" text force

/-- What the tool cannot see in this project. -/
def doctor (root : String) : IO UInt32 := do
  let f ← gather root []
  let v := (← sh "lean" #["--version"] root).trimAscii
  IO.println s!"{v}"
  IO.println s!"{f.packages.length} Lake packages, {f.headers.length} Lean files, {f.table.checks.length} checks{if f.written then "" else " (no mitos.toml, so they are drafted from CI)"}"
  let holes := (f.ledger.reports.flatMap (·.holes)).map (·.why)
  unless holes.isEmpty do
    IO.println s!"Each of these opens every answer:"
    for h in holes do IO.println s!"  ? {h}"
    -- An agent does not see this skill by itself.
    let how := ".claude/skills/mitos-setup/SKILL.md"
    if ← System.FilePath.pathExists s!"{root}/{how}" then IO.println s!"How to repair mitos.toml: {how}"
  -- Everything that a check compiles, from its roots down.
  let down := (f.ledger.links.filter (·.rel == "imports")).foldl (init := (∅ : Std.HashMap String (List String)))
    fun m l => let k := l.src.headD ""; m.insert k (l.dst.headD "" :: m.getD k [])
  let mut seen : FileSet := ∅
  let mut todo := (f.ledger.links.filter (·.rel == "builds")).map (·.dst.headD "")
  while !todo.isEmpty do
    match todo with
    | [] => break
    | x :: xs =>
      todo := xs
      if !seen.contains x then
        seen := seen.insert x
        todo := down.getD x [] ++ todo
  let dead := f.headers.map (·.file) |>.filter fun x => !seen.contains x && !f.table.skip.any (globMatch · x)
  if dead.isEmpty then IO.println "Every Lean file is built by some check." else
    IO.println s!"No check builds {dead.length} Lean files:"
    for x in dead.take 30 do IO.println s!"  ! {x}"
    if dead.length > 30 then IO.println s!"  … and {dead.length - 30} more"
  return if holes.isEmpty then 0 else 1

end Cli
