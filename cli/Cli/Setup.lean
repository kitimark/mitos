module

public import Cli.Config
public import Cli.Facts
public import Cli.Passed
public import Cli.Reader

public section

/-!
# Setting up a project
-/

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

/-- A program that reads a language, and what has no answer without it. -/
structure Tool where
  command : String
  version : String
  stops : String
  /-- What `sh` does not say by itself. -/
  install : String := ""

def leanTool : Tool := ⟨"lean", "--version", "`mitos checks` and `mitos ask --use lean`", ""⟩
def goTool : Tool := ⟨"go", "version", "`mitos ask --use grpc`", "Install Go (https://go.dev/dl), or add it to PATH."⟩

/-- Print the version, or what stays without an answer. -/
def Tool.found (t : Tool) (root : String) : IO Bool := do
  try IO.println (← sh t.command #[t.version] root).trimAscii; return true
  catch e =>
    IO.println s!"`{t.command}` does not run here, so {t.stops} cannot answer:\n  ? {e}"
    if t.install != "" then IO.println s!"  {t.install}"
    return false

/-- Whether the repository has Lean code that some command would need `lean` for. -/
def hasLean (onDisk : List String) : Bool :=
  onDisk.any fun f => ["lean-toolchain", "lakefile.toml", "lakefile.lean"].contains (f.splitOn "/").getLast!

/-- What the reader for Go could and could not read. The answer is kept, so the first question after it is fast. -/
def doctorGo (root : String) (onDisk : List String) : IO Bool := do
  let some r := readers.find? (·.name == "go") | return true
  unless ← goTool.found root do return false
  let f ← r.read root (← treeOf root) onDisk []
  if let some why := f.failed then
    IO.println s!"Go could not be read, so {goTool.stops} cannot answer:\n  ? {why}"
    return false
  let size (xs : List String) := (Std.HashSet.ofList xs).size
  let operations := (f.links.filter fun l => l.rel == "sends" || l.rel == "serves").map (·.dst.headD "")
  IO.println s!"{many (size (f.reports.map (·.unit))) "Go module"}, {size (f.names.map (·.2))} functions and variables, {many (size operations) "gRPC operation"}"
  let holes := alike ((f.reports.flatMap (·.holes)).map (·.why)).eraseDups
  if holes.isEmpty then IO.println "All of the Go code could be read, without its tests." else
    IO.println "This Go code could not be read. An answer that can depend on it is open:"
    for h in holes.take 20 do IO.println s!"  ? {h}"
    if holes.length > 20 then IO.println s!"  … and {holes.length - 20} more"
  return true

/-- What the tool cannot see in this project. Only the languages that the project has need their tools. -/
def doctor (root : String) : IO UInt32 := do
  let onDisk ← files root
  let lean := hasLean onDisk
  let file := s!"{root}/mitos.toml"
  let config ← if ← System.FilePath.pathExists file then Config.load "mitos.toml" (← IO.FS.readFile file) else pure {}
  -- A Lean project can have a small Go program that nobody asks about.
  let go := onDisk.any (fun f => (f.splitOn "/").getLast! == "go.mod") && (!lean || config.readers.contains "go")
  let goRead ← if go then doctorGo root onDisk else pure true
  if lean then unless ← leanTool.found root do return 1
  let f ← gather root []
  let sizes := if lean then s!"{many f.packages.length "Lake package"}, {many f.headers.length "Lean file"}, " else ""
  IO.println s!"{sizes}{many f.table.checks.length "check"}{if f.written then "" else " (no mitos.toml, so they are drafted from CI)"}"
  let holes := (f.ledger.reports.flatMap (·.holes)).map (·.why)
  unless holes.isEmpty do
    IO.println "Each of these opens every answer of `mitos checks`:"
    for h in holes do IO.println s!"  ? {h}"
    -- An agent does not see this skill by itself.
    let how := ".claude/skills/mitos-setup/SKILL.md"
    if ← System.FilePath.pathExists s!"{root}/{how}" then IO.println s!"How to repair mitos.toml: {how}"
  let code : UInt32 := if holes.isEmpty && goRead then 0 else 1
  if !lean then return code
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
  return code

end Cli
