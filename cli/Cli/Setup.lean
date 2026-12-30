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

/-- Whether the repository has a file that turns this reader on. -/
def reads (onDisk : List String) (reader : String) : Bool :=
  readers.any fun r => r.name == reader && onDisk.any (named r)

/-- Whether the repository has Lean code that some command would need `lean` for. -/
def hasLean (onDisk : List String) : Bool :=
  onDisk.any fun f => ["lean-toolchain", "lakefile.toml", "lakefile.lean"].contains (f.splitOn "/").getLast!

/-- Whether a `go.mod` asks for gRPC itself, and not only through something else. -/
def needsGrpc (goMod : String) : Bool :=
  (goMod.splitOn "\n").any fun l =>
    let ws := (l.replace "\t" " ").splitOn " " |>.filter (· != "")
    (if ws.head? == some "require" then ws.drop 1 else ws).head? == some "google.golang.org/grpc" && !ws.contains "indirect"

/-- The wirings for the languages and protocols that are there. -/
def usesFor (root : String) (onDisk : List String) : IO (List String) := do
  let mods ← (onDisk.filter fun f => (f.splitOn "/").getLast! == "go.mod").mapM fun f => IO.FS.readFile s!"{root}/{f}"
  -- `grpc` also follows Go code without gRPC. In a Lean project a small Go program is no reason for each question to need Go.
  let grpc := reads onDisk "go" && (!hasLean onDisk || mods.any needsGrpc) || reads onDisk "ts" && !hasLean onDisk
  return (if reads onDisk "lean" then ["lean"] else []) ++ if grpc then ["grpc"] else []

/-- The first `mitos.toml`. A list of checks is drafted only where Lake says what each of them builds. -/
def draft (f : Facts) (uses : List String) (go : Bool) : String :=
  let ask := if uses.isEmpty then "# Mitos reads Go, Lean, TypeScript and JavaScript, and none of them is here. `mitos ask` needs a [[wire]] and an extension of your own.\n" else
    "# What `mitos ask` follows, so that no question needs `--use`:\n" ++
    (if uses.contains "lean" then "# lean     which Lean declaration uses which. Build the project first\n" else "") ++
    (if uses.contains "grpc" then "# grpc     which function of Go, TypeScript or JavaScript uses which, and gRPC from a call to the code that serves it\n" else "") ++
    s!"use = [{", ".intercalate (uses.map fun u => s!"\"{u}\"")}]\n"
  let build := if go then "the build of Go" else "the build of this project"
  if !f.packages.isEmpty then
    ask ++ (if go then s!"\n# `mitos checks` follows Lake and not {build}.\n\n" else "\n") ++ f.table.toToml
  else ask ++ s!"
# `mitos checks` does not follow {build}, so there is no list of checks here and its answers stay open.
# To use it, write a row like this for each check, and then delete `draft = true`:
#
#   [[check]]
#   run = \"{if go then "go test ./..." else "make test"}\"
#   when = \"every pull request\"
#   reads = [\"{if go then "**/*.go\", \"**/go.mod" else "src/**"}\"]    # the files that can change its result
draft = true
skip = []    # files that need no check, such as \"docs/\"
ignore = []  # scripts of CI that check nothing
"

/-- `asked` are names of `--use`. They are written too, also if the draft would leave the language out. -/
def setup (root : String) (force : Bool) (asked : List String := []) : IO Unit := do
  let mut more := []
  for u in asked do
    let some n := wiringOf u | throw (.userError s!"--use names {u}. Mitos has {wirings}")
    more := more ++ [n]
  let f ← gather root []
  -- A table that a person improved is never replaced.
  let onDisk ← files root
  if !f.written then discard <| place root "mitos.toml" (draft f ((← usesFor root onDisk) ++ more).eraseDups (reads onDisk "go")) false
  else
    IO.println "  kept     mitos.toml"
    let has := (← Config.load "mitos.toml" (← IO.FS.readFile s!"{root}/mitos.toml")).uses.filterMap wiringOf
    for u in more.eraseDups do unless has.contains u do IO.println s!"           It has no \"{u}\" in `use`. Add it there"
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
def nodeTool : Tool := ⟨"node", "--version", "`mitos ask --use grpc` about TypeScript and JavaScript", "Install Node.js 20 or newer (https://nodejs.org), or add it to PATH."⟩

/-- Print the version, or what stays without an answer. -/
def Tool.found (t : Tool) (root : String) : IO Bool := do
  try IO.println (← sh t.command #[t.version] root).trimAscii; return true
  catch e =>
    IO.println s!"`{t.command}` does not run here, so {t.stops} cannot answer:\n  ? {e}"
    if t.install != "" then IO.println s!"  {t.install}"
    return false

/-- How many files of each language a reader of TypeScript read. -/
def filesRead (f : Found) : String :=
  let files := (Std.HashSet.ofList (f.homes.toList.map (·.2))).toList
  let (js, others) := files.partition fun x => [".js", ".mjs", ".cjs", ".jsx"].any (x.endsWith ·)
  let ts := others.filter fun x => [".ts", ".mts", ".cts", ".tsx"].any (x.endsWith ·)
  " and ".intercalate <| (if ts.isEmpty then [] else [many ts.length "file" ++ " of TypeScript"]) ++ if js.isEmpty then [] else [many js.length "file" ++ " of JavaScript"]

/-- What the reader of a language could and could not read. The answer is kept, so the first question after it is fast. -/
def doctorCode (root : String) (onDisk : List String) (reader language without : String) (tool : Tool) (read : Found → String) : IO Bool := do
  let some r := readers.find? (·.name == reader) | return true
  let there ← tool.found root
  let f ← r.read root (← treeOf root) onDisk []
  if let some why := f.failed then
    if there then IO.println s!"{language} could not be read, so {tool.stops} cannot answer:\n  ? {why}"
    -- A few files of JavaScript next to a program in Go. Nothing of that program depends on them.
    if f.parts.isEmpty then IO.println "No other answer depends on it, because nothing there has to do with gRPC."
    return f.parts.isEmpty
  let size (xs : List String) := (Std.HashSet.ofList xs).size
  let operations := (f.links.filter fun l => l.rel == "sends" || l.rel == "serves").map (·.dst)
  IO.println s!"{read f}, {size (f.names.map (·.2))} functions and variables, {many (size operations) "gRPC operation"}"
  let holes := alike (f.holes.map (·.why)).eraseDups
  if holes.isEmpty then IO.println s!"All of the {language} code could be read{without}." else
    IO.println s!"This {language} code could not be read. An answer that can depend on it is open:"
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
  let go := reads onDisk "go" && (!lean || config.readers.contains "go")
  let modules (f : Found) := many (f.parts.map (·.unit)).eraseDups.length "Go module"
  let goRead ← if go then doctorCode root onDisk "go" "Go" ", without its tests" goTool modules else pure true
  let ts := reads onDisk "ts" && (!lean || config.readers.contains "ts")
  let tsRead ← if ts then doctorCode root onDisk "ts" "TypeScript and JavaScript" "" nodeTool filesRead else pure true
  let codeRead := goRead && tsRead
  if lean then unless ← leanTool.found root do return 1
  let f ← gather root []
  if f.written && f.packages.isEmpty && f.table.checks.isEmpty then
    IO.println "`mitos checks` does not follow the build of this project, and mitos.toml lists no check, so its answers stay open."
    return if codeRead then 0 else 1
  let sizes := if lean then s!"{many f.packages.length "Lake package"}, {many f.headers.length "Lean file"}, " else ""
  IO.println s!"{sizes}{many f.table.checks.length "check"}{if f.written then "" else " (no mitos.toml, so they are drafted from CI)"}"
  let holes := ((f.ledger.parts.flatMap (·.holes)).map (·.why)).eraseDups
  unless holes.isEmpty do
    IO.println "Each of these opens every answer of `mitos checks`:"
    for h in holes do IO.println s!"  ? {h}"
    -- An agent does not see this skill by itself.
    let how := ".claude/skills/mitos-setup/SKILL.md"
    if ← System.FilePath.pathExists s!"{root}/{how}" then IO.println s!"How to repair mitos.toml: {how}"
  let code : UInt32 := if holes.isEmpty && codeRead then 0 else 1
  if !lean then return code
  -- Everything that a check compiles, from its roots down.
  let down := (f.ledger.links.filter (·.rel == "imports")).foldl (init := (∅ : Std.HashMap String (List String)))
    fun m l => m.insert l.src (l.dst :: m.getD l.src [])
  let mut seen : FileSet := ∅
  let mut todo := (f.ledger.links.filter (·.rel == "builds")).map (·.dst)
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
