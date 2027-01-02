module

public import Cli.Config
public import Cli.Facts
public import Cli.Languages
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

/-- The first `mitos.toml`. A list of checks is drafted only where Lake says what each of them builds. -/
def draft (f : Facts) (uses : List String) (go : Bool) : String :=
  let ask := if uses.isEmpty then "# Mitos reads Go, Lean, TypeScript and JavaScript, and none of them is here. `mitos ask` needs a [[wire]] and an extension of your own.\n" else
    "# What `mitos ask` follows:\n" ++
    (if uses.contains "lean" then "# lean     which Lean declaration uses which. Build the project first\n" else "") ++
    (if uses.contains "grpc" then "# grpc     which function of Go, TypeScript or JavaScript uses which, and gRPC and HTTP from a call to the code that serves it\n" else "") ++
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

/-- What an agent has to be told. In a trial of two models 9 of 11 runs did not use a `mitos` that was only installed, and all 20 that were told did. For how something works it
is not the first tool: there a small model found less with it. -/
def guide : String := "## Questions about code

- Who uses a name, or what a change can break: `mitos uses Name` or `mitos ask Name --back`, before `grep`. If it says `missing: none`, do not search again.
- To read one declaration: `mitos show Name`.
- How something works: read the README and the files first. Use `mitos` there only to look up a name.
"

/-- The files that agents read at the start and that do not say it yet. `files` has those that are there, with their text. If there is none, it is a new `CLAUDE.md`. -/
def untold (files : List (String × String)) : List String :=
  let says (text what : String) := (text.splitOn what).length > 1
  if files.isEmpty then ["CLAUDE.md"] else
    (files.filter fun (n, t) => !says t "mitos uses" && !(n == "CLAUDE.md" && says t "@AGENTS.md" && files.any (·.1 == "AGENTS.md"))).map (·.1)

#guard untold [] == ["CLAUDE.md"] && untold [("AGENTS.md", "x"), ("CLAUDE.md", "y")] == ["AGENTS.md", "CLAUDE.md"] && untold [("AGENTS.md", "x"), ("CLAUDE.md", "@AGENTS.md")] == ["AGENTS.md"] &&
  untold [("CLAUDE.md", "@AGENTS.md")] == ["CLAUDE.md"] && untold [("CLAUDE.md", "- `mitos uses X`")] == []

/-- Say or write what an agent has to be told. These files belong to a person, so it is written only when asked for, at the end, and nothing else in them changes. -/
def tell (root : String) (write : Bool) : IO Unit := do
  let there := (← ["AGENTS.md", "CLAUDE.md"].mapM fun n => do
    let f : System.FilePath := s!"{root}/{n}"
    -- One can be a link to the other.
    if ← f.pathExists then return some (n, (← IO.FS.realPath f).toString, ← IO.FS.readFile f) else return none).filterMap id
  let there := (there.foldl (fun out x => if out.any (·.2.1 == x.2.1) then out else out ++ [x]) []).map fun (n, _, t) => (n, t)
  for n in untold there do
    if write then
      let text := (there.lookup n).getD ""
      let gap := if text == "" then "" else if text.endsWith "\n" then "\n" else "\n\n"
      IO.FS.withFile s!"{root}/{n}" .append fun h => h.putStr (gap ++ guide)
      IO.println s!"  {if text == "" then "written " else "added to"} {n}"
    else IO.println s!"  {n} does not tell agents to use mitos, and few find it by themselves. `mitos setup --agents` adds {(guide.splitOn "\n").length - 1} lines at its end"

/-- A program that reads a language, and what has no answer without it. -/
structure Tool where
  command : String
  version : String
  stops : String
  /-- What `sh` does not say by itself. -/
  install : String := ""

def leanTool : Tool := ⟨"lean", "--version", "`mitos checks` and `mitos ask` about Lean", ""⟩
def goTool : Tool := ⟨"go", "version", "`mitos ask` about Go", "Install Go (https://go.dev/dl), or add it to PATH."⟩
def nodeTool : Tool := ⟨"node", "--version", "`mitos ask` about TypeScript and JavaScript", "Install Node.js 20 or newer (https://nodejs.org), or add it to PATH."⟩
def clangTool : Tool := ⟨"clang", "--version", "`mitos ask` about C and C++", "Install Clang 18 or newer, or name it in CLANG."⟩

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
  let f ← r.found root onDisk
  if let some why := f.failed then
    if there then IO.println s!"{language} could not be read, so {tool.stops} cannot answer:\n  ? {why}"
    -- A few files of JavaScript next to a program in Go. Nothing of that program depends on them.
    if f.parts.isEmpty then IO.println "No other answer depends on it, because nothing there has to do with gRPC."
    return f.parts.isEmpty
  let size (xs : List String) := (Std.HashSet.ofList xs).size
  let (http, grpc) := ((f.links.filter fun l => l.rel == "sends" || l.rel == "serves").map (·.dst)).partition Route.isHttp
  IO.println s!"{read f}, {size (f.names.map (·.2))} functions and variables, {many (size grpc) "gRPC operation"}{if http.isEmpty then "" else s!", {many (size http) "HTTP operation"}"}"
  -- What a sentence says depends on who uses the code, and not on what was read.
  let holes := alike ((f.holes.map (·.why)).filter (!f.sentences.contains ·)).eraseDups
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
  let modules (_ : Found) := many (onDisk.filter fun f => (f.splitOn "/").getLast! == "go.mod" && !aside f).length "Go module"
  let goRead ← if go then doctorCode root onDisk "go" "Go" ", without its tests" goTool modules else pure true
  let ts := reads onDisk "ts" && (!lean || config.readers.contains "ts")
  let tsRead ← if ts then doctorCode root onDisk "ts" "TypeScript and JavaScript" "" nodeTool filesRead else pure true
  -- A few files of C next to another program must not need Clang.
  let c := reads onDisk "c" && (!lean && !go || config.readers.contains "c")
  let cFiles (f : Found) := many (Std.HashSet.ofList (f.homes.toList.map (·.2))).size "file" ++ " of C and C++"
  let cRead ← if c then doctorCode root onDisk "c" "C and C++" "" clangTool cFiles else pure true
  let codeRead := goRead && tsRead && cRead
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
