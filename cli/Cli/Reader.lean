module

public meta import Cli.Found.Line
public import Cli.GoMod
public import Cli.Found
public import Cli.Passed
public import Cli.Store
public import Cli.Found.Kept
public import Cli.Units
public import Ir.Carry
public import Ir.Cut
-- The reader for Lean has the text of these, so a change of one has to build this file again.
import Cli.Registered.Needs
import Cli.Registered.Runs

public section

/-!
# The readers that come with Mitos and are not written in Lean

The program carries their source. A reader is built once for a user, and what it found is kept under `.git`
until something that it asked the disk has another answer.
-/

namespace Cli
open Mitos

structure Reader where
  name : String
  /-- It runs only if the repository has a file with this name. -/
  file : String
  /-- It also runs if a file ends like this. -/
  endings : List String := []
  /-- If it fails and no text of a package, a lock file or a source has this pattern, it could not have found anything about
  the code of another language. Then only questions about names are not known. -/
  meets : Option String := none
  /-- The same for HTTP, in a source. Then only an HTTP operation can have a link that is missing. -/
  web : Option String := none
  rels : List String
  /-- The program that it needs, and how to ask for its version. It is asked in the project, which can choose one. -/
  tool : Option (String × String) := none
  /-- The reader looks for that program itself and says its version, so the answer names the one that was used. -/
  saysTool : Bool := false
  /-- What is built is another program for another version of it. -/
  compiled : Bool := true
  source : List (String × String)
  build : String × List String
  /-- The build also needs the text of `file`, because the reader has to fit the project. -/
  fits : Bool := false

/-- Between a declaration of Lean and a function of C. No reader has one by itself, and nobody has to miss it. -/
def crossing : List String := ["calls", "calls Lean", "runs Lean", "calls out", "takes across", "can be across"]
example : Ir.Carry.takesAcross ∈ crossing ∧ Ir.Carry.fitsAcross ∈ crossing := by simp [Ir.Carry.takesAcross, Ir.Carry.fitsAcross, crossing]

def readers : List Reader := [
  { name := "go", file := "go.mod", rels := ["uses", "can-be", "takes", "sends", "serves", "forwards"] ++ crossing
    tool := some ("go", "version")
    source := [("decls.go", include_str ".." / "readers" / "go" / "decls.go"),
      ("go.mod", include_str ".." / "readers" / "go" / "go.mod"),
      ("go.sum", include_str ".." / "readers" / "go" / "go.sum"),
      ("index.go", include_str ".." / "readers" / "go" / "index.go"),
      ("leftout.go", include_str ".." / "readers" / "go" / "leftout.go"),
      ("together.go", include_str ".." / "readers" / "go" / "together.go"),
      ("libs.go", include_str ".." / "readers" / "go" / "libs.go"),
      ("unread.go", include_str ".." / "readers" / "go" / "unread.go"),
      ("linked.go", include_str ".." / "readers" / "go" / "linked.go"),
      ("main.go", include_str ".." / "readers" / "go" / "main.go"),
      ("pen.go", include_str ".." / "readers" / "go" / "pen.go"),
      ("place.go", include_str ".." / "readers" / "go" / "place.go"),
      ("read.go", include_str ".." / "readers" / "go" / "read.go"),
      ("schema.go", include_str ".." / "readers" / "go" / "schema.go"),
      ("speaks.go", include_str ".." / "readers" / "go" / "speaks.go"),
      ("steps.go", include_str ".." / "readers" / "go" / "steps.go"),
      ("types.go", include_str ".." / "readers" / "go" / "types.go")]
    build := ("go", ["build", "-o", "reader", "."]) },
  -- Clang says what each file does, and the reader is a program in Go that reads that. A project in C without Clang has no answer.
  { name := "c", file := "compile_commands.json", endings := [".c", ".cc", ".cpp", ".cxx"], rels := ["uses", "can-be", "takes"] ++ crossing
    saysTool := true, compiled := false
    -- A few files of C next to a program in Go must not need Clang: Go says itself which symbols it needs, and those stay open. So a failure opens nothing else.
    meets := some "import \"C\""
    source := [("asked.go", include_str ".." / "readers" / "c" / "asked.go"),
      ("cxx.go", include_str ".." / "readers" / "c" / "cxx.go"),
      ("debug.go", include_str ".." / "readers" / "c" / "debug.go"),
      ("go.mod", include_str ".." / "readers" / "c" / "go.mod"),
      ("gofile.go", include_str ".." / "readers" / "c" / "gofile.go"),
      ("llvm.go", include_str ".." / "readers" / "c" / "llvm.go"),
      ("main.go", include_str ".." / "readers" / "c" / "main.go"),
      ("names.go", include_str ".." / "readers" / "c" / "names.go"),
      ("pen.go", include_str ".." / "readers" / "c" / "pen.go"),
      ("project.go", include_str ".." / "readers" / "c" / "project.go"),
      ("schema.go", include_str ".." / "readers" / "c" / "schema.go"),
      ("search.go", include_str ".." / "readers" / "c" / "search.go"),
      ("steps.go", include_str ".." / "readers" / "c" / "steps.go"),
      ("views.go", include_str ".." / "readers" / "c" / "views.go"),
      ("track.go", include_str ".." / "readers" / "c" / "track.go"), ("words.go", include_str ".." / "readers" / "c" / "words.go"), ("text.go", include_str ".." / "readers" / "c" / "text.go")]
    build := ("go", ["build", "-o", "reader", "."]) },
  -- Only the Lean that made a compiled file can read it, so the reader is built with the Lean of the project.
  { name := "lean", file := "lean-toolchain", rels := ["states", "computes", "proves", "names", "runs", "uses", "takes"] ++ crossing, fits := true
    tool := some ("lean", "--version")
    source := [("Cli/Registered/Derive.lean", include_str "Registered" / "Derive.lean"),
      ("Cli/Registered/Needs.lean", include_str "Registered" / "Needs.lean"),
      ("Cli/Registered/Runs.lean", include_str "Registered" / "Runs.lean"),
      ("peek.c", include_str ".." / "readers" / "lean" / "peek.c"),
      ("Say.lean", include_str ".." / "readers" / "lean" / "Say.lean"),
      ("Lex.lean", include_str ".." / "readers" / "lean" / "Lex.lean"),
      ("Disk.lean", include_str ".." / "readers" / "lean" / "Disk.lean"),
      ("Peek.lean", include_str ".." / "readers" / "lean" / "Peek.lean"),
      ("Parse.lean", include_str ".." / "readers" / "lean" / "Parse.lean"),
      ("World.lean", include_str ".." / "readers" / "lean" / "World.lean"),
      ("Project.lean", include_str ".." / "readers" / "lean" / "Project.lean"),
      ("Registry.lean", include_str ".." / "readers" / "lean" / "Registry.lean"),
      ("Gaps.lean", include_str ".." / "readers" / "lean" / "Gaps.lean"),
      ("Left.lean", include_str ".." / "readers" / "lean" / "Left.lean"),
      ("Said.lean", include_str ".." / "readers" / "lean" / "Said.lean"),
      ("Run.lean", include_str ".." / "readers" / "lean" / "Run.lean"),
      ("Steps.lean", include_str ".." / "readers" / "lean" / "Steps.lean"),
      ("Main.lean", include_str ".." / "readers" / "lean" / "Main.lean")]
    -- Each file after the ones that it imports, and the C that comes of them beside each other. The parser of Lean looks for its own functions in the program, so they stay in it.
    build := ("sh", ["-ec", "mv peek.c native.c; for m in Cli/Registered/Derive Cli/Registered/Needs Cli/Registered/Runs Say Lex Disk Peek Parse World Project Registry Gaps Left Said Run Steps Main; do LEAN_PATH=. lean -o $m.olean -c $m.c $m.lean; done; " ++
      "ls *.c Cli/Registered/*.c | xargs -P4 -I{} leanc -c -O3 -DNDEBUG -o {}.o {}; leanc -rdynamic -o reader *.o Cli/Registered/*.o; rm -r *.c *.o *.olean Cli"]) },
  -- The reader brings TypeScript 6, for a project that has none or version 7 (`readers/README.md`).
  { name := "ts", file := "tsconfig.json", rels := ["uses", "can-be", "takes", "sends", "serves"] ++ crossing
    tool := some ("node", "--version"), compiled := false
    endings := [".ts", ".tsx", ".mts", ".cts", ".js", ".mjs", ".cjs", ".jsx"], meets := some "grpc|connectrpc|protobuf-ts"
    -- The packages that have a row in `Ir/Rows/ScriptNet.lean`, and others that send or serve.
    web := some ("\\bfetch\\b|\\bfetchEventSource\\b|\\bEventSource\\b|XMLHttpRequest|WebSocket|sendBeacon|new Request\\b|superagent|axios|[\"'](ky|got|undici|node-fetch|cross-fetch|isomorphic-fetch|" ++
      "ofetch|openapi-fetch|wretch|needle|request|phin|bent|tus-js-client|express|fastify|koa|koa-router|@koa/router|hono(/[^\"']*)?|@hono/[^\"']*|@?hapi(/hapi)?|restify|polka|h3|itty-router|elysia|next|@nestjs/(common|core)|@trpc/server(/[^\"']*)?)[\"']|[\"'](node:)?https?2?[\"']|(\\$|jQuery)\\.(ajax|get|post|getJSON)\\b")
    source := [("alone.ts", include_str ".." / "readers" / "ts" / "alone.ts"),
      ("behind.ts", include_str ".." / "readers" / "ts" / "behind.ts"),
      ("facts.ts", include_str ".." / "readers" / "ts" / "facts.ts"),
      ("files.ts", include_str ".." / "readers" / "ts" / "files.ts"),
      ("less.ts", include_str ".." / "readers" / "ts" / "less.ts"),
      ("main.ts", include_str ".." / "readers" / "ts" / "main.ts"),
      ("names.ts", include_str ".." / "readers" / "ts" / "names.ts"),
      ("package-lock.json", include_str ".." / "readers" / "ts" / "package-lock.json"),
      ("package.json", include_str ".." / "readers" / "ts" / "package.json"),
      ("pen.ts", include_str ".." / "readers" / "ts" / "pen.ts"),
      ("project.ts", include_str ".." / "readers" / "ts" / "project.ts"),
      ("refs.ts", include_str ".." / "readers" / "ts" / "refs.ts"),
      ("shape.ts", include_str ".." / "readers" / "ts" / "shape.ts"),
      ("start.sh", include_str ".." / "readers" / "ts" / "start.sh"),
      ("start.ts", include_str ".." / "readers" / "ts" / "start.ts"),
      ("steps.ts", include_str ".." / "readers" / "ts" / "steps.ts"),
      ("tsconfig.json", include_str ".." / "readers" / "ts" / "tsconfig.json")]
    -- Node runs TypeScript as it is, so nothing is compiled.
    build := ("sh", ["-ec", "npm ci --ignore-scripts --no-audit --no-fund >&2; a=app-$$; mkdir ../$a; mv *.ts package.json node_modules ../$a/; sed \"s/APP/$a/\" start.sh > reader; chmod +x reader"]) }]

/-- Whether this file turns the reader on. -/
def named (r : Reader) (f : String) : Bool :=
  let parts := f.splitOn "/"
  parts.getLast! == r.file || r.endings.any (f.endsWith ·) && !parts.contains "node_modules" && !parts.contains "testdata"

#guard readers.all fun r => named r r.file
#guard (readers.filter (named · "web/app.mjs")).map (·.name) == ["ts"]
#guard (readers.filter (named · "web/node_modules/x/app.mjs")).isEmpty

/-- Where a user keeps what can be made again. -/
def home : IO System.FilePath := do
  if let some d := ← IO.getEnv "XDG_CACHE_HOME" then return d
  if let some d := ← IO.getEnv "HOME" then return System.FilePath.mk d / ".cache"
  throw (.userError "HOME is not set")

/-- With which Go to build: not with an older one than the project has, since its type checker would refuse the code. Who set the variable wants something else, but `auto` is what Go does by itself. -/
def goFor (version : String) (set : Option String) : List (String × Option String) :=
  match set.filter (· != "auto"), (version.splitOn " ")[2]? with
  | none, some v => if v.startsWith "go1." then [("GOTOOLCHAIN", some (v ++ "+auto"))] else []
  | _, _ => []

#guard [none, some "auto"].all (goFor "go version go1.27.5 linux/amd64" · == [("GOTOOLCHAIN", some "go1.27.5+auto")])
#guard goFor "go version go1.27.5 linux/amd64" (some "local") == [] && goFor "go version devel linux/amd64" none == []

/-- Build the reader once for each version of its source and of the program that builds it. A reader that an older Go built cannot read the code of a newer one. -/
def built (r : Reader) (root version : String) (onDisk : List String) : IO System.FilePath := do
  -- The one nearest to the root speaks for the project.
  let first := (onDisk.filter (named r)).mergeSort (fun a b => (a.splitOn "/").length ≤ (b.splitOn "/").length) |>.head?
  let source ← match r.fits, first with
    | true, some f => do pure ((r.file, ← IO.FS.readFile s!"{root}/{f}") :: r.source)
    | _, _ => pure r.source
  let dir := (← home) / "mitos" / s!"{r.name}-{if r.compiled then hash (source, version) else hash source}"
  let exe := dir / "reader"
  if ← exe.pathExists then return exe
  alone dir "build" do
    if ← exe.pathExists then return exe
    -- Another call must not start a program that is only half there, so it is built elsewhere and then renamed.
    let own := dir / s!"build-{← ownName}"
    IO.FS.createDirAll own
    try
      for (f, text) in source do
        if let some folder := (own / f).parent then IO.FS.createDirAll folder
        IO.FS.writeFile (own / f) text
      IO.eprintln s!"mitos: building the reader {r.name}, once"
      -- Inside of `lake`, this variable names the Lean of another project.
      let chosen ← IO.getEnv "GOTOOLCHAIN"
      let env := ("ELAN_TOOLCHAIN", none) :: if r.build.1 == "go" then goFor version chosen else []
      discard <| sh r.build.1 r.build.2.toArray own.toString env.toArray
      IO.FS.rename (own / "reader") exe
    finally IO.FS.removeDirAll own
    return exe

/-- What it means that a reader did not run. A few files of JavaScript next to a program in Go must not need Node. -/
private def Reader.failed (r : Reader) (root why : String) (what := "reader") : IO Found := do
  let all := Found.fail what r.name r.rels why
  let some pattern := r.meets | return all
  let grep (args : Array String) := IO.Process.output { cmd := "git", cwd := some root, args := #["grep", "--untracked", "-qIE"] ++ args }
  let sources := [".js", ".mjs", ".cjs", ".jsx", ".ts", ".tsx", ".mts", ".cts", ".vue", ".svelte", ".astro", ".mdx"].toArray.map ("*" ++ ·)
  let has (pattern : String) (more : Array String := #[]) : IO Bool := do
    let code ← grep (#[pattern, "--"] ++ more ++ sources)
    -- A page runs only a script that has an end.
    let page ← grep #["--all-match", "-e", pattern, "-e", "</[sS][cC][rR][iI][pP][tT]", "--", "*.html"]
    -- Git ends with 1 if it found nothing.
    return !(code.exitCode == 1 && page.exitCode == 1)
  if ← has pattern #["*package.json", "*package-lock.json", "*yarn.lock", "*pnpm-lock.yaml", "*bun.lock"] then return all
  match r.web with
  | some web => return if ← has web then .failHttp what r.name (r.rels ++ Ir.Program.libraryRels) why else { failed := all.failed }
  | none => return { failed := all.failed }

/-- It changes with each change of the contract. -/
def contract : UInt64 := hash [include_str ".." / "Ir" / "Basic.lean", include_str "Codec.lean"]

/-- A walk follows what runs, and the values say that. So a name that is only written is no step of one, but for a language without steps. -/
def walkRefs (how : String) : Option String := if [encloses, enclosesNameless, "has", "asks", "form", "uses", "can-be", "gives", "imports", "type", "written", "text", "markup"].contains how then none else some how
/-- Who has to change something looks at each place that names it. -/
def directRefs (how : String) : Option String := if [encloses, enclosesNameless].contains how then none else if ["gives", "imports", "type", "written", "text", "markup"].contains how then some "uses" else some how

/-- What an answer is said to rest on. `version` is what the program of the reader says of itself. -/
def Reader.says (r : Reader) (version : String) (tests : Bool) : String :=
  let words := (version.trimAscii.copy.splitOn "\n").headD "" |>.splitOn " "
  match r.name with
  | "go" => s!"Go's type checker ({", ".intercalate (words.drop 2)}, with{if tests then "" else "out"} tests)"
  | "ts" => s!"TypeScript's type checker (with{if tests then "" else "out"} tests)"
  | "c" => s!"Clang ({" ".intercalate words})"
  | n => n

#guard (readers.map fun r => r.says "go version go1.27.5 linux/amd64\n" false).take 1 == ["Go's type checker (go1.27.5, linux/amd64, without tests)"]

/-- All units of these readers, each with what it rests on, and why a reader has none. -/
private def unitsOfAll (rs : List Reader) (root : String) (onDisk : List String) (tests : Bool) : IO (List (Reader × String × KeptUnits) × List (List String × Found)) := do
  let running ← rs.mapM fun r => IO.asTask (prio := .dedicated) do
    let version ← match r.tool with | some (c, version) => sh c #[version] root | none => pure ""
    let version ← if r.saysTool then sh (← built r root version onDisk).toString #["--version"] root else pure version
    return (r, r.says version tests, ← unitsOf root s!"{r.name}-{hash (r.source, version, contract, Ir.through)}" do Ir.start (← built r root version onDisk).toString [root] root)
  let mut units := []
  let mut failed := []
  for (r, t) in rs.zip running do
    -- A large project takes a while, and a reader can also be stuck. A person has to know which one it is.
    for i in [0:10000] do
      if ← IO.hasFinished t then break
      if i == 350 then IO.eprintln s!"mitos: still waiting for the reader {r.name}"
      IO.sleep (if i < 200 then 5 else 200)
    match ← IO.wait t with
    | .ok k => units := units ++ [k]
    | .error e => failed := failed ++ [(r.rels, ← r.failed root (((toString e).take 600).copy))]
  return (units, failed)

/-- Languages that can have one program together, since they name each other's functions by a symbol. TypeScript meets them only over an operation. -/
def islands (rs : List Reader) : List (List Reader) := let (ts, rest) := rs.partition (·.name == "ts"); [rest, ts].filter (!·.isEmpty)

/-- Of each unit that could not be read: its text with the modules of the project that it requires, if all of that is known, and the modules whose go.mod could not be read. -/
private def unreadable (root : String) (onDisk : List String) (us : List Ir.Unit) : IO (List (String × Option (String × List String × List String) × List String)) := do
  if us.isEmpty then return []
  let folder (f : String) : String := "/".intercalate (f.splitOn "/").dropLast
  let at_ (f : String) : System.FilePath := if f.startsWith "/" then f else s!"{root}/{f}"
  let text (f : String) : IO (Option String) := do try return some (← IO.FS.readFile (at_ f)) catch _ => return none
  let under (d f : String) : Bool := d == "" || f.startsWith (d ++ "/")
  let goMods ← (onDisk.filter fun f => (f.splitOn "/").getLast! == "go.mod").filterMapM fun f => do return (← text f).map (folder f, ·)
  let named := goMods.filterMap fun (d, t) => (modulePath t).map (d, ·)
  let own := Std.HashSet.ofList (named.map (·.2))
  -- In a go.work each module can come to each other one.
  let together ← (onDisk.filter fun f => (f.splitOn "/").getLast! == "go.work").filterMapM fun f => do
    let some t ← text f | return none
    let ds := (t.replace "(" " ").replace ")" " " |>.splitOn "\n" |>.flatMap fun l => ((l.splitOn "//").headD "").splitOn " " |>.map (·.trimAscii.copy) |>.filter (·.startsWith ".")
    return some (ds.filterMap fun d => named.lookup (let d := (d.dropPrefix? "./").elim "" (·.copy); if folder f == "" then d else if d == "" then folder f else s!"{folder f}/{d}"))
  -- The compiler does not always name a file, and the path of a package says its folder.
  let byPath (u : String) : List String :=
    let fits := (named.filter fun (_, m) => u == m || u.startsWith (m ++ "/")).mergeSort fun a b => b.2.length ≤ a.2.length
    match fits.head? with
    | none => []
    | some (d, m) =>
      let rest := (u.drop (m.length + 1)).copy
      let dir := if rest == "" then d else if d == "" then rest else s!"{d}/{rest}"
      onDisk.filter fun f => f.endsWith ".go" && folder f == dir
  us.mapM fun u => do
    let files ← (unique (u.decls.map (·.file) ++ u.gaps.filterMap fun g => match g.at'.splitOn ":" with | f :: _ :: _ => some f | _ => none)).filterM fun f => (at_ f).pathExists
    let files := if files.isEmpty then byPath u.name else files
    let modules := files.filter fun f => f.endsWith "go.mod" || f.endsWith "go.work"
    let paths ← modules.filterMapM fun f => do return (← text f).bind modulePath
    let lost := (u.name, none, paths)
    let some first := files.head? | return lost
    if files.any (·.endsWith "go.work") then return lost
    -- The module around it, and its go.mod.
    let mut d := folder first
    for _ in [0:40] do
      if d == "" || (← (at_ s!"{d}/go.mod").pathExists) then break
      d := folder d
    let some goMod ← text (if d == "" then "go.mod" else s!"{d}/go.mod") | return lost
    let some needs := requiresOf goMod | return lost
    let inner := goMods.map (·.1) |>.filter fun e => e != d && under d e
    let all := if modules.isEmpty then let ds := unique (files.map folder); onDisk.filter fun f => ds.contains (folder f) else onDisk.filter fun f => f.endsWith ".go" && under d f && !inner.any (under · f)
    let texts ← (unique (files ++ all)).filterMapM text
    -- Where the text of an import does not end, nobody knows what comes in.
    let cut := texts.any fun t => (((t.splitOn "\nfunc ").headD "").splitOn "\"").length % 2 == 0
    let mine := (modulePath goMod).toList
    let near := (together.filter fun ms => mine.any ms.contains).flatten
    if cut || first.startsWith "/" && !modules.isEmpty then return lost
    let there := (texts.flatMap Ir.Blind.importsOf).filter fun p => !(byPath p).isEmpty
    return (u.name, some ("\n".intercalate texts, unique (mine ++ needs.filter own.contains ++ near), there), paths)

/-- A symbol that no unit gives can be C in the comment of a Go file. Without a file of C nothing reads that, since each project with cgo would need Clang then. So the reason says it. -/
private def cInGo (root : String) (onDisk : List String) (fs : List Fact) : IO (List Fact) := do
  let lost (w : String) : Option String := match w.splitOn "the symbol " with
    | ["", r] => if r.endsWith Ir.noSymbol then (r.splitOn " ").head? else none
    | _ => none
  let asked := unique (fs.filterMap fun | .hole _ h => lost h.why | _ => none)
  if asked.isEmpty || onDisk.any fun f => readers.any fun r => r.name == "c" && named r f then return fs
  let texts ← (onDisk.filter (·.endsWith ".go")).filterMapM fun f => do
    let text ← try IO.FS.readFile s!"{root}/{f}" catch _ => return none
    match text.splitOn "\nimport \"C\"" with
    | before :: _ :: _ => return some (f, before)
    | _ => return none
  let home := Std.HashMap.ofList (asked.filterMap fun s => (texts.find? fun (_, t) => ((t.splitOn s!"{s}(").drop 1).any fun r =>
      -- Its code begins after the parameters, and a line that only declares it ends there.
      (((r.splitOn ")").drop 1).headD "").trimAsciiStart.startsWith "{").map fun (f, _) => (s, f))
  return fs.map fun
    | .hole u h => match (lost h.why).bind (home[·]?) with
      | some f => .hole u { h with why := (h.why.dropEnd Ir.noSymbol.length).copy ++ s!"{f} has C in it (import \"C\"), and it is not read since the project has no file of C" }
      | none => .hole u h
    | f => f

/-- The words that Go and C can both name, for `forC`. None if that is not known, or if there is Lean: C can name each function of Lean. -/
private def sharedWithC (root : String) (onDisk : List String) : IO (Option (List String)) := do
  if onDisk.any (·.endsWith ".lean") || !onDisk.any (·.endsWith ".go") then return none
  -- Files that Git ignores are compiled too, so they count.
  let out ← IO.Process.output { cmd := "git", cwd := some root, args := #["grep", "--untracked", "--no-exclude-standard", "-ohE", "^//(export|go:linkname|go:cgo_[a-z_]+)[ \t].*|\\bC\\.[A-Za-z_][A-Za-z_0-9]*", "--", "*.go"] }
  unless out.exitCode == 0 || out.exitCode == 1 && out.stderr.isEmpty do return none
  return some (symbolsOfGo (out.stdout.map fun c => if c == '\t' || c == '\r' then ' ' else c))

/-- The facts of parts of a project that were solved apart. A group of names with one name in two of them has the names of both, so what leads to it leads to more and never to less. -/
def solvedTogether (parts : List (List Fact)) : Except String (List Fact) := do
  let all := parts.flatten
  let groups ← all.foldlM (init := (∅ : Std.HashMap String GroupLine)) fun m f => match f with
    | .group g => match m[g.name]? with
      | none => return m.insert g.name g
      | some h => if h == g then return m else match h.names, g.names with
        | some a, some b => if { h with names := none } == { g with names := none } then return m.insert g.name { h with names := some (unique (a ++ b)) } else throw s!"the group {g.name} is described in two ways"
        | _, _ => throw s!"the group {g.name} is described in two ways"
    | _ => return m
  return (all.foldl (init := (#[], (∅ : Std.HashSet String))) fun (out, seen) f => match f with
    | .group g => if seen.contains g.name then (out, seen) else (out.push (.group (groups.getD g.name g)), seen.insert g.name)
    | f => (out.push f, seen)).1.toList

#guard let set (n : String) : Fact := .group { name := "g", names := some [n] }; let both := solvedTogether [[set "a", .program "p" [] []], [set "b"]]
  (both.toOption.getD []).filterMap (fun | .group g => g.names | _ => none) == [["a", "b"]] && (both.toOption.getD []).length == 2
#guard (solvedTogether [[.group { name := "g", under := some ["a/"] }], [.group { name := "g", under := some ["b/"] }]]).toOption.isNone

/-- What these found, solved as one program. A value can go from one language to another one. `direct`: with the tests. `names`: about who names what. `alone`: nobody else
is read, so what is not known can be anything. -/
private def readOne (told : List (Reader × String × KeptUnits)) (alone : Bool) (root : String) (onDisk calls : List String) (direct names : Bool) : IO (List String × Found) := do
  let rs := told.map (·.1)
  let kept := told.map (·.2.2)
  let rels := unique (rs.flatMap (·.rels))
  let name := " and ".intercalate (rs.map (·.name))
  let most := ((← IO.getEnv "MITOS_FACTS").bind String.toNat?).getD Ir.most
  let file := s!"{if names || most == Ir.most then "" else s!"{most}"}{if names then "names" else "walk"}{if direct then "T" else ""}{if alone then "" else "+"}_{"_".intercalate (rs.map (·.name))}"
  try
    -- What is asked of the disk here and not by a reader: which code there is, and for Go the text of files that no unit has, and of each go.mod.
    let ofGo (f : String) : Bool := rs.any (·.name == "go") && (f.endsWith ".go" || ["go.mod", "go.work"].contains (f.splitOn "/").getLast!)
    let code := onDisk.filter fun f => ofGo f || rs.any (named · f) || [".lean", ".h", ".hpp"].any (f.endsWith ·)
    let texts ← answers root ((code.filter ofGo).map .file)
    let shared ← if names && rs.map (·.name) == ["c"] then sharedWithC root onDisk else pure none
    let facts ← keptFacts root s!"{file}{if calls.isEmpty then "" else s!"-{hash calls}"}" (("", hash (code, texts, shared)) :: kept.flatMap (·.keys)) do
      let all ← told.mapM fun (_, who, k) => return (who, ← k.load)
      let us := all.flatMap (·.2)
      let whose := Std.HashMap.ofList (all.flatMap fun (who, us) => us.map fun u => (u.name, who))
      -- What only the core made rests on all of them, and one has the name.
      let who (u : String) := (whose[u]?).getD ((told.head?.map (·.2.1)).getD "")
      let read := us
      let has := us.foldl (init := (∅ : Std.HashSet String)) fun m u => u.decls.foldl (fun m d => m.insert d.file) m
      let asked := us.foldl (init := (∅ : Std.HashSet String)) fun m u => u.asked.foldl (fun m q => match q with | .file p => m.insert p | _ => m) m
      let others ← (onDisk.filter fun f => f.endsWith ".go" && !f.endsWith "_test.go" && !has.contains f).foldlM (init := (∅ : Std.HashSet String)) fun m f => do
        let text ← try IO.FS.readFile s!"{root}/{f}" catch _ => pure ""
        -- A file that only imports has no declaration. One that the build leaves out says so, or its name has a system, or it has C and nothing here compiles that.
        let parts := ((f.dropEnd 3).copy.splitOn "_").drop 1
        if asked.contains f && !text.contains "//go:build" && !text.contains "import \"C\"" && !parts.any (["aix", "android", "darwin", "dragonfly", "freebsd", "illumos", "ios", "js", "linux", "netbsd", "openbsd", "plan9", "solaris",
          "wasip1", "windows", "386", "amd64", "arm", "arm64", "loong64", "mips", "mips64", "mips64le", "mipsle", "ppc64", "ppc64le", "riscv64", "s390x", "wasm"].contains ·) then return m
        -- The imports stand before the first declaration, each in quotes.
        return ((text.splitOn "\nfunc ").headD "").splitOn "\"" |>.foldl (·.insert ·) m
      -- A walk from a program must not come to a test.
      let us := if direct then us else us.filter (!·.test)
      let typed := Std.HashMap.ofList (us.flatMap fun u => u.decls.map fun d => (d.name.text, d.shown))
      -- `It.At(of int)` is `It.At` for one argument of the type.
      let shown (t : String) : String := (typed[t]?).getD <| match t.splitOn "(of " with
        | g :: r@(_ :: _) => s!"{typed.getD g g}(of {"(of ".intercalate r}"
        -- `Run(f)` is the parameter of `Run`.
        | _ => match t.splitOn "(" with | g :: r@(_ :: _) => (if t.endsWith ")" then typed[g]? else none).elim t (s!"{·}({"(".intercalate r}") | _ => let made := Ir.Rows.madeFrom t; (made.findSome? (typed[·]?)).getD (if Ir.Rows.isPartial t then made.headD t else t)
      if names then
        -- What JavaScript gets to by a name that only a run knows, no checker says.
        -- A method that an interface only asks for is named if somebody has or calls it.
        let used := us.foldl (init := (∅ : Std.HashSet String)) fun m u => (m.insertMany (u.fns.map (·.name.text))).insertMany (u.refs.flatMap fun r => [r.src.text, r.dst.text])
        let us := us.map fun u => { u with decls := u.decls.filter fun d => d.kind != "method" || used.contains d.name.text }
        let by_ := if rs.any (·.name == "ts") then some "TypeScript" else none
        -- TypeScript says "none that TypeScript resolves", and a call of a method looks there like one of a value. In Lean every function is a value.
        let values := Ir.valueCalls shown who (fun f => ofGo f || rs.any fun r => r.name == "c" && named r f) us
        let facts := Ir.named shown rels who directRefs by_ us
        let facts := shared.elim facts (forC (fun g => (g.dropPrefix? (Ir.Told.byWord "")).map (·.copy)) · facts)
        return Ir.forTests shown others read ++ Ir.placed us facts ++ values ++ Ir.enclosing shown who us ++ Ir.callsFor calls shown (fun _ => []) (fun _ => []) (fun _ => []) us
      let disk := Std.HashSet.ofList onDisk
      -- **Files of TypeScript that nothing connects are no one program**, and each group is solved by itself. What gets from one to another one goes through code outside, and the answer
      -- says what that can do. So two programs in one repository do not cost more than each one alone. Small ones are solved together.
      let parts := if rs.all (·.name == "ts") then (match Ir.Rows.apart us with | [] => [us] | ps => ps) else [us]
      let here (us : List Ir.Unit) := Std.HashSet.ofList (us.flatMap fun u => u.decls.map fun d => shown d.name.text)
      let has (names : Std.HashSet String) (w : String) : Bool := names.any fun n => n == w || n.endsWith ("." ++ w) || n.endsWith ("/" ++ w)
      let everywhere := here us
      -- None if it is too much, and this is not the last word.
      let one (most : Nat) (last : Bool) (us : List Ir.Unit) : IO (Option (List Fact)) := do
        let names := if calls.isEmpty then ∅ else here us
        -- A part without this name can have no call of it, unless nobody here has it.
        let calls := calls.filter fun w => parts.length < 2 || has names w || !has everywhere w
        let blind ← unreadable root onDisk (us.filter fun u => u.gaps.any (·.src.text == ""))
        let paths := blind.flatMap (·.2.2)
        let blind := Std.HashMap.ofList (blind.map fun (u, t, _) => (u, t))
        let s ← Ir.solved most last alone disk.contains (fun u => (blind[u]?).join) (fun u => paths.any fun p => u == p || u.startsWith (p ++ "/")) shown (rels ++ Ir.Program.libraryRels) who walkRefs us
        if s.cut.isSome && !last then return none
        unless s.ok || s.cut.isSome do throw (.userError "the check refuses the answer")
        -- What `It.At(of int)` can be, `It.At` can be too.
        -- A name of another language can begin in the same way.
        let programs := if rs.length == 1 then Ir.programs shown (["uses", "can-be", "takes"] ++ Ir.Program.libraryRels) us else []
        let of (f : String → Bool) := Std.HashSet.ofList (us.flatMap fun u => u.decls.filterMap fun d => if f d.file then some (shown d.name.text) else none)
        let lean := if rs.any (·.name == "lean") then of (·.endsWith ".lean") else ∅
        let facts ← cInGo root onDisk s.facts
        let found := if lean.isEmpty then facts else Ir.Carry.kinds lean.contains facts
        return some <| (s.cut.elim [] (Ir.cut rels us)) ++ found ++ programs ++ Ir.callsFor calls shown s.vals s.lent s.fits us ++ found.filterMap fun
          | .link u l => if l.rel == "takes" then (genericOf l.src).map fun g => .link u { l with src := g } else none
          | .hole u h => if h.rel == "takes" then (h.src.name?.bind genericOf).map fun g => .hole u { h with src := .name g } else none
          | _ => none
      -- All at once if each is small. One that needs more than its share of the memory gets all of it, and then no other one runs.
      let first ← (← parts.mapM fun us => return (us, ← IO.asTask (prio := .dedicated) (one (most / parts.length) (parts.length == 1) us))).mapM fun (us, t) => return (us, ← IO.ofExcept (← IO.wait t))
      let solved ← first.mapM fun (us, fs) => do return (← if fs.isSome then pure fs else one most true us).getD []
      let alone := (us.filter (·.alone)).map (·.name)
      return (if alone.length < 2 then [] else [.alone ["uses", "can-be", "takes"] alone]) ++ (← IO.ofExcept (solvedTogether solved)) ++ Ir.forTests shown others read
    -- It is no word about a unit, so it is not kept with the facts.
    let moved := kept.flatMap (·.moved)
    return (rels, ← IO.ofExcept (Found.ofFacts (grounded (Ir.Carry.own name facts) ++ unsettled name rels moved)))
  catch e => return (rels, .fail "reader" name rels (((toString e).take 600).copy))

/-- Where a question starts. What cannot be in one program with these readers gets only so many milliseconds. -/
structure Asker where
  readers : List String
  limit : Nat

/-- What all of these found. In a question about names nothing runs, so each language stands for itself. `others`: more languages are here, and the question does not come to them. -/
def readCore (rs : List Reader) (root : String) (onDisk calls : List String) (direct names : Bool) (others : Bool := false) (home : Option Asker := none) : IO (List (List String × Found)) := do
  let (told, failed) ← unitsOfAll rs root onDisk direct
  let parts := if names then told.map ([·]) else (islands (told.map (·.1))).map fun rs => told.filter fun t => rs.any (·.name == t.1.name)
  let running ← parts.mapM fun p => return (p, ← IO.asTask (prio := .dedicated) (readOne p (rs.length == 1 && !others) root onDisk calls direct names))
  let began ← IO.monoMsNow
  let found ← running.mapM fun (p, t) => do
    let some h := home.filter fun h => p.all fun (r, _, _) => !h.readers.contains r.name | return [← IO.ofExcept (← IO.wait t)]
    -- What was too slow once is not waited for again, as long as nothing changed.
    let mark := System.FilePath.mk root / ".mitos" / s!"slow-{hash (p.flatMap fun (_, who, k) => (who, 0) :: k.keys)}"
    let limit := if ← mark.pathExists then 3000 else h.limit
    while !(← IO.hasFinished t) && (← IO.monoMsNow) - began < limit do IO.sleep 20
    if ← IO.hasFinished t then return [← IO.ofExcept (← IO.wait t)]
    try IO.FS.writeFile mark "" catch _ => pure ()
    p.mapM fun (r, _, _) => do
      let why := s!"it did not end in time, and the question does not start there. To wait for it, ask about its side with --lang {if r.name == "ts" then "typescript" else r.name}"
      return (r.rels, ← r.failed root why "walk through")
  return found.flatten ++ failed

/-- What one reader finds for a walk, by itself. -/
def Reader.found (r : Reader) (root : String) (onDisk : List String) : IO Found := do
  let some (_, f) := (← readCore [r] root onDisk [] false false).head? | return .fail "reader" r.name r.rels "it gave nothing"
  return f

end Cli
