module

public import Cli.Found
public import Cli.Passed
public import Cli.Store
public import Cli.Found.Kept
public import Cli.Units
-- The reader for Lean has the text of these, so a change of one has to build this file again.
import Cli.Registered.Needs
import Cli.Registered.Quiet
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
  /-- What is built is another program for another version of it. -/
  compiled : Bool := true
  source : List (String × String)
  build : String × List String
  /-- What to add to the call for a question about direct uses. Then it reads the tests too, if it does not read them like other code. -/
  direct : List String := []
  /-- It speaks the contract of `Ir/Basic.lean`. What all of these say is solved as one program. -/
  core : Bool := false
  /-- The build also needs the text of `file`, because the reader has to fit the project. -/
  fits : Bool := false

def readers : List Reader := [
  { name := "go", file := "go.mod", rels := ["uses", "can-be", "takes", "sends", "serves", "forwards"]
    tool := some ("go", "version")
    source := [("decls.go", include_str ".." / "readers" / "go" / "decls.go"),
      ("go.mod", include_str ".." / "readers" / "go" / "go.mod"),
      ("go.sum", include_str ".." / "readers" / "go" / "go.sum"),
      ("index.go", include_str ".." / "readers" / "go" / "index.go"),
      ("leftout.go", include_str ".." / "readers" / "go" / "leftout.go"),
      ("linked.go", include_str ".." / "readers" / "go" / "linked.go"),
      ("main.go", include_str ".." / "readers" / "go" / "main.go"),
      ("pen.go", include_str ".." / "readers" / "go" / "pen.go"),
      ("place.go", include_str ".." / "readers" / "go" / "place.go"),
      ("read.go", include_str ".." / "readers" / "go" / "read.go"),
      ("schema.go", include_str ".." / "readers" / "go" / "schema.go"),
      ("steps.go", include_str ".." / "readers" / "go" / "steps.go"),
      ("types.go", include_str ".." / "readers" / "go" / "types.go")]
    core := true
    build := ("go", ["build", "-o", "reader", "."]) },
  -- Clang says what each file does, and the reader is a program in Go that reads that. A project in C without Clang has no answer.
  { name := "c", file := "compile_commands.json", endings := [".c", ".cc", ".cpp", ".cxx"], rels := ["uses", "can-be", "takes"]
    tool := some ("clang", "--version"), compiled := false
    -- A few files of C next to a program in Go must not need Clang: Go says itself which symbols it needs, and those stay open. So a failure opens nothing else.
    meets := some "import \"C\""
    source := [("asked.go", include_str ".." / "readers" / "c" / "asked.go"),
      ("cxx.go", include_str ".." / "readers" / "c" / "cxx.go"),
      ("debug.go", include_str ".." / "readers" / "c" / "debug.go"),
      ("go.mod", include_str ".." / "readers" / "c" / "go.mod"),
      ("llvm.go", include_str ".." / "readers" / "c" / "llvm.go"),
      ("main.go", include_str ".." / "readers" / "c" / "main.go"),
      ("names.go", include_str ".." / "readers" / "c" / "names.go"),
      ("pen.go", include_str ".." / "readers" / "c" / "pen.go"),
      ("project.go", include_str ".." / "readers" / "c" / "project.go"),
      ("schema.go", include_str ".." / "readers" / "c" / "schema.go"),
      ("steps.go", include_str ".." / "readers" / "c" / "steps.go"),
      ("views.go", include_str ".." / "readers" / "c" / "views.go"),
      ("words.go", include_str ".." / "readers" / "c" / "words.go")]
    core := true
    build := ("go", ["build", "-o", "reader", "."]) },
  -- Only the Lean that made a compiled file can read it, so the reader is built with the Lean of the project.
  { name := "lean", file := "lean-toolchain", rels := ["states", "computes", "proves", "names", "runs"], fits := true
    tool := some ("lean", "--version")
    source := [("Cli/Registered/Derive.lean", include_str "Registered" / "Derive.lean"),
      ("Cli/Registered/Needs.lean", include_str "Registered" / "Needs.lean"),
      ("Cli/Registered/Quiet.lean", include_str "Registered" / "Quiet.lean"),
      ("Cli/Registered/Runs.lean", include_str "Registered" / "Runs.lean"),
      ("Asks.lean", include_str ".." / "readers" / "lean" / "Asks.lean"),
      ("Text.lean", include_str ".." / "readers" / "lean" / "Text.lean"),
      ("Commands.lean", include_str ".." / "readers" / "lean" / "Commands.lean"),
      ("Entries.lean", include_str ".." / "readers" / "lean" / "Entries.lean"),
      ("Built.lean", include_str ".." / "readers" / "lean" / "Built.lean"),
      ("Packages.lean", include_str ".." / "readers" / "lean" / "Packages.lean"),
      ("Imports.lean", include_str ".." / "readers" / "lean" / "Imports.lean"),
      ("Project.lean", include_str ".." / "readers" / "lean" / "Project.lean"),
      ("Patterns.lean", include_str ".." / "readers" / "lean" / "Patterns.lean"),
      ("Acts.lean", include_str ".." / "readers" / "lean" / "Acts.lean"),
      ("Acting.lean", include_str ".." / "readers" / "lean" / "Acting.lean"),
      ("Unfolds.lean", include_str ".." / "readers" / "lean" / "Unfolds.lean"),
      ("Names.lean", include_str ".." / "readers" / "lean" / "Names.lean"),
      ("Usages.lean", include_str ".." / "readers" / "lean" / "Usages.lean"),
      ("Links.lean", include_str ".." / "readers" / "lean" / "Links.lean"),
      ("Quiet.lean", include_str ".." / "readers" / "lean" / "Quiet.lean"),
      ("Runs.lean", include_str ".." / "readers" / "lean" / "Runs.lean"),
      ("Settings.lean", include_str ".." / "readers" / "lean" / "Settings.lean"),
      ("Copies.lean", include_str ".." / "readers" / "lean" / "Copies.lean"),
      ("Unfolded.lean", include_str ".." / "readers" / "lean" / "Unfolded.lean"),
      ("Ran.lean", include_str ".." / "readers" / "lean" / "Ran.lean"),
      ("Outside.lean", include_str ".." / "readers" / "lean" / "Outside.lean"),
      ("Main.lean", include_str ".." / "readers" / "lean" / "Main.lean")]
    -- Each file after the ones that it imports.
    build := ("sh", ["-ec", "for m in Cli/Registered/Derive Cli/Registered/Needs Cli/Registered/Quiet Cli/Registered/Runs Asks Text Commands Entries Built Packages Imports Project Patterns Acts " ++
      "Acting Unfolds Names Usages Links Quiet Runs Settings Copies Unfolded Ran Outside Main; do LEAN_PATH=. lean -o $m.olean -c $m.c $m.lean; done; leanc -O3 -o reader *.c Cli/Registered/*.c; rm -r *.c *.olean Cli"]) },
  -- The reader brings TypeScript 6. Version 7 is not faster here (`readers/README.md`).
  { name := "ts", file := "tsconfig.json", rels := ["uses", "can-be", "takes", "sends", "serves"]
    tool := some ("node", "--version"), compiled := false
    endings := [".ts", ".tsx", ".mts", ".cts", ".js", ".mjs", ".cjs", ".jsx"], meets := some "grpc|connectrpc|protobuf-ts"
    -- `readers/ts/clients.ts` has the same words, for clients and for servers.
    web := some ("\\bfetch\\b|\\bfetchEventSource\\b|\\bEventSource\\b|XMLHttpRequest|WebSocket|sendBeacon|new Request\\b|superagent|axios|[\"'](ky|got|undici|node-fetch|cross-fetch|isomorphic-fetch|" ++
      "ofetch|openapi-fetch|wretch|needle|request|phin|bent|tus-js-client|express|fastify|koa|koa-router|@koa/router|hono(/[^\"']*)?|@hono/[^\"']*|@?hapi(/hapi)?|restify|polka|h3|itty-router|elysia|next|@nestjs/(common|core)|@trpc/server(/[^\"']*)?)[\"']|[\"'](node:)?https?2?[\"']|(\\$|jQuery)\\.(ajax|get|post|getJSON)\\b")
    source := [(".gitignore", include_str ".." / "readers" / "ts" / ".gitignore"),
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
      ("start.sh", include_str ".." / "readers" / "ts" / "start.sh"),
      ("start.ts", include_str ".." / "readers" / "ts" / "start.ts"),
      ("steps.ts", include_str ".." / "readers" / "ts" / "steps.ts"),
      ("tsconfig.json", include_str ".." / "readers" / "ts" / "tsconfig.json")]
    core := true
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

/-- With which Go to build: not with an older one than the project has, since its type checker would refuse the code. Who set the variable wants something else. -/
def goFor (version : String) (set : Option String) : List (String × Option String) :=
  match set, (version.splitOn " ")[2]? with
  | none, some v => if v.startsWith "go1." then [("GOTOOLCHAIN", some (v ++ "+auto"))] else []
  | _, _ => []

#guard goFor "go version go1.27.5 linux/amd64" none == [("GOTOOLCHAIN", some "go1.27.5+auto")]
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
      let env := ("ELAN_TOOLCHAIN", none) :: if r.name == "go" then goFor version chosen else []
      discard <| sh r.build.1 r.build.2.toArray own.toString env.toArray
      IO.FS.rename (own / "reader") exe
    finally IO.FS.removeDirAll own
    return exe

/-- What it means that a reader did not run. A few files of JavaScript next to a program in Go must not need Node. -/
private def Reader.failed (r : Reader) (root why : String) : IO Found := do
  let all := Found.fail "reader" r.name r.rels why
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
  | some web => return if ← has web then .failHttp "reader" r.name r.rels why else { failed := all.failed }
  | none => return { failed := all.failed }

/-- What a reader finds, which is kept for as long as what it asked the disk has the same answers. -/
def Reader.read (r : Reader) (root : String) (onDisk : List String) (calls : List String) (direct : Bool := false) : IO Found := do
  let more := if direct then r.direct else []
  try
    let facts ← keptByAnswers root (if more.isEmpty then r.name else s!"direct-{r.name}") (hash (r.source, more ++ calls, Kept.version)) do
      -- Without it the reader could only say that a file is not found.
      let version ← match r.tool with | some (c, version) => sh c #[version] root | none => pure ""
      IO.ofExcept (Fact.parse r.name r.rels (← sh (← built r root version onDisk).toString (root :: more ++ calls).toArray root))
    IO.ofExcept (Found.ofFacts (grounded (if direct then facts else forWalk facts)))
  catch e => r.failed root (((toString e).take 600).copy)

/-- It changes with each change of the contract. -/
def contract : UInt64 := hash [include_str ".." / "Ir" / "Basic.lean", include_str "Codec.lean"]

/-- A walk follows what runs, and the values say that. So a name that is only written is no step of one, but for a language without steps. -/
def walkRefs (how : String) : Option String := if ["uses", "can-be", "gives", "imports", "type", "written", "text", "markup"].contains how then none else some how
/-- Who has to change something looks at each place that names it. -/
def directRefs (how : String) : Option String := if ["gives", "imports", "type", "written", "text", "markup"].contains how then some "uses" else some how

/-- All units of these readers, and why a reader has none. -/
private def unitsOfAll (rs : List Reader) (root : String) (onDisk : List String) : IO (List KeptUnits × List (List String × Found)) := do
  let running ← rs.mapM fun r => IO.asTask (prio := .dedicated) do
    let version ← match r.tool with | some (c, version) => sh c #[version] root | none => pure ""
    unitsOf root s!"{r.name}-{hash (r.source, version, contract, Ir.through)}" do Ir.start (← built r root version onDisk).toString [root] root
  let mut units := []
  let mut failed := []
  for (r, t) in rs.zip running do
    match ← IO.wait t with
    | .ok k => units := units ++ [k]
    | .error e => failed := failed ++ [(r.rels, ← r.failed root (((toString e).take 600).copy))]
  return (units, failed)

/-- What all of these found, solved as one program. A value can go from one language to another one. `direct`: with the tests. `names`: about who names what. -/
def readCore (rs : List Reader) (root : String) (onDisk calls : List String) (direct names : Bool) : IO (List (List String × Found)) := do
  let (kept, failed) ← unitsOfAll rs root onDisk
  if kept.isEmpty then return failed
  let rels := unique (rs.flatMap (·.rels))
  let name := " and ".intercalate (rs.map (·.name))
  try
    let facts ← keptFacts root s!"{if names then "names" else "walk"}{if direct then "T" else ""}{if calls.isEmpty then "" else s!"-{hash calls}"}" (kept.flatMap (·.keys)) do
      let us := (← kept.mapM (·.load)).flatten
      -- A walk from a program must not come to a test.
      let us := if direct then us else us.filter (!·.test)
      let typed := Std.HashMap.ofList (us.flatMap fun u => u.decls.map fun d => (d.name.text, d.shown))
      -- `It.At(of int)` is `It.At` for one argument of the type.
      let shown (t : String) : String := (typed[t]?).getD <| match t.splitOn "(of " with
        | g :: r@(_ :: _) => s!"{typed.getD g g}(of {"(of ".intercalate r}"
        | _ => t
      if names then
        -- What JavaScript gets to by a name that only a run knows, no checker says.
        let by_ := if rs.any (·.name == "ts") then some "TypeScript" else none
        return Ir.named shown rels name directRefs by_ us ++ Ir.callsFor calls shown us
      let s ← Ir.solved shown (rels ++ Ir.Program.libraryRels) name walkRefs us
      unless s.ok do throw (.userError "the check refuses the answer")
      -- What `It.At(of int)` can be, `It.At` can be too.
      -- A name of another language can begin in the same way.
      let programs := if rs.length == 1 then Ir.programs shown (["uses", "can-be", "takes"] ++ Ir.Program.libraryRels) us else []
      return s.facts ++ programs ++ Ir.callsFor calls shown us ++ s.facts.filterMap fun
        | .link u l => if l.rel == "takes" then (genericOf l.src).map fun g => .link u { l with src := g } else none
        | .hole u h => if h.rel == "takes" then (h.src.name?.bind genericOf).map fun g => .hole u { h with src := .name g } else none
        | _ => none
    return (rels, ← IO.ofExcept (Found.ofFacts (grounded facts))) :: failed
  catch e => return (rels, .fail "reader" name rels (((toString e).take 600).copy)) :: failed

end Cli
