module

public import Cli.Found
public import Cli.Passed
public import Cli.Store
public import Cli.Found.Kept
public import Cli.Units
import Ir.Trial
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
  /-- The build also needs the text of `file`, because the reader has to fit the project. -/
  fits : Bool := false

def readers : List Reader := [
  { name := "go", file := "go.mod", rels := ["uses", "can-be", "takes", "sends", "serves", "forwards"]
    tool := some ("go", "version")
    source := [("anyflow.go", include_str ".." / "readers" / "go" / "anyflow.go"), ("asked.go", include_str ".." / "readers" / "go" / "asked.go"),
      ("asks.go", include_str ".." / "readers" / "go" / "asks.go"), ("before.go", include_str ".." / "readers" / "go" / "before.go"),
      ("behind.go", include_str ".." / "readers" / "go" / "behind.go"),
      ("broken.go", include_str ".." / "readers" / "go" / "broken.go"),
      ("brokenends.go", include_str ".." / "readers" / "go" / "brokenends.go"),
      ("brokenholes.go", include_str ".." / "readers" / "go" / "brokenholes.go"),
      ("calls.go", include_str ".." / "readers" / "go" / "calls.go"),
      ("code.go", include_str ".." / "readers" / "go" / "code.go"),
      ("connect.go", include_str ".." / "readers" / "go" / "connect.go"),
      ("expressions.go", include_str ".." / "readers" / "go" / "expressions.go"),
      ("flow.go", include_str ".." / "readers" / "go" / "flow.go"),
      ("gateway.go", include_str ".." / "readers" / "go" / "gateway.go"),
      ("generic.go", include_str ".." / "readers" / "go" / "generic.go"),
      ("givesback.go", include_str ".." / "readers" / "go" / "givesback.go"),
      ("grpc.go", include_str ".." / "readers" / "go" / "grpc.go"),
      ("handover.go", include_str ".." / "readers" / "go" / "handover.go"),
      ("held.go", include_str ".." / "readers" / "go" / "held.go"),
      ("holds.go", include_str ".." / "readers" / "go" / "holds.go"),
      ("implementations.go", include_str ".." / "readers" / "go" / "implementations.go"),
      ("intercept.go", include_str ".." / "readers" / "go" / "intercept.go"),
      ("keeps.go", include_str ".." / "readers" / "go" / "keeps.go"),
      ("library.go", include_str ".." / "readers" / "go" / "library.go"),
      ("linked.go", include_str ".." / "readers" / "go" / "linked.go"),
      ("links.go", include_str ".." / "readers" / "go" / "links.go"),
      ("load.go", include_str ".." / "readers" / "go" / "load.go"),
      ("lost.go", include_str ".." / "readers" / "go" / "lost.go"),
      ("main.go", include_str ".." / "readers" / "go" / "main.go"),
      ("module.go", include_str ".." / "readers" / "go" / "module.go"),
      ("names.go", include_str ".." / "readers" / "go" / "names.go"),
      ("onlycalled.go", include_str ".." / "readers" / "go" / "onlycalled.go"),
      ("out.go", include_str ".." / "readers" / "go" / "out.go"),
      ("overlay.go", include_str ".." / "readers" / "go" / "overlay.go"),
      ("pathuse.go", include_str ".." / "readers" / "go" / "pathuse.go"),
      ("places.go", include_str ".." / "readers" / "go" / "places.go"),
      ("pools.go", include_str ".." / "readers" / "go" / "pools.go"),
      ("programs.go", include_str ".." / "readers" / "go" / "programs.go"),
      ("reachable.go", include_str ".." / "readers" / "go" / "reachable.go"),
      ("reflection.go", include_str ".." / "readers" / "go" / "reflection.go"),
      ("registrations.go", include_str ".." / "readers" / "go" / "registrations.go"),
      ("repair.go", include_str ".." / "readers" / "go" / "repair.go"),
      ("repository.go", include_str ".." / "readers" / "go" / "repository.go"),
      ("routepath.go", include_str ".." / "readers" / "go" / "routepath.go"),
      ("routers.go", include_str ".." / "readers" / "go" / "routers.go"),
      ("routes.go", include_str ".." / "readers" / "go" / "routes.go"),
      ("rules.go", include_str ".." / "readers" / "go" / "rules.go"),
      ("sites.go", include_str ".." / "readers" / "go" / "sites.go"),
      ("statements.go", include_str ".." / "readers" / "go" / "statements.go"),
      ("syntax.go", include_str ".." / "readers" / "go" / "syntax.go"),
      ("tagged.go", include_str ".." / "readers" / "go" / "tagged.go"),
      ("testonly.go", include_str ".." / "readers" / "go" / "testonly.go"),
      ("tests.go", include_str ".." / "readers" / "go" / "tests.go"),
      ("together.go", include_str ".." / "readers" / "go" / "together.go"),
      ("types.go", include_str ".." / "readers" / "go" / "types.go"),
      ("unloaded.go", include_str ".." / "readers" / "go" / "unloaded.go"),
      ("unsure.go", include_str ".." / "readers" / "go" / "unsure.go"),
      ("valuecalls.go", include_str ".." / "readers" / "go" / "valuecalls.go"),
      ("values.go", include_str ".." / "readers" / "go" / "values.go"),
      ("whence.go", include_str ".." / "readers" / "go" / "whence.go"),
      ("whencelist.go", include_str ".." / "readers" / "go" / "whencelist.go"),
      ("whenceread.go", include_str ".." / "readers" / "go" / "whenceread.go"),
      ("workspace.go", include_str ".." / "readers" / "go" / "workspace.go"),
      ("go.mod", include_str ".." / "readers" / "go" / "go.mod"),
      ("go.sum", include_str ".." / "readers" / "go" / "go.sum")]
    direct := ["--direct"]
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
    source := [("main.ts", include_str ".." / "readers" / "ts" / "main.ts"), ("asked.ts", include_str ".." / "readers" / "ts" / "asked.ts"), ("lines.ts", include_str ".." / "readers" / "ts" / "lines.ts"),
      ("out.ts", include_str ".." / "readers" / "ts" / "out.ts"), ("names.ts", include_str ".." / "readers" / "ts" / "names.ts"),
      ("projects.ts", include_str ".." / "readers" / "ts" / "projects.ts"), ("program.ts", include_str ".." / "readers" / "ts" / "program.ts"),
      ("imports.ts", include_str ".." / "readers" / "ts" / "imports.ts"), ("code.ts", include_str ".." / "readers" / "ts" / "code.ts"),
      ("written.ts", include_str ".." / "readers" / "ts" / "written.ts"),
      ("values.ts", include_str ".." / "readers" / "ts" / "values.ts"), ("implementations.ts", include_str ".." / "readers" / "ts" / "implementations.ts"),
      ("accessors.ts", include_str ".." / "readers" / "ts" / "accessors.ts"), ("alone.ts", include_str ".." / "readers" / "ts" / "alone.ts"), ("implicit.ts", include_str ".." / "readers" / "ts" / "implicit.ts"), ("flow.ts", include_str ".." / "readers" / "ts" / "flow.ts"), ("library.ts", include_str ".." / "readers" / "ts" / "library.ts"), ("rpc.ts", include_str ".." / "readers" / "ts" / "rpc.ts"),
      ("http.ts", include_str ".." / "readers" / "ts" / "http.ts"), ("clients.ts", include_str ".." / "readers" / "ts" / "clients.ts"), ("texts.ts", include_str ".." / "readers" / "ts" / "texts.ts"), ("route.ts", include_str ".." / "readers" / "ts" / "route.ts"), ("tsconfig.json", include_str ".." / "readers" / "ts" / "tsconfig.json"),
      ("start.sh", include_str ".." / "readers" / "ts" / "start.sh"), ("package.json", include_str ".." / "readers" / "ts" / "package.json"), ("package-lock.json", include_str ".." / "readers" / "ts" / "package-lock.json")]
    build := ("npm", ["run", "--silent", "build"]) }]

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

/-- The program of a reader that speaks the contract of `Ir/Basic.lean`, for a trial: `MITOS_CORE_go=<program>`. -/
def Reader.core (r : Reader) (names : Bool) : IO (Option String) := if names && !Ir.Trial.hasRefs r.name then pure none else IO.getEnv s!"MITOS_CORE_{r.name}"

/-- It changes with each change of the contract. -/
def contract : UInt64 := hash [include_str ".." / "Ir" / "Basic.lean", include_str "Codec.lean"]

/-- A walk follows what runs, and the values say that. So a name that is only written is no step of one, but for a language without steps. -/
def walkRefs (how : String) : Option String := if ["uses", "can-be", "gives", "imports", "type", "written", "text", "markup"].contains how then none else some how
/-- Who has to change something looks at each place that names it. -/
def directRefs (how : String) : Option String := if ["gives", "imports", "type", "written", "text", "markup"].contains how then some "uses" else some how

/-- What all of these found, solved as one program. A value can go from one language to another one. -/
def readCore (rs : List (Reader × String)) (root : String) (onDisk : List String) (direct names : Bool) : IO (List String × Found) := do
  let rels := unique (rs.flatMap (·.1.rels)) 
  let name := " and ".intercalate (rs.map (·.1.name))
  try
    let mods ← (onDisk.filter fun f => (f.splitOn "/").getLast! == "go.mod").filterMapM fun f => do
      let text ← IO.FS.readFile s!"{root}/{f}"
      return (((lines text).map (·.replace "\t" " ")).find? (·.startsWith "module ")).map fun l => (((l.drop 7).toString.splitOn "//").headD "" |>.trimAscii.copy |>.replace "\"" "", ((f.dropSuffix? "go.mod").map (·.copy)).getD "" |> fun d => ((d.dropSuffix? "/").map (·.copy)).getD d)
    let running ← rs.mapM fun (r, prog) => IO.asTask (prio := .dedicated) do
      let exe ← System.FilePath.metadata prog
      unitsOf root s!"{r.name}-{hash (prog, exe.byteSize, exe.modified.sec, exe.modified.nsec, contract, Ir.through)}" (Ir.start prog [root] root)
    let kept ← running.mapM fun t => do IO.ofExcept (← IO.wait t)
    let facts ← keptFacts root s!"{if names then "names" else "walk"}{if direct then "-tests" else ""}" (kept.flatMap (·.keys)) do
      let us := (← kept.mapM (·.load)).flatten.map (Ir.Trial.withDecls mods)
      -- A walk from a program must not come to a test.
      let us := if direct then us else us.filter (!·.test)
      let typed := Std.HashMap.ofList (us.flatMap fun u => u.decls.map fun d => (d.name.text, d.shown))
      -- `It.At(of int)` is `It.At` for one argument of the type.
      let shown (t : String) : String := (typed[t]?).getD <| match t.splitOn "(of " with
        | g :: r@(_ :: _) => s!"{typed.getD g (Ir.Trial.goName mods g)}(of {"(of ".intercalate r}"
        | _ => Ir.Trial.goName mods t
      if names then
        -- What JavaScript gets to by a name that only a run knows, no checker says.
        let by_ := if rs.any (·.1.name == "ts") then some "TypeScript" else none
        return Ir.named shown rels name directRefs by_ us
      let s ← Ir.solved (Ir.Trial.rulesOf (rs.map (·.1.name))) Ir.Trial.goWild shown (rels ++ Ir.Program.libraryRels) name walkRefs us
      unless s.ok do throw (.userError "the check refuses the answer")
      -- What `It.At(of int)` can be, `It.At` can be too.
      return s.facts ++ s.facts.filterMap fun
        | .link u l => if l.rel == "takes" then (genericOf l.src).map fun g => .link u { l with src := g } else none
        | .hole u h => if h.rel == "takes" then (h.src.name?.bind genericOf).map fun g => .hole u { h with src := .name g } else none
        | _ => none
    return (rels, ← IO.ofExcept (Found.ofFacts (grounded facts)))
  catch e => return (rels, .fail "reader" name rels (((toString e).take 600).copy))

end Cli
