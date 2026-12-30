module

public import Cli.Found
public import Cli.Passed
public import Cli.Store
public import Cli.Found.Kept
-- The reader for Lean has the text of these, so a change of one has to build this file again.
import Cli.Registered.Needs
import Cli.Registered.Quiet
import Cli.Registered.Runs

public section

/-!
# The readers that come with Mitos and are not written in Lean

The program carries their source. A reader is built once for a user, and its output is kept under `.git` for the
exact files that it read.
-/

namespace Cli
open Mitos

/-- Files that a reader reads wherever they are. -/
structure Besides where
  /-- Files with these names count, and they can name folders outside of the repository that are read too. -/
  leads : List String
  names : List String
  endings : List String

structure Reader where
  name : String
  /-- It runs only if the repository has a file with this name. -/
  file : String
  /-- It also runs if a file ends like this. -/
  endings : List String := []
  /-- If it fails and no text of a package, a lock file or a source has this pattern, it could not have found anything about
  the code of another language. Then only questions about names are not known. -/
  meets : Option String := none
  rels : List String
  /-- The program that it needs, and how to ask for its version. -/
  tool : Option (String × String) := none
  source : List (String × String)
  /-- Commands whose output changes when the result can. -/
  env : List (String × List String) := []
  /-- What it reads that the Git tree of the repository can lack. -/
  besides : Option Besides := none
  /-- It lists what it asked the disk, so neither `env` nor `besides` nor the tree is needed. -/
  asks : Bool := false
  build : String × List String
  /-- What to add to the call for a question about direct uses. Then it reads the tests too, if it does not read them like other code. -/
  direct : List String := []
  /-- The build also needs the text of `file`, because the reader has to fit the project. -/
  fits : Bool := false

def readers : List Reader := [
  { name := "go", file := "go.mod", rels := ["uses", "can-be", "takes", "sends", "serves"]
    tool := some ("go", "version")
    source := [("anyflow.go", include_str ".." / "readers" / "go" / "anyflow.go"), ("asked.go", include_str ".." / "readers" / "go" / "asked.go"),
      ("asks.go", include_str ".." / "readers" / "go" / "asks.go"), ("before.go", include_str ".." / "readers" / "go" / "before.go"),
      ("broken.go", include_str ".." / "readers" / "go" / "broken.go"),
      ("brokenends.go", include_str ".." / "readers" / "go" / "brokenends.go"),
      ("brokenholes.go", include_str ".." / "readers" / "go" / "brokenholes.go"),
      ("calls.go", include_str ".." / "readers" / "go" / "calls.go"),
      ("code.go", include_str ".." / "readers" / "go" / "code.go"),
      ("connect.go", include_str ".." / "readers" / "go" / "connect.go"),
      ("expressions.go", include_str ".." / "readers" / "go" / "expressions.go"),
      ("flow.go", include_str ".." / "readers" / "go" / "flow.go"),
      ("generic.go", include_str ".." / "readers" / "go" / "generic.go"),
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
      ("places.go", include_str ".." / "readers" / "go" / "places.go"),
      ("programs.go", include_str ".." / "readers" / "go" / "programs.go"),
      ("reachable.go", include_str ".." / "readers" / "go" / "reachable.go"),
      ("reflection.go", include_str ".." / "readers" / "go" / "reflection.go"),
      ("registrations.go", include_str ".." / "readers" / "go" / "registrations.go"),
      ("repair.go", include_str ".." / "readers" / "go" / "repair.go"),
      ("repository.go", include_str ".." / "readers" / "go" / "repository.go"),
      ("rules.go", include_str ".." / "readers" / "go" / "rules.go"),
      ("sites.go", include_str ".." / "readers" / "go" / "sites.go"),
      ("statements.go", include_str ".." / "readers" / "go" / "statements.go"),
      ("syntax.go", include_str ".." / "readers" / "go" / "syntax.go"),
      ("testonly.go", include_str ".." / "readers" / "go" / "testonly.go"),
      ("tests.go", include_str ".." / "readers" / "go" / "tests.go"),
      ("together.go", include_str ".." / "readers" / "go" / "together.go"),
      ("unloaded.go", include_str ".." / "readers" / "go" / "unloaded.go"),
      ("valuecalls.go", include_str ".." / "readers" / "go" / "valuecalls.go"),
      ("values.go", include_str ".." / "readers" / "go" / "values.go"),
      ("go.mod", include_str ".." / "readers" / "go" / "go.mod"),
      ("go.sum", include_str ".." / "readers" / "go" / "go.sum")]
    asks := true
    direct := ["--direct"]
    build := ("go", ["build", "-o", "reader", "."]) },
  -- Only the Lean that made a compiled file can read it, so the reader is built with the Lean of the project.
  { name := "lean", file := "lean-toolchain", rels := ["states", "computes", "proves", "names", "runs"], fits := true
    source := [("Cli/Registered/Derive.lean", include_str "Registered" / "Derive.lean"),
      ("Cli/Registered/Needs.lean", include_str "Registered" / "Needs.lean"),
      ("Cli/Registered/Quiet.lean", include_str "Registered" / "Quiet.lean"),
      ("Cli/Registered/Runs.lean", include_str "Registered" / "Runs.lean"),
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
      ("Main.lean", include_str ".." / "readers" / "lean" / "Main.lean")]
    -- Git ignores what Lake builds, and it can ignore a manifest, what overrides it and generated code. A trace has the hash of each file that it made.
    env := [("sh", ["-c", "find . -not -path '*/.lake/packages/*' '(' -name '*.trace' -path '*/.lake/build/lib/*' -o -name '*.lean' -not -path '*/.lake/*' -o -name lake-manifest.json -o -path '*/.lake/package-overrides.json' ')' -exec cksum {} + | sort"])]
    -- Each file after the ones that it imports.
    build := ("sh", ["-ec", "for m in Cli/Registered/Derive Cli/Registered/Needs Cli/Registered/Quiet Cli/Registered/Runs Text Commands Entries Built Packages Imports Project Patterns Acts " ++
      "Acting Unfolds Names Usages Links Quiet Runs Settings Copies Unfolded Ran Main; do LEAN_PATH=. lean -o $m.olean -c $m.c $m.lean; done; leanc -O3 -o reader *.c Cli/Registered/*.c; rm -r *.c *.olean Cli"]) },
  -- The reader brings TypeScript 6. Version 7 is not faster here (`readers/README.md`).
  { name := "ts", file := "tsconfig.json", rels := ["uses", "can-be", "takes", "sends", "serves"]
    tool := some ("node", "--version")
    endings := [".js", ".mjs", ".cjs", ".jsx"], meets := some "grpc|connectrpc|protobuf-ts"
    source := [("main.ts", include_str ".." / "readers" / "ts" / "main.ts"), ("lines.ts", include_str ".." / "readers" / "ts" / "lines.ts"),
      ("out.ts", include_str ".." / "readers" / "ts" / "out.ts"), ("names.ts", include_str ".." / "readers" / "ts" / "names.ts"),
      ("projects.ts", include_str ".." / "readers" / "ts" / "projects.ts"), ("program.ts", include_str ".." / "readers" / "ts" / "program.ts"),
      ("imports.ts", include_str ".." / "readers" / "ts" / "imports.ts"), ("code.ts", include_str ".." / "readers" / "ts" / "code.ts"),
      ("values.ts", include_str ".." / "readers" / "ts" / "values.ts"), ("implementations.ts", include_str ".." / "readers" / "ts" / "implementations.ts"),
      ("implicit.ts", include_str ".." / "readers" / "ts" / "implicit.ts"), ("flow.ts", include_str ".." / "readers" / "ts" / "flow.ts"), ("rpc.ts", include_str ".." / "readers" / "ts" / "rpc.ts"), ("tsconfig.json", include_str ".." / "readers" / "ts" / "tsconfig.json"),
      ("start.sh", include_str ".." / "readers" / "ts" / "start.sh"), ("package.json", include_str ".." / "readers" / "ts" / "package.json"), ("package-lock.json", include_str ".." / "readers" / "ts" / "package-lock.json")]
    -- Git ignores packages and most generated code. Each installer leaves a file in node_modules that says what is there.
    env := [("node", ["--version"]), ("sh", ["-c", "find . -name .git -prune -o -path '*/node_modules/.*' -type f -exec cksum {} + -o " ++
      "-path '*/node_modules/*' -prune -print -o -type f \\( -name '*.ts' -o -name '*.tsx' -o -name '*.mts' -o -name '*.cts' -o -name '*.js' -o -name '*.mjs' -o -name '*.cjs' -o -name '*.jsx' \\) -exec cksum {} + | sort"])]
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

/-- Build the reader once for each version of its source. -/
private def built (r : Reader) (root : String) (onDisk : List String) : IO System.FilePath := do
  -- The one nearest to the root speaks for the project.
  let first := (onDisk.filter (named r)).mergeSort (fun a b => (a.splitOn "/").length ≤ (b.splitOn "/").length) |>.head?
  let source ← match r.fits, first with
    | true, some f => do pure ((r.file, ← IO.FS.readFile s!"{root}/{f}") :: r.source)
    | _, _ => pure r.source
  let dir := (← home) / "mitos" / s!"{r.name}-{hash source}"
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
      discard <| sh r.build.1 r.build.2.toArray own.toString #[("ELAN_TOOLCHAIN", none)]
      IO.FS.rename (own / "reader") exe
    finally IO.FS.removeDirAll own
    return exe

/-- Folders that a `go.mod` or a `go.work` names: each word outside of a comment that is written like a path. -/
def foldersIn (text : String) : List String :=
  let words (l : String) := ((l.splitOn "//").head!.split fun c => c.isWhitespace || ['"', '`', '(', ')'].contains c).toList.map (·.copy)
  ((text.splitOn "\n").flatMap words).filter fun w => ["/", "./", "../"].any (w.startsWith ·) || w == "." || w == ".."

#guard foldersIn "module x // ../no\nreplace (\n\ta => ../a\n\tb => \"/my/b\"\n)\nrequire c/../d v1.0.0\nuse ..\n" == ["../a", "/my/b", ".."]

/-- The folders outside of `root` that the files of these names lead to, also through a file that is outside itself. -/
private def outside (root : String) (leads start : List String) : IO (List String) := do
  let root ← IO.FS.realPath root
  let mut todo : List System.FilePath := start.map fun (f : String) => root / (f : System.FilePath)
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  while true do
    let file :: rest := todo | break
    todo := rest
    let text ← try IO.FS.readFile file catch _ => pure ""
    for f in foldersIn text do
      let path := System.FilePath.mk f
      -- Nothing is there, or it is no folder. If that changes, the folder is found then.
      let some dir ← (try some <$> IO.FS.realPath (if path.isAbsolute then path else file.parent.getD root / path) catch _ => pure none) | continue
      if dir == root || dir.toString.startsWith s!"{root}/" || seen.contains dir.toString || !(← dir.isDir) then continue
      seen := seen.insert dir.toString
      out := out.push dir.toString
      todo := todo ++ leads.map fun (f : String) => dir / (f : System.FilePath)
  return out.toList

/-- The hash of each file of a folder that counts, with its path. This needs no other program: a machine can have Go and no `sh`. -/
private partial def hashes (b : Besides) (dir : System.FilePath) (out : Array (String × UInt64)) : IO (Array (String × UInt64)) := do
  let mut out := out
  for e in (← try dir.readDir catch _ => pure #[]) do
    let name := e.fileName
    if name == ".git" then continue
    -- A link to a folder is not followed, as in Go. It can go in a circle.
    if (← try some <$> e.path.symlinkMetadata catch _ => pure none).any (·.type == .dir) then out ← hashes b e.path out
    else if b.leads.contains name || b.names.contains name || b.endings.any (name.endsWith ·) then
      out := out.push (e.path.toString, ← try hash <$> IO.FS.readBinFile e.path catch _ => pure 0)
  return out

/-- What it means that a reader did not run. A few files of JavaScript next to a program in Go must not need Node. -/
private def Reader.failed (r : Reader) (root why : String) : IO Found := do
  let all := Found.fail "reader" r.name r.rels why
  let some pattern := r.meets | return all
  let grep (args : Array String) := IO.Process.output { cmd := "git", cwd := some root, args := #["grep", "--untracked", "-qIE"] ++ args }
  let code ← grep (#[pattern, "--", "*package.json", "*package-lock.json", "*yarn.lock", "*pnpm-lock.yaml", "*bun.lock"] ++
    [".js", ".mjs", ".cjs", ".jsx", ".ts", ".tsx", ".mts", ".cts", ".vue", ".svelte", ".astro", ".mdx"].toArray.map ("*" ++ ·))
  -- A page runs only a script that has an end.
  let page ← grep #["--all-match", "-e", pattern, "-e", "</[sS][cC][rR][iI][pP][tT]", "--", "*.html"]
  -- Git ends with 1 if it found nothing.
  return if code.exitCode == 1 && page.exitCode == 1 then { failed := all.failed } else all

/-- The output of a reader, which is kept for the files that it read. -/
def Reader.read (r : Reader) (root tree : String) (onDisk : List String) (calls : List String) (direct : Bool := false) : IO Found := do
  let more := if direct then r.direct else []
  try
    let make : IO (List Fact) := do
      -- Without it the reader could only say that a file is not found.
      if let some (c, version) := r.tool then discard <| sh c #[version] root
      IO.ofExcept (Fact.parse r.name r.rels (← sh (← built r root onDisk).toString (root :: more ++ calls).toArray root))
    let key (tree : String) (onDisk : List String) : IO UInt64 := do
      let env ← r.env.mapM fun (c, as) => sh c as.toArray root
      let seen ← match r.besides with
        | none => pure #[]
        | some b =>
          -- A `go.work` can be in a folder above, and Go says where.
          let work := (env.flatMap lines).filter fun l => b.leads.any fun f => l.endsWith s!"/{f}"
          let far ← outside root b.leads (onDisk.filter (fun f => b.leads.contains (f.splitOn "/").getLast!) ++ work)
          let texts ← work.mapM fun (f : String) => try hash <$> IO.FS.readBinFile f catch _ => pure 0
          let all ← (root :: far).foldlM (init := #[]) fun out (d : String) => hashes b d out
          pure (all.qsort (·.1 < ·.1) ++ (work.zip texts).toArray)
      return hash (tree, env, seen, r.source, more ++ calls, Kept.version)
    let load (b : ByteArray) : Option (List Fact) := (Snapshot.load b).map (·.facts)
    let name := if more.isEmpty then r.name else s!"direct-{r.name}"
    let facts ← if r.asks then keptByAnswers root name (hash (r.source, more ++ calls, Kept.version)) make else
      kept load (fun fs => Snapshot.save { facts := fs }) root name (← key tree onDisk) (do key (← treeOf root) (← files root)) make
    IO.ofExcept (Found.ofFacts facts)
  catch e => r.failed root (((toString e).take 600).copy)

end Cli
