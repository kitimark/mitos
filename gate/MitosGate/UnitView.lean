module

public import MitosGate.Util
public import Std.Data.HashMap

@[expose] public section

/-!
Running one CI unit with only the files it declares (`plan/ci-cache.md`, Keeping the graph honest).
`mitos-gate units plan` writes one file per unit under `.lake/units/plan/`, which lists what the unit
declares. Once those files are there, the runners of the suites, the cheat cases and the plugins start
each unit in a view: a folder with those files alone, mounted over the checkout at the checkout's own path.
The view has no Git objects of the checkout, and of the build only the output of the modules that the
unit builds on. A file that is not there cannot be read, so a unit that needs it fails.

A plan is of the checkout as it was. After an edit, list the units again, or remove `.lake/units` to run
without views.

This module does not know the table of units. The runners import it, so a new row changes no key but
its own.
-/

namespace MitosGate.UnitView

open System (FilePath)

/-- One line of a unit's plan. -/
inductive Item where
  /-- A file that the unit builds on: it gets the source and what Lake built from it. -/
  | source (path : String)
  /-- A file that the unit only reads. -/
  | text (path : String)
  /-- A command of the gate binary that the unit may run. -/
  | command (name : String)
  /-- The unit builds in the checkout, so it gets copies of Lake's output that it may write. -/
  | builds
  /-- The unit runs in the whole checkout. -/
  | whole
  deriving DecidableEq, Repr

def Item.render : Item → String
  | .source p => "+" ++ p
  | .text p => "=" ++ p
  | .command c => "!" ++ c
  | .builds => "%"
  | .whole => "*"

def Item.parse (s : String) : Option Item :=
  match s.toList with
  | '+' :: p => some (.source (String.ofList p))
  | '=' :: p => some (.text (String.ofList p))
  | '!' :: c => some (.command (String.ofList c))
  | ['%'] => some .builds
  | ['*'] => some .whole
  | _ => none

/-- The file that a line puts in the view. -/
def Item.path? : Item → Option String
  | .source p | .text p => some p
  | _ => none

/-- **A plan is read as it was written.** -/
theorem Item.parse_render (i : Item) : parse i.render = some i := by
  cases i <;> simp [render, parse]

/-- The Lake packages here, each with the source folders of its own libraries. -/
def packages : List (String × List String) :=
  [ (".", ["gate", "gate/vendor/l4yaml", "gate-test", "tools"]), ("core", ["core"]),
    ("examples/acme", ["examples/acme"]), ("run", ["run"]), ("eval/mutants", ["eval/mutants"]),
    ("eval/score", ["eval/score", "run"]), ("eval/diff", ["eval/diff"]) ]

/-- Where Lake may have put what it built from the module at `path`: a package, and the module's file
below each of `buildDirs` of the package, without its extension. -/
def outputs (path : String) : List (String × String) :=
  if !path.endsWith ".lean" then [] else
    packages.flatMap fun (pkg, dirs) => (dirs.filter fun d => (d ++ "/").isPrefixOf path).map
      fun d => (pkg, ((path.drop (d.length + 1)).dropEnd 5).toString)

/-- The folders where Lake puts what it builds from a module. -/
def buildDirs : List String := [".lake/build/lib/lean", ".lake/build/ir"]

#guard outputs "gate/MitosGate/Util.lean" == [(".", "MitosGate/Util")]
#guard outputs "run/MitosRun.lean" == [("run", "MitosRun"), ("eval/score", "MitosRun")]
#guard outputs "gate/Main.lean" == [(".", "Main")]
#guard outputs "core/lakefile.toml" == []

/-- The variable that lists the commands of the gate that a unit may run. -/
def commandsVar : String := "MITOS_UNIT_COMMANDS"

/-- Whether the gate binary may run `args` here. Without the variable it may run anything, so this finds a
forgotten declaration, and does not stop a suite that clears its environment. -/
def permits (allowed : Option String) (args : List String) : Bool :=
  match allowed, args with
  | some names, c :: _ => (names.splitOn " ").contains c
  | _, _ => true

#guard permits none ["accept"] && permits (some "accept lint") ["lint", "x"]
#guard !permits (some "accept lint") ["core"] && !permits (some "") ["core"]

/-- What a view shows of the checkout beside its own files, read-only: the pinned packages and the
programs that Lake linked. No unit with a view runs the programs of `run/`, and `check/run-boundary` removes them. -/
def shown : List String :=
  "core/.lake/packages" :: (packages.filter (·.1 != "run")).map (·.1 ++ "/.lake/build/bin")

/-- What a view shares with the checkout and may write: the builds of core for judging, each stored
under the digest of what it was built from. -/
def judgeCore : String := ".lake/judge-core"

/-- The command line that runs a command with the folder `view` in place of the checkout `root`. `there`
is the part of `shown` that exists. What Lake built is read-only: the view holds it as links to the
checkout's own files, or as copies when `builds`, and then the unit may write them. -/
def argv (root view : FilePath) (there commands : List String) (builds : Bool) : Array String :=
  let output : List String := if builds then [] else
    packages.flatMap fun (pkg, _) => buildDirs.map fun d => pkg ++ "/" ++ d
  let at_ (p : String) := (root / p).toString
  #["bwrap", "--dev-bind", "/", "/", "--unshare-pid", "--proc", "/proc", "--die-with-parent",
    "--bind", view.toString, root.toString] ++
    there.toArray.flatMap (fun p => #["--ro-bind", at_ p, at_ p]) ++
    output.toArray.flatMap (fun (p : String) => #["--ro-bind", (view / p).toString, at_ p]) ++
    #["--bind", at_ judgeCore, at_ judgeCore, "--setenv",
      commandsVar, " ".intercalate commands, "--chdir", root.toString, "--"]

/-! ## Glue -/

def planDir (root : FilePath) : FilePath := root / ".lake" / "units" / "plan"

def planFile (root : FilePath) (unit : String) : FilePath := planDir root / (unit ++ ".plan")

/-- Whether the runners use views here. A view holds no plan, so nothing in it does. -/
def enabled (root : FilePath) : IO Bool := (planDir root).isDir

/-- What the unit declares. A name that no plan has is an error, so no unit runs unrestricted because
the table does not know it. -/
def read (root : FilePath) (unit : String) : IO (List Item) := do
  let file := planFile root unit
  unless ← file.pathExists do
    throw <| IO.userError s!"no plan for the CI unit {unit}: run mitos-gate units plan"
  (((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty)).mapM fun line =>
    match Item.parse line with
    | some i => pure i
    | none => throw <| IO.userError s!"{file}: {(repr line).pretty} is no line of a plan"

def ok (root : FilePath) (cmd : String) (args : Array String) (stdin : String := "") : IO Unit := do
  let out ← IO.Process.output { cmd, args, cwd := some root } (some stdin)
  unless out.exitCode == 0 do throw <| IO.userError s!"{cmd} {args} failed: {out.stderr}"

/-- Fill the empty folder `view`. A lane deletes files that it does not read, so a declared file can be
missing, and is then missing in the view. -/
def fill (root view : FilePath) (items : List Item) : IO Unit := do
  let mut files := #[]
  for i in items do
    let some p := i.path? | continue
    if (← (root / p).symlinkMetadata.toBaseIO).toOption.any (·.type == .file) then
      files := files.push p
  ok root "xargs" #["-0", "-r", "cp", "--preserve=mode,timestamps", "--parents", "-t", view.toString,
    "--"] ("\x00".intercalate files.toList)
  let git := #["-c", "user.name=mitos", "-c", "user.email=mitos@example.invalid",
    "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "-c", "gc.auto=0", "-c", "maintenance.auto=false"]
  ok view "git" (git ++ #["init", "-q"])
  ok view "git" (git ++ #["add", "-A", "-f"])
  ok view "git" (git ++ #["commit", "-q", "--allow-empty", "-m", "The declared files of a CI unit"])
  let copies := items.contains .builds
  let put (src dst : FilePath) : IO Unit := do
    if copies then copyFile src dst
    -- A link fails between two file systems.
    else try IO.FS.hardLink src dst catch _ => copyFile src dst
  for p in judgeCore :: shown do IO.FS.createDirAll (view / p)
  let mut listed : Std.HashMap String (Array IO.FS.DirEntry) := {}
  for (pkg, _) in packages do for d in buildDirs do IO.FS.createDirAll (view / pkg / d)
  for i in items do
    let .source p := i | continue
    for (pkg, stem) in outputs p do for d in buildDirs do
      let some dir := (FilePath.mk pkg / d / stem).parent | continue
      unless ← (root / dir).isDir do continue
      unless listed.contains dir.toString do
        IO.FS.createDirAll (view / dir)
        listed := listed.insert dir.toString (← (root / dir).readDir)
      let some name := (FilePath.mk stem).fileName | continue
      for e in listed.getD dir.toString #[] do
        if e.fileName.startsWith (name ++ ".") then
          put e.path (view / dir / e.fileName)

/-- Run `act` with the folder that holds the files of the unit `unit`, and the words that go before a
command to run it with that folder in place of the checkout. A unit that runs in the whole checkout
gets the checkout and no words. The view is removed at the end. -/
def within (root : FilePath) (unit : String) (act : FilePath → Array String → IO α) : IO α := do
  let root ← IO.FS.realPath root
  let items ← read root unit
  if items.contains .whole then return ← act root #[]
  let view := root / ".lake" / "units" / s!"view-{(← sha256 (toString (← IO.getRandomBytes 32).data)).take 16}"
  IO.FS.createDirAll view
  IO.FS.createDirAll (root / judgeCore)
  try
    fill root view items
    let there ← shown.filterM fun (p : String) => (root / p).isDir
    let commands := items.filterMap fun | .command c => some c | _ => none
    act view (argv root view there commands (items.contains .builds))
  finally
    IO.FS.removeDirAll view

/-- `within` when the runners use views, and otherwise the checkout. -/
def withinIfEnabled (root : FilePath) (unit : String) (act : FilePath → Array String → IO α) :
    IO α := do
  if ← enabled root then within root unit act else act root #[]

end MitosGate.UnitView
