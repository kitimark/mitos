module

public import Cli.Case.Run
public import Coverage.Case
public import Coverage.Stored
public import Lean.Data.Json

public section

/-!
# Running the cases

Each case runs in a new folder. Its program comes first and decides what is true, and then `mitos` is asked twice.
-/

namespace Coverage
open Cli.Case (runFor readLog gitEnv)
open Lean (Json)
open System (FilePath)

/-! ### What `mitos` said

A text that is not the expected JSON, and an exit code that no answer has, is an error and never a `no`. -/

private def ended (codes : List UInt32) (code : Option UInt32) (out : String) (read : Json → Except String Said) : Said :=
  match code with
  | none => .error
  | some c => if codes.contains c then ((Json.parse out).bind read).toOption.getD .error else .error

/-- The answer of `mitos ask start --to target --json`. -/
def saidTo (code : Option UInt32) (out : String) : Said := ended [0, 1, 3] code out fun j => do
  match ← j.getObjValAs? String "leads" with
  | "yes" => return .yes
  | "no" => return .no
  | "unknown" => return .unknown
  | w => throw w

private def lastPart (name : String) : String := ((name.splitOn "/").getLast?.getD "" |>.splitOn ".").getLast?.getD ""

/-- The answer of `mitos ask target --back --all --json`. -/
def saidBack (start : String) (code : Option UInt32) (out : String) : Said := ended [0, 3] code out fun j => do
  let names ← (← j.getObjValAs? (Array Json) "reached").mapM (·.getObjValAs? String "name")
  let complete ← j.getObjValAs? Bool "complete"
  return if names.any fun n => n == start || lastPart n == start then .yes else if complete then .no else .unknown

/-! ### One case -/

structure Tried where
  name : String
  form : String
  /-- The two results, or why the case is bad: it cannot be read, or its program does not do what it says. -/
  results : Except String Results
  /-- What `mitos` printed when it gave no answer. -/
  why : List String := []

/-- The end of what a program printed, in one line. -/
private def ending (s : String) : String :=
  let s := " ".intercalate (((s.splitOn "\n").map (·.trimAscii.copy)).filter (· != ""))
  Cli.Case.shown (s.drop (s.length - 300)).copy

/-- How a program ended. There is no code if it was stopped at the time limit. -/
structure Called where
  code : Option UInt32
  out : String
  err : String

def Called.why (c : Called) : String :=
  s!"{(c.code.map (s!"exit {·}")).getD "stopped at the time limit"}: {ending (c.err ++ "\n" ++ c.out)}"

/-- `lake exe` sets these for the package of this program, and puts its Lean first on PATH. Another project can have another Lean, so what was on PATH
before comes first again. -/
private def ownLean : IO (Array (String × Option String)) := do
  let some lean ← IO.getEnv "LEAN_SYSROOT" | return #[]
  let (last, first) := (((← IO.getEnv "PATH").getD "").splitOn ":").partition (· == s!"{lean}/bin")
  return #[("PATH", some (":".intercalate (first ++ last.eraseDups)))] ++
    #["ELAN_TOOLCHAIN", "LAKE", "LAKE_HOME", "LD_LIBRARY_PATH", "LEAN", "LEAN_AR", "LEAN_CC", "LEAN_GITHASH", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"].map (·, none)

/-- Run a program in `dir`, with its output in files of `tmp`. -/
def callIn (seconds : Nat) (tmp dir : FilePath) (cmd : String) (args : Array String) : IO Called := do
  let code ← runFor seconds dir (tmp / "out") (tmp / "err") cmd args (gitEnv ++ (← ownLean))
  return ⟨code, ← readLog (tmp / "out"), ← readLog (tmp / "err")⟩

def runCase (mitos : String) (c : Case) : IO Tried := IO.FS.withTempDir fun tmp => do
  let dir := tmp / "a"
  IO.FS.createDirAll dir
  for f in c.files do
    if let some d := (dir / f.path).parent then IO.FS.createDirAll d
    IO.FS.writeFile (dir / f.path) ("\n".intercalate f.lines ++ "\n")
  let call := callIn 120 tmp dir
  let bad (why : String) : Tried := { name := c.name, form := c.form, results := .error why }
  let made ← call "bash" #["-c", "git init -q && git add -A"]
  if made.code != some 0 then return bad s!"no repository could be made: {made.why}"
  let ran ← call (c.language.run c.start).1 (c.language.run c.start).2
  if ran.code != some 0 then return bad s!"the program failed: {ran.why}"
  let hit := ((ran.out ++ ran.err).splitOn "HIT").length > 1
  if c.hand && hit then return bad "it says `truth: hand`, but the program printed HIT, so it can decide by itself"
  if !c.hand && hit != c.gets then return bad (if hit then "it says `true: no`, but the program printed HIT" else "it says `true: yes`, but the program did not print HIT")
  let ask (args : Array String) (read : Option UInt32 → String → Said) : IO (Result × List String) := do
    let r ← call mitos (#["ask"] ++ args ++ #["--json"])
    let said := read r.code r.out
    return (judge c.gets said, if said == .error then [r.why] else [])
  let (to, why) ← ask #[c.start, "--to", "target"] saidTo
  let (back, whyBack) ← ask #["target", "--back", "--all"] (saidBack c.start)
  return { name := c.name, form := c.form, results := .ok ⟨to, back⟩, why := why ++ whyBack }

/-! ### All cases -/

/-- `eval/coverage/`, or another folder with the same form. -/
structure Folder where
  path : FilePath

/-- A file with results. -/
structure StoredFile (α : Type) where
  path : FilePath
  format : Format α

/-- There is nothing in a file that nobody has written yet. -/
def StoredFile.load {α : Type} (f : StoredFile α) : IO (Stored α) := do
  if !(← f.path.pathExists) then return ⟨"", []⟩
  match f.format.load (← IO.FS.readFile f.path) with
  | .ok s => return s
  | .error e => throw (.userError s!"{f.path}: {e}")

def StoredFile.save {α : Type} (f : StoredFile α) (s : Stored α) : IO Unit := IO.FS.writeFile f.path (f.format.text s)

def Folder.today (f : Folder) : StoredFile Results := ⟨f.path / "today.tsv", casesFormat⟩

/-- The names of the cases that have one of these words in their name. -/
def Folder.names (f : Folder) (words : List String) : IO (List String) := do
  let mut names := []
  for d in ← (f.path / "cases").readDir do
    for e in ← d.path.readDir do
      let some name := e.fileName.dropSuffix? ".txt" | throw (.userError s!"{e.path} does not end in .txt, so it is no case")
      names := s!"{d.fileName}/{name}" :: names
  let picked := names.filter fun n => words.isEmpty || words.any fun w => (n.splitOn w).length > 1
  if picked.isEmpty then throw (.userError "no case has this name")
  return picked.mergeSort

/-- A case that cannot be read is an error of this case alone. -/
def Folder.load (f : Folder) (name : String) : IO (Except String Case) := do
  let some text := String.fromUTF8? (← IO.FS.readBinFile (f.path / "cases" / s!"{name}.txt")) | return .error "it is not a text in UTF-8"
  return readCase name text

/-- Without its tools no case can be judged. So a missing one is an error, and never a result. -/
def needTools (mitos : String) (languages : List String) : IO Unit := do
  for (cmd, args) in [("git", #["--version"]), (mitos, #["--help"])] do discard <| Cli.sh cmd args
  -- The reader for Go is a program in Go, and it is built for each language.
  if languages.contains "go" then discard <| Cli.sh "go" #["version"]
  if languages.contains "lean" then for cmd in ["lean", "lake"] do discard <| Cli.sh cmd #["--version"]
  if languages.contains "ts" then
    let v := (← Cli.sh "node" #["--version"]).trimAscii.copy
    let ns := ((v.drop 1).copy.splitOn ".").map fun n => n.toNat?.getD 0
    unless ([22, 18] : List Nat) ≤ ns do throw (.userError s!"this needs Node 22.18 or later, which runs TypeScript, and `node` is {v}")

/-- `jobs` workers take the next one until none is left. -/
def pool {α β : Type} (jobs : Nat) (todo : List α) (act : α → IO β) : IO (List β) := do
  let left ← IO.mkRef todo
  let worker : IO (List β) := do
    let mut out := []
    for _ in todo do
      let next ← left.modifyGet fun | [] => (none, []) | a :: as => (some a, as)
      let some a := next | break
      out := (← act a) :: out
    return out
  let tasks ← (List.range (min jobs todo.length)).mapM fun _ => IO.asTask worker .dedicated
  return (← tasks.mapM fun t => do IO.ofExcept t.get).flatten

/-- Run these cases, `jobs` at a time. -/
def Folder.run (f : Folder) (mitos : String) (names : List String) (jobs : Nat := 4) : IO (List Tried) := do
  let one (name : String) : IO Tried := do
    try
      match ← f.load name with
      | .ok c => runCase mitos c
      | .error e => return { name, form := "", results := .error e }
    catch e => return { name, form := "", results := .error (toString e) }
  let language (name : String) := (name.splitOn "/").headD ""
  let languages := (names.map language).eraseDups
  needTools mitos languages
  -- The first question of a language builds its reader, and two at once would build it twice.
  let first := languages.filterMap fun l => names.find? (language · == l)
  let ran := (← first.mapM one) ++ (← pool jobs (names.filter (!first.contains ·)) one)
  return ran.mergeSort fun a b => a.name ≤ b.name

end Coverage
