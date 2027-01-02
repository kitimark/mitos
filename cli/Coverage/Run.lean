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

A text that is not the expected JSON, and an exit code that no answer has, is an error and never a `no`. An older `mitos` ends with 3 if an answer is open.
`complete` says that the walk met no hole, so a name that is not listed is a `no`. An answer that needs a sentence for a hole is not complete. -/

/-- A name that two things have gets an answer for each. A case means the one at the left edge, which has the shortest name. -/
private def meant (j : Json) : Json := match j with
  | .arr xs => (xs.toList.mergeSort fun a b => size a ≤ size b).headD j
  | j => j
where size (j : Json) : Nat := (((j.getObjVal? "start").bind (·.getObjValAs? String "name")).toOption.map (·.length)).getD 1000000

private def ended (codes : List UInt32) (code : Option UInt32) (out : String) (read : Json → Except String Said) : Said :=
  match code with
  | none => .error
  | some c => if codes.contains c then (((Json.parse out).map meant).bind read).toOption.getD .error else .error

/-- What an answer without the name says: "I do not know", or "none that TypeScript resolves", which has the word `resolved`. `files` are those of the case. -/
def saidWithout (files : List String) (j : Json) : Said :=
  let missing := (j.getObjVal? "missing").toOption
  let text (j : Json) (k : String) := (j.getObjValAs? String k).toOption
  let http := ((j.getObjVal? "over_http").toOption.bind (text · "missing")).any (· == "can be")
  if (missing.bind (text · "word")) != some "resolved" || http then .unknown else
    let rows := ((missing.bind fun m => (m.getObjValAs? (Array Json) "unless").toOption).getD #[]).toList
    let reasons := rows.flatMap fun r => ((r.getObjValAs? (Array String) "reasons").toOption.getD #[]).toList
    .resolved (reasons.any fun r => files.any fun f => r.startsWith s!"{f}:" || r.startsWith s!"{f} ")

/-- The answer of `mitos ask start --to target --json`. -/
def saidTo (files : List String) (code : Option UInt32) (out : String) : Said := ended [0, 1, 3] code out fun j => do
  match ← j.getObjValAs? String "leads" with
  | "yes" => return .yes
  | "no" => return .no
  | "unknown" => return saidWithout files j
  | w => throw w

/-- Whether `name` is the end of `full`: `A.target` of `b/a.A.target`, and not of `a.BA.target`. -/
def endOf (name full : String) : Bool := full == name || full.endsWith s!".{name}" || full.endsWith s!"/{name}"

/-- Whether one of the lists has one of these names: `reached` of `mitos ask target --back --all --json`, or `uses` of a question about direct uses. -/
def saidIn (files lists names : List String) (code : Option UInt32) (out : String) : Said := ended [0, 3] code out fun j => do
  let lists := lists.filter fun l => l != "itself" || (j.getObjVal? l).toOption.isSome -- a `mitos` from before has none
  let listed ← (← lists.toArray.flatMapM (j.getObjValAs? (Array Json) ·)).mapM (·.getObjValAs? String "name")
  -- What comes over HTTP stands apart, and so does whether it is whole. A program does not care which way it went.
  let over := (j.getObjVal? "over_http").toOption
  let http ← match over with
    | some h => (← h.getObjValAs? (Array Json) "reached").mapM (·.getObjValAs? String "name")
    | none => pure #[]
  let complete := (← j.getObjValAs? Bool "complete") && (← over.mapM (·.getObjValAs? Bool "complete")).getD true
  return if (listed ++ http).any fun full => names.any (endOf · full) then .yes else if complete then .no else saidWithout files j

/-! ### One case -/

structure Tried where
  name : String
  form : String
  /-- The two results, or why the case is bad: it cannot be read, or its program does not do what it says. -/
  results : Except String Results
  /-- What `mitos` printed when it gave no answer. -/
  why : List String := []
  /-- Whether the program got to `target`. -/
  gets : Bool := false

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

private def write (dir : FilePath) (fs : List Cli.Case.File) : IO Unit := do
  for f in fs do
    if let some d := (dir / f.path).parent then IO.FS.createDirAll d
    IO.FS.writeFile (dir / f.path) ("\n".intercalate f.lines ++ "\n")

/-- What the program or the compiler shows about the case in `dir`, or why it shows nothing. -/
private def shows (c : Case) (dir : FilePath) (call : String → Array String → IO Called) : IO (Except String Bool) := do
  match c.language.judge with
  | .run program =>
    let ran ← call (program c.start c.target).1 (program c.start c.target).2
    if ran.code != some 0 then return .error s!"the program failed: {ran.why}"
    return .ok (((ran.out ++ ran.err).splitOn "HIT").length > 1)
  | .edit (cmd, args) parameter =>
    let some edits := edits c.target parameter c.files | return .error s!"it needs `// target` at the end of each line that declares {c.target}, and of no other"
    let some (file, first, last) := declared c.start c.files | return .error s!"{c.start} is not declared at the left edge of a line"
    let built ← call cmd args
    if built.code != some 0 then return .error s!"it does not compile: {built.why}"
    let mut hit := false
    for fs in if c.byName then edits.take 1 else edits do
      if hit then break
      write dir fs
      let ran ← call cmd args
      let errors := errorsIn c.files (ran.out ++ ran.err)
      if ran.code != some 0 && errors.isEmpty then return .error s!"the compiler failed: {ran.why}"
      hit := errors.any fun (f, line) => f == file && first ≤ line && line ≤ last
    write dir c.files
    return .ok hit

def runCase (mitos : String) (c : Case) : IO Tried := IO.FS.withTempDir fun tmp => do
  let dir := tmp / "a"
  IO.FS.createDirAll dir
  write dir c.files
  let call := callIn 120 tmp dir
  let bad (why : String) : Tried := { name := c.name, form := c.form, results := .error why }
  let made ← call "bash" #["-c", "git init -q && git add -A"]
  if made.code != some 0 then return bad s!"no repository could be made: {made.why}"
  let hit ← match ← shows c dir call with
    | .ok hit => pure hit
    | .error why => return bad why
  if c.hand && hit then return bad "it says `truth: hand`, but the program shows the way, so it can decide by itself"
  if c.decided && !c.hand && hit != c.gets then return bad s!"it says `true: {if c.gets then "yes" else "no"}`, but the program shows {if hit then "a way" else "no way"}"
  let gets := if c.decided then c.gets else hit
  let ask (args : Array String) (read : Option UInt32 → String → Said) : IO (Result × List String) := do
    let r ← call mitos (args.push "--json")
    let said := read r.code r.out
    return (judge gets said, if said == .error then [r.why] else [])
  -- What needs the same signature has to be edited too, and `mitos` lists it apart. A `mitos` without `--signature` always answers for it.
  let both := if c.byName then ["uses", "itself"] else ["uses", "same_signature", "itself"]
  let files := c.files.map (·.path)
  let ((to, why), (back, whyBack)) ← match c.language.judge with
    | .run _ => pure (← ask #["ask", c.start, "--to", c.target] (saidTo files), ← ask #["ask", c.target, "--back", "--all"] (saidIn files ["reached"] [c.start]))
    | .edit .. => do
      let help ← if c.byName then pure "" else (·.out) <$> call mitos #["--help"]
      let signature (has : String) := if (help.splitOn has).length > 1 then #["--signature"] else #[]
      pure (← ask (#["ask", c.start, "--direct"] ++ signature "--direct [--signature]") (saidIn files both (c.target :: c.same.toList)), ← ask (#["uses", c.target] ++ signature "--signature") (saidIn files both [c.start]))
  return { name := c.name, form := c.form, results := .ok ⟨to, back⟩, why := why ++ whyBack, gets }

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
  let picked := names.filter fun n => words.isEmpty || words.any fun w => if w.endsWith "/" then n.startsWith w else (n.splitOn w).length > 1
  if picked.isEmpty then throw (.userError "no case has this name")
  return picked.mergeSort

/-- A case that cannot be read is an error of this case alone. -/
def Folder.load (f : Folder) (name : String) : IO (Except String Case) := do
  let some text := String.fromUTF8? (← IO.FS.readBinFile (f.path / "cases" / s!"{name}.txt")) | return .error "it is not a text in UTF-8"
  return readCase name text

/-- The language itself: `go` of `go-uses`. -/
def baseOf (language : String) : String := (language.splitOn "-").headD ""

/-- Without its tools no case can be judged. So a missing one is an error, and never a result. -/
def needTools (mitos : String) (languages : List String) : IO Unit := do
  for (cmd, args) in [("git", #["--version"]), (mitos, #["--help"])] do discard <| Cli.sh cmd args
  -- A case in `http/` has both.
  let has (l : String) := languages.any fun x => baseOf x == l || x == "http" && l != "lean"
  if has "go" then discard <| Cli.sh "go" #["version"]
  if has "lean" then for cmd in ["lean", "lake"] do discard <| Cli.sh cmd #["--version"]
  if languages.any fun x => baseOf x == "c" || baseOf x == "cpp" then discard <| Cli.sh ((← IO.getEnv "CLANG").getD "clang") #["--version"]
  if has "ts" then
    discard <| Cli.sh "npm" #["--version"]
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
  let first := (languages.map baseOf).eraseDups.filterMap fun l => names.find? fun n => baseOf (language n) == l
  let ran := (← first.mapM one) ++ (← pool jobs (names.filter (!first.contains ·)) one)
  return ran.mergeSort fun a b => a.name ≤ b.name

end Coverage
