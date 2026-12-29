module

public import Cli.Toml
public import Coverage.Run

public section

/-!
# Questions about a project that somebody else wrote

`eval/coverage/projects/<name>.toml` has the repository, the commit and the questions, and no code of the project:

    repo = "https://…"
    commit = "<all 40 digits>"
    prepare = "lake build"       what to run in the checkout before the first question. It can be left out
    config = '''…'''             the `mitos.toml` that answers the questions
    [[question]]
    ask = "Raft.setState --back --direct"
    why = "…"                    what a person wants to know with it
    truth = "compiler"           who says what is true: `compiler`, `run` for a run of the program, or `hand` for a person who read the code
    has = ["…"]                  names that are really there
    lacks = ["…"]                names that are really not there. It can be left out

A name is right, too many or missed as the target of a case is.
-/

namespace Coverage
open Lean (Json)
open System (FilePath)
open Cli (strictText? strictTexts? strictTables)

structure Question where
  /-- The words after `mitos ask`. -/
  ask : String
  has : List String
  lacks : List String

structure Project where
  name : String
  repo : String
  commit : String
  prepare : Option String
  config : String
  questions : List Question

private def truths := ["compiler", "run", "hand"]

private def only (t : Lake.Toml.Table) (keys : List Lean.Name) : Except String Unit :=
  for k in t.keys do unless keys.contains k do throw s!"unknown key {k}"

private def need (t : Lake.Toml.Table) (k : Lean.Name) : Except String String := do
  match ← strictText? t k with
  | some "" | none => throw s!"no `{k}`"
  | some s => return s

private def questionOf (t : Lake.Toml.Table) : Except String Question := do
  let ask ← need t `ask
  let q : Except String Question := do
    only t [`ask, `why, `truth, `has, `lacks]
    discard <| need t `why
    let truth ← need t `truth
    unless truths.contains truth do throw s!"`truth` is {truth}, and not one of {", ".intercalate truths}"
    let has := (← strictTexts? t `has).getD []
    let lacks := (← strictTexts? t `lacks).getD []
    if has.isEmpty then throw "nothing in `has`"
    if !(has ++ lacks).Nodup then throw "a name is there twice in `has` and `lacks`"
    if ask.any (· == '\t') || (has ++ lacks).any (·.contains '\t') then throw "a tab is in it"
    return { ask, has, lacks }
  q.mapError fun e => s!"{ask}: {e}"

def projectOf (name : String) (t : Lake.Toml.Table) : Except String Project := do
  only t [`repo, `commit, `prepare, `config, `question]
  let repo ← need t `repo
  unless repo.startsWith "https://" do throw "`repo` is not an https address"
  let commit ← need t `commit
  unless commit.length == 40 && commit.all (·.isHexDigit) do throw "`commit` is not a full commit"
  let questions ← (← strictTables t `question).mapM questionOf
  if questions.isEmpty then throw "no [[question]]"
  if !(questions.map (·.ask)).Nodup then throw "a question is there twice"
  return { name, repo, commit, prepare := ← strictText? t `prepare, config := ← need t `config, questions }

/-- The name of the line that says if the answer as a whole was `COMPLETE`. -/
def whole := "COMPLETE"

/-- What has a result: each name of each question, and each answer as a whole. -/
def Project.asked (p : Project) : List String :=
  p.questions.flatMap fun q => (whole :: q.has ++ q.lacks).map fun n => s!"{q.ask}\t{n}"

/-- The answer to one question, for each of its names. An answer that cannot be used is an error for each. -/
def judgeAnswer (q : Question) (code : Option UInt32) (out : String) : List (String × Result) :=
  let answer : Except String (List String × Bool) := do
    unless code == some 0 || code == some 3 do throw ""
    let j ← Json.parse out
    -- With `--direct` these are the uses, and what needs the same signature.
    let list ← j.getObjValAs? (Array Json) "reached" <|> do
      return (← j.getObjValAs? (Array Json) "uses") ++ (← j.getObjValAs? (Array Json) "same_signature")
    return ((← list.mapM (·.getObjValAs? String "name")).toList, ← j.getObjValAs? Bool "complete")
  let said (name : String) : Said := match answer with
    | .error _ => .error
    | .ok (names, complete) => if names.contains name then .yes else if complete then .no else .unknown
  let all : Said := match answer with | .error _ => .error | .ok (_, complete) => if complete then .yes else .unknown
  ((whole, judge true all) :: q.has.map (fun n => (n, judge true (said n))) ++ q.lacks.map fun n => (n, judge false (said n))).map
    fun (n, r) => (s!"{q.ask}\t{n}", r)

/-! ### Files and programs -/

def Folder.projects (f : Folder) : IO (List String) := do
  let dir := f.path / "projects"
  if !(← dir.pathExists) then return []
  return ((← dir.readDir).toList.filterMap fun e => (e.fileName.dropSuffix? ".toml").map (·.copy)).mergeSort

def Folder.project (f : Folder) (name : String) : IO Project := do
  unless (← f.projects).contains name do throw (.userError s!"no project is called {name}. There are {", ".intercalate (← f.projects)}")
  let file := s!"{name}.toml"
  let t ← IO.ofExcept (← Cli.parseToml file (← IO.FS.readFile (f.path / "projects" / file)))
  IO.ofExcept ((projectOf name t).mapError fun e => s!"{file}: {e}")

def Folder.projectResults (f : Folder) (name : String) : StoredFile Result := ⟨f.path / "projects" / s!"{name}.tsv", projectFormat⟩

/-- Ask all questions in a clone of `checkout`, or of the repository itself at this one commit. Neither is changed. `each` gets the results of a
question, and what `mitos` printed if it gave no answer. -/
def Project.run (p : Project) (mitos : String) (checkout : Option FilePath) (each : List (String × Result) → List String → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun tmp => do
    let dir := tmp / "a"
    IO.FS.createDirAll dir
    let call (seconds : Nat) (cmd : String) (args : Array String) := callIn seconds tmp dir cmd args
    let must (seconds : Nat) (cmd : String) (args : Array String) : IO Unit := do
      let r ← call seconds cmd args
      if r.code != some 0 then throw (.userError s!"{p.name}: {" ".intercalate (cmd :: args.toList)}: {r.why}")
    discard <| Cli.sh "git" #["--version"]
    discard <| Cli.sh mitos #["--help"]
    must 60 "git" #["init", "-q"]
    match checkout with
    | some c => must 600 "git" #["fetch", "-q", (← IO.FS.realPath c).toString, p.commit]
    | none => must 1800 "git" #["fetch", "-q", "--depth", "1", p.repo, p.commit]
    must 600 "git" #["checkout", "-q", p.commit]
    if let some c := p.prepare then must 7200 "bash" #["-c", c]
    IO.FS.writeFile (dir / "mitos.toml") p.config
    for q in p.questions do
      let r ← call 600 mitos (#["ask"] ++ ((q.ask.splitOn " ").filter (· != "")).toArray ++ #["--json"])
      let results := judgeAnswer q r.code r.out
      each results (if results.any (·.2 == .error) then [r.why] else [])

end Coverage
