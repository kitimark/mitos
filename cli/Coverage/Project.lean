module

public import Cli.RuleBook
public import Cli.Toml
public import Coverage.Run
public import Coverage.Gaps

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
    most = 150                   more names than this are too many for a person, without those that only a library can run. It can be left out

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
  most : Option Nat := none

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
    only t [`ask, `why, `truth, `has, `lacks, `most]
    discard <| need t `why
    let truth ← need t `truth
    unless truths.contains truth do throw s!"`truth` is {truth}, and not one of {", ".intercalate truths}"
    let has := (← strictTexts? t `has).getD []
    let lacks := (← strictTexts? t `lacks).getD []
    if has.isEmpty then throw "nothing in `has`"
    if !(has ++ lacks).Nodup then throw "a name is there twice in `has` and `lacks`"
    if ask.any (· == '\t') || (has ++ lacks).any (·.contains '\t') then throw "a tab is in it"
    let most ← match t.find? `most with
      | none => pure none
      | some (.integer _ n) => if n > 0 then pure (some n.toNat) else throw "`most` is not more than 0"
      | some _ => throw "`most` is no number"
    return { ask, has, lacks, most }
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

/-- The name of the line that says if the answer had no more names than `most`. -/
def width := "AT MOST"

/-- What has a result: each name of each question, and each answer as a whole. -/
def Project.asked (p : Project) : List String :=
  p.questions.flatMap fun q => (whole :: q.has ++ q.lacks ++ if q.most.isSome then [width] else []).map fun n => s!"{q.ask}\t{n}"

/-- The answer to one question, for each of its names. An answer that cannot be used is an error for each. -/
def judgeAnswer (q : Question) (code : Option UInt32) (out : String) : List (String × Result) :=
  let answer : Except String (List String × Said × Nat) := do
    unless code == some 0 || code == some 3 do throw ""
    let j ← Json.parse out
    -- With `--direct` these are the uses, and what needs the same signature.
    let list ← j.getObjValAs? (Array Json) "reached" <|> do
      return (← j.getObjValAs? (Array Json) "uses") ++ (← j.getObjValAs? (Array Json) "same_signature")
    -- Each file of a project is one of it, so a place counts wherever it is.
    let without := if ← j.getObjValAs? Bool "complete" then .no else match saidWithout [] j with
      | .resolved _ => .resolved (((j.getObjVal? "missing").bind (·.getObjValAs? (Array Json) "unless")).toOption.any (!·.isEmpty))
      | s => s
    let mine := list.filter fun x => (x.getObjValAs? String "grade").toOption != some Cli.Book.Grade.given.word
    return ((← list.mapM (·.getObjValAs? String "name")).toList, without, mine.size)
  let said (name : String) : Said := match answer with
    | .error _ => .error
    | .ok (names, without, _) => if names.contains name then .yes else without
  let all : Said := match answer with | .error _ => .error | .ok (_, without, _) => if without == .no then .yes else .unknown
  -- Each name more than `most` is one too many.
  let fits : List (String × Result) := q.most.toList.map fun m => (width, match answer with | .error _ => .error | .ok (_, _, n) => if n ≤ m then .apart else .tooWide)
  ((whole, judge true all) :: q.has.map (fun n => (n, judge true (said n))) ++ q.lacks.map (fun n => (n, judge false (said n))) ++ fits).map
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

/-- `causes.tsv`. -/
def Folder.causes (f : Folder) : IO (List Cause) := do
  let file := f.path / "causes.tsv"
  if !(← file.pathExists) then return []
  match causesOf (← IO.FS.readFile file) with
  | .ok cs => return cs
  | .error e => throw (.userError s!"{file}: {e}")

/-- What `mitos` cannot do, from the stored results alone. A case without a result, or with a cause that nobody wrote down, is an error. -/
def Folder.gaps (f : Folder) : IO String := do
  let stored ← f.today.load
  let causes ← f.causes
  let cases ← (← f.names []).mapM fun name => do
    let c ← match ← f.load name with | .ok c => pure c | .error e => throw (.userError s!"{name}: {e}")
    let some r := stored.rows.lookup name | throw (.userError s!"{name} has no stored result. Run all cases with --save first")
    if let some id := c.cause then unless causes.any (·.id == id) do throw (.userError s!"{name}: causes.tsv has no cause {id}")
    return (c, r)
  let table (first : List String) (rows : List (List String × List Result)) : String := "\n".intercalate (
    [cells (first ++ resultColumns), cells (first.map (fun _ => "---") ++ resultColumns.map fun _ => "---:")] ++ rows.map fun (names, rs) => cells (names ++ resultCells rs))
  let byLanguage := languages.flatMap fun l =>
    let rs := (cases.filter (·.1.name.startsWith (l.name ++ "/"))).map (·.2)
    if rs.isEmpty then [] else [([l.name, l.questions.1], rs.map (·.to)), ([l.name, l.questions.2], rs.map (·.back))]
  let gaps := cases.filterMap fun (c, r) => if r.worst.right then none else some ⟨c.name, r.worst, c.cause <|> c.issue⟩
  let mut out := s!"# What mitos cannot do ({stored.version})\n\nAll numbers come from the stored results.\n\n## Forms of code\n\n" ++
    table ["Language", "Question"] (byLanguage ++ [(["**all**", ""], byLanguage.flatMap (·.2))]) ++ s!"\n\n## Why\n\n{causesText causes gaps}\n"
  let mut rows := []
  for name in ← f.projects do
    let p ← f.project name
    let stored ← (f.projectResults name).load
    let of (what : String) (pick : Question → List String) : IO (List String × List Result) := do
      let asked := p.questions.flatMap fun q => (pick q).map fun n => s!"{q.ask}\t{n}"
      return ([name, what], ← asked.mapM fun a => match stored.rows.lookup a with
        | some r => pure r
        | none => throw (.userError s!"{name}: {a.replace "\t" ": "} has no stored result"))
    rows := rows ++ [← of "names that are there" (·.has), ← of "names that are not there" (·.lacks), ← of "whole answers" fun _ => [whole]]
  unless rows.isEmpty do
    let sum (what : String) := (["**all**", what], (rows.filter (·.1.getLast? == some what)).flatMap (·.2))
    out := out ++ s!"\n## Projects of somebody else\n\nA name that is there is right if it is listed. One that is not there is right if it is not listed and the answer is complete, and
too wide if it is listed. A whole answer is right if it is `COMPLETE`.\n\n" ++
      table ["Project", "What"] (rows ++ ["names that are there", "names that are not there", "whole answers"].map sum) ++ "\n"
  return out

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
