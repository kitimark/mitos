module

public import MitosGate.Yaml
public import MitosGate.Util

public section

namespace MitosGate.Workflow.NoCache

open Yaml Base.Text

/-!
`mitos-gate workflow no-cache <repo-root>`: every step of a workflow that runs Lake sets
`LAKE_NO_CACHE` to `1`, in its own `env`, its job's or the workflow's, and no such step overrides
the variable, passes `--try-cache` or writes `GITHUB_ENV`. This replaces `gate/lake-no-cache-check.py`.

Lean core has no regular expressions. Each pattern of the old script is a function on characters
below, written as the same search over the same alternatives, and `Suite.WorkflowNoCache` pins the
verdicts that the Python patterns gave. One alternative has moved since: `acceptCall` names
`mitos-gate accept --all`, which replaced `accept-plugins.sh` with the same modes, and
`mitos-gate accept-ci run`, which runs the checks for the whole inventory. The text of a
workflow step comes from the YAML reader, which admits only LF and printable ASCII, so `\s` and
`\w` agree there. The script `ci-lane.sh` is raw text.
`pySpace` is `\s` for it, and `word` treats only ASCII letters, digits and `_` as word characters, so
a non-ASCII letter beside `LAKE_NO_CACHE`, `GITHUB_ENV` or `--try-cache` makes this check report where
Python's `\b` would not. That deviation only adds reports.
-/

/-! ## The patterns -/

/-- Python's `\s` on text: the characters for which `str.isspace` holds. -/
def pySpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
    n == 0x3000

/-- `\w`, for ASCII. -/
def word (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The class of the letters, digits and `_`, `.`, `/` and `-`. -/
def pathChar (c : Char) : Bool := word c || c == '.' || c == '/' || c == '-'

/-- `re.search`: some position, with the character before it, satisfies `m` on the rest. -/
def search (m : Option Char → List Char → Bool) (cs : List Char) : Bool :=
  go none cs
where
  go (prev : Option Char) : List Char → Bool
    | [] => m prev []
    | c :: rest => m prev (c :: rest) || go (some c) rest

private def lit (s : String) (cs : List Char) : Option (List Char) :=
  if List.isPrefixOf s.toList cs then some (cs.drop s.length) else none

/-- `\s+`, greedy. -/
private def spaces1 : List Char → Option (List Char)
  | c :: rest => if pySpace c then some (rest.dropWhile pySpace) else none
  | [] => none

/-- `\b` after a word character. -/
private def wordEnd (rest : List Char) : Bool := rest.head?.all fun c => !word c

/-- `\b` before a word character. -/
private def wordStart (prev : Option Char) : Bool := prev.all fun p => !word p

private def nameEnd (cs : List Char) : Bool := (lit "LAKE_NO_CACHE" cs).any wordEnd

/-- `lake` as a word of its own: not after a path character, and then a space or the end. -/
def lakeCall (prev : Option Char) (cs : List Char) : Bool :=
  (prev.all fun p => !pathChar p) && List.isPrefixOf "lake".toList cs &&
    (cs.drop 4).head?.all pySpace

/-- Both the serial and the partitioned entry points start Lake. The list
and verification modes only inspect inputs. -/
def acceptCall (cs : List Char) : Bool :=
  let args := (lit "mitos-gate" cs).bind spaces1
  (args.bind (lit "accept-ci") |>.bind spaces1 |>.bind (lit "run")).any wordEnd ||
    (args.bind (lit "accept") |>.bind spaces1 |>.bind (lit "--all")
      |>.bind spaces1 |>.bind (lit "--")).any fun r =>
      List.isPrefixOf "record".toList r || List.isPrefixOf "no-record".toList r || List.isPrefixOf "lint-only".toList r

/-- Keep both historical spellings guarded after the vendor build moved to the Lean suites. -/
def gateTestsRun (cs : List Char) : Bool :=
  ((lit "gate-tests.py" cs).bind spaces1).any (List.isPrefixOf "run".toList) ||
    ((lit "mitos-test" cs).bind spaces1).any (List.isPrefixOf "--native".toList)

/-- `mitos-gate\s+cheats(?!\s+aggregate\b)` -/
def cheatsCall (cs : List Char) : Bool :=
  ((lit "mitos-gate" cs).bind spaces1 |>.bind (lit "cheats")).any fun r =>
    !(((spaces1 r).bind (lit "aggregate")).any wordEnd)

/-- The alternatives of `LAKE_STEP_RE` that name a script. -/
def stepScripts : List String :=
  ["bump-lean.sh", "run-boundary.sh", "run-boundary.test.sh", "run/test.sh", "app-token.test.sh",
    "ci-lane.sh"]

/-- The old `LAKE_STEP_RE`: the text of a step that runs Lake. -/
def isLakeStep (s : String) : Bool :=
  let cs := s.toList
  search (fun prev r => lakeCall prev r) cs || stepScripts.any (fun p => hasSub p.toList cs) ||
    search (fun _ r => acceptCall r || gateTestsRun r || cheatsCall r) cs

/-- The groups `(?:-[^\s]+\s+)*` before the name in `unset`. -/
private def unsetFlags : Nat → List Char → Bool
  | 0, cs => nameEnd cs
  | n + 1, cs => nameEnd cs ||
    match cs with
    | '-' :: rest =>
      let token := rest.takeWhile fun c => !pySpace c
      !token.isEmpty && ((spaces1 (rest.drop token.length)).any (unsetFlags n))
    | _ => false

/-- `-u\s*LAKE_NO_CACHE\b` or `--unset=LAKE_NO_CACHE\b` -/
private def envUnsetTarget (cs : List Char) : Bool :=
  ((lit "-u" cs).any fun r => nameEnd (r.dropWhile pySpace)) ||
    (lit "--unset=" cs).any nameEnd

/-- `env\s+[^\n]*(?:-u\s*|--unset=)LAKE_NO_CACHE\b`: after the blanks, the target starts before the
next line break. -/
private def envUnset (cs : List Char) : Bool :=
  ((lit "env" cs).bind spaces1).any fun rest =>
    (List.range (rest.takeWhile (· != '\n')).length).any fun p => envUnsetTarget (rest.drop p)

/-- What follows `LAKE_NO_CACHE=` when it is the value `1`: `1(?:\s|$|['"]?\s|['"]?$)`. -/
private def valueOne : List Char → Bool
  | '1' :: t => match t with
    | [] => true
    | c :: u => pySpace c || ((c == '\'' || c == '"') && u.head?.all pySpace)
  | _ => false

/-- The old `UNSET_RE`: the text overrides, unsets or de-activates `LAKE_NO_CACHE`. -/
def unsets (s : String) : Bool :=
  search (fun prev r =>
    ((lit "unset" r).bind spaces1).any (unsetFlags r.length) || envUnset r ||
    ((prev.all fun p => !(word p || p == '-')) && List.isPrefixOf "--try-cache".toList r &&
      wordEnd (r.drop 11)) ||
    (wordStart prev && (lit "LAKE_NO_CACHE=" r).any fun v => !valueOne v)) s.toList

/-- The old `\bGITHUB_ENV\b`. -/
def writesGithubEnv (s : String) : Bool :=
  search (fun prev r => wordStart prev && (lit "GITHUB_ENV" r).any wordEnd) s.toList

/-- The old `\bLAKE_NO_CACHE\b`. -/
def namesLakeNoCache (s : String) : Bool :=
  search (fun prev r => wordStart prev && nameEnd r) s.toList

/-! What the matcher accepts. -/

private theorem search_go_iff (m : Option Char → List Char → Bool) (prev : Option Char)
    (cs : List Char) : search.go m prev cs = true ↔
      ∃ pre rest, cs = pre ++ rest ∧ m (pre.getLast?.or prev) rest = true := by
  induction cs generalizing prev with
  | nil =>
    simp only [search.go]
    constructor
    · intro h
      exact ⟨[], [], by simp, by simpa using h⟩
    · rintro ⟨pre, rest, h1, h2⟩
      have := List.append_eq_nil_iff.mp h1.symm
      obtain ⟨rfl, rfl⟩ := this
      simpa using h2
  | cons c cs ih =>
    simp only [search.go, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨pre, rest, h1, h2⟩)
      · exact ⟨[], c :: cs, by simp, by simpa using h⟩
      · refine ⟨c :: pre, rest, by simp [h1], ?_⟩
        cases pre with
        | nil => simpa using h2
        | cons d pre => simpa [List.getLast?_cons] using h2
    · rintro ⟨pre, rest, h1, h2⟩
      cases pre with
      | nil =>
        left
        simp at h1
        subst h1
        simpa using h2
      | cons d pre =>
        right
        simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        refine ⟨pre, rest, rfl, ?_⟩
        cases pre with
        | nil => simpa using h2
        | cons e pre => simpa [List.getLast?_cons] using h2

/-- `search` finds exactly the splits of the text where `m` holds on the rest, given the last
character before it. -/
theorem search_iff (m : Option Char → List Char → Bool) (cs : List Char) :
    search m cs = true ↔ ∃ pre rest, cs = pre ++ rest ∧ m pre.getLast? rest = true := by
  simpa [search] using search_go_iff m none cs

/-- A step that names one of the scripts of `stepScripts` runs Lake. -/
theorem isLakeStep_of_script {s : String} (p : String) (hp : p ∈ stepScripts)
    (h : p.toList <:+: s.toList) : isLakeStep s = true := by
  have : stepScripts.any (fun q => hasSub q.toList s.toList) = true :=
    List.any_eq_true.mpr ⟨p, hp, (hasSub_iff _ _).mpr h⟩
  simp [isLakeStep, this]

/-- A step with `lake` as a word of its own, not after a path character, runs Lake. -/
theorem isLakeStep_of_lake {pre rest : List Char} {c : Char}
    (hpre : pre.getLast?.all (fun p => !pathChar p) = true) (hc : pySpace c = true) :
    isLakeStep (String.ofList (pre ++ "lake".toList ++ c :: rest)) = true := by
  have : search (fun prev r => lakeCall prev r) (pre ++ "lake".toList ++ c :: rest) = true := by
    rw [search_iff]
    refine ⟨pre, "lake".toList ++ c :: rest, by simp, ?_⟩
    simp [lakeCall, hpre, hc]
  unfold isLakeStep
  simp only [String.toList_ofList, this, Bool.true_or]

example : isLakeStep ".lake/build/bin/mitos-test --native --shard 0/1" = true := by decide +kernel
example : isLakeStep "lake build" = true := by decide +kernel
example : isLakeStep "lake" = true := by decide +kernel
example : isLakeStep "./.lake/lake build" = false := by decide +kernel
example : isLakeStep "snake build" = false := by decide +kernel
example : isLakeStep "mitos-gate accept-ci run accept-0 out" = true := by decide +kernel
example : isLakeStep "mitos-gate accept-ci verify success logs" = false := by decide +kernel
example : isLakeStep ".lake/build/bin/mitos-gate accept --all --list" = false := by decide +kernel
example : isLakeStep ".lake/build/bin/mitos-gate accept --all --no-record" = true := by decide +kernel
example : isLakeStep "mitos-gate cheats aggregate --merged m" = false := by decide +kernel
example : isLakeStep "mitos-gate cheats aggregated" = true := by decide +kernel
example : unsets "unset -f -v LAKE_NO_CACHE" = true := by decide +kernel
example : unsets "env --unset LAKE_NO_CACHE lake build" = true := by decide +kernel
example : unsets "env X=1\n  -u LAKE_NO_CACHE" = false := by decide +kernel
example : unsets "lake build x--try-cache" = false := by decide +kernel
example : unsets "LAKE_NO_CACHE=1 lake build" = false := by decide +kernel
example : unsets "LAKE_NO_CACHE='1' lake build" = true := by decide +kernel
example : unsets "bash -c 'LAKE_NO_CACHE=1' lake" = false := by decide +kernel
example : unsets "LAKE_NO_CACHE=10" = true := by decide +kernel
example : unsets "XLAKE_NO_CACHE=0" = false := by decide +kernel
example : writesGithubEnv "echo x >> \"$GITHUB_ENV\"" = true := by decide +kernel
example : writesGithubEnv "echo x >> $GITHUB_ENVIRONMENT" = false := by decide +kernel
example : namesLakeNoCache "export LAKE_NO_CACHE" = true := by decide +kernel
example : namesLakeNoCache "export LAKE_NO_CACHE_X" = false := by decide +kernel

/-! ## The workflows -/

/-- The jobs that run Lake. A job outside this list that runs Lake fails the check, as does a job
of the list that does not. -/
def expectedJobs : List (String × String) :=
  [("accept-trial.yml", "measure"), ("accept-trial.yml", "verify"), ("bench.yml", "measure"),
    ("ci.yml", "rules"), ("ci.yml", "build"), ("ci.yml", "lane"), ("ci.yml", "prove"),
    ("main-cache.yml", "build"), ("nightly.yml", "full"), ("nightly.yml", "diff"),
    ("nightly.yml", "canary")]

private def field? (n : Node) (k : String) : Option Node :=
  match n with
  | .map es => es.lookup k
  | _ => none

private def envOf (n : Node) : Except String (List (String × Node)) :=
  match field? n "env" with
  | none => .ok []
  | some (.map es) => .ok es
  | some _ => .error "non-mapping env"

/-- Python's `repr` of a value of the tree: text, empty and other collections. -/
private def reprStr (s : String) : String :=
  let quote := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let body := s.toList.flatMap fun c =>
    if c == '\\' then ['\\', '\\'] else if c == '\n' then ['\\', 'n']
    else if c == quote then ['\\', c] else [c]
  String.ofList (quote :: body ++ [quote])

mutual
  private def reprNode : Node → String
    | .text s => reprStr s
    | .seq xs => "[" ++ ", ".intercalate (reprSeq xs) ++ "]"
    | .map es => "{" ++ ", ".intercalate (reprMap es) ++ "}"
  private def reprSeq : List Node → List String
    | [] => []
    | n :: ns => reprNode n :: reprSeq ns
  private def reprMap : List (String × Node) → List String
    | [] => []
    | (k, n) :: es => (reprStr k ++ ": " ++ reprNode n) :: reprMap es
end

private def reprOpt : Option Node → String
  | none => "None"
  | some n => reprNode n

/-- `LAKE_NO_CACHE` is set to the text `1`. -/
def valueOk : Option Node → Bool
  | some (.text "1") => true
  | _ => false

theorem valueOk_iff (v : Option Node) : valueOk v = true ↔ v = some (.text "1") := by
  match v with
  | some (.text s) =>
    by_cases h : s = "1"
    · subst h; simp [valueOk]
    · simp [valueOk, h]
  | some (.seq _) => simp [valueOk]
  | some (.map _) => simp [valueOk]
  | none => simp [valueOk]

private structure StepResult where
  lake : Bool
  githubEnv : Bool
  problems : List String

/-- A step is checked against the env of its own, its job's and the workflow's, in that order. -/
private def stepResult (path : String) (envs : List (List (String × Node))) (step : Node) :
    StepResult :=
  match field? step "run" with
  | some (.text run) =>
    let gh := writesGithubEnv run
    if !isLakeStep run then ⟨false, gh, []⟩ else
    match envOf step with
    | .error err => ⟨true, gh, [s!"{path}: {err}"]⟩
    | .ok stepEnv =>
      let value := (stepEnv :: envs).findSome? (·.lookup "LAKE_NO_CACHE")
      ⟨true, gh,
        (if valueOk value then [] else [s!"{path}: LAKE_NO_CACHE is {reprOpt value}, want '1'"]) ++
        (if unsets run then [s!"{path}: run script overrides or unsets LAKE_NO_CACHE"] else [])⟩
  | _ => ⟨false, false, []⟩

/-- The problems of one job, and whether it runs Lake. -/
private def jobResult (file name : String) (rootEnv : List (String × Node)) (job : Node) :
    List String × Bool :=
  match envOf job with
  | .error err => ([s!"{file}/{name}: {err}"], false)
  | .ok jobEnv =>
    match field? job "steps" with
    | some (.seq steps) =>
      let results := steps.zipIdx.map fun (step, i) =>
        let path := s!"{file}/{name}/steps[{i}]"
        (path, stepResult path [jobEnv, rootEnv] step)
      let lake := results.any (·.2.lake)
      (results.flatMap (·.2.problems) ++
        (if lake then (results.filter (·.2.githubEnv)).map fun (path, _) =>
          s!"{path}: run script writes GITHUB_ENV in a Lake job" else []), lake)
    | _ => ([], false)

/-- The problems of one workflow and the jobs of it that run Lake. -/
private def fileResult (file : String) (doc : Doc) : List String × List (String × String) :=
  match envOf doc.root with
  | .error err => ([s!"{file}: {err}"], [])
  | .ok rootEnv =>
    match field? doc.root "jobs" with
    | some (.map jobs) =>
      jobs.foldl (fun (problems, found) (name, job) =>
        let (more, lake) := jobResult file name rootEnv job
        (problems ++ more, if lake then found ++ [(file, name)] else found)) ([], [])
    | _ => ([], [])

private def reprJobs (jobs : List (String × String)) : String :=
  let sorted := jobs.toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  "[" ++ ", ".intercalate (sorted.toList.map fun (f, j) => s!"({reprStr f}, {reprStr j})") ++ "]"

/-- The lane script runs every CI command, so its text may not name or unset `LAKE_NO_CACHE` or
write `GITHUB_ENV`. -/
def laneProblems (text : String) : List String :=
  (if unsets text || namesLakeNoCache text then
    ["ci-lane.sh: the lane script names or overrides LAKE_NO_CACHE"] else []) ++
  (if writesGithubEnv text then ["ci-lane.sh: the lane script writes GITHUB_ENV"] else [])

/-- What every workflow (by file name, in order) and the lane script's text come to: the problems in
the order that the old script printed them. A workflow that the reader refused is a problem. -/
def check (files : List (String × Except String Doc)) (lanes : String) : List String :=
  let results := files.map fun (file, doc) =>
    match doc with
    | .error why => ([s!"{file}{why}"], [])
    | .ok doc => fileResult file doc
  let found := results.flatMap (·.2)
  let missing := expectedJobs.filter (!found.contains ·)
  let problems := results.flatMap (·.1) ++
    (if missing.isEmpty then [] else [s!"expected Lake jobs not checked: {reprJobs missing}"]) ++
    laneProblems lanes
  let extra := found.filter (!expectedJobs.contains ·)
  if problems.isEmpty && !extra.isEmpty then [s!"Lake jobs outside the expected list: {reprJobs extra}"]
  else problems

/-- The file suffix as Python's `Path.suffix` has it. -/
private def pySuffix (name : String) : String :=
  let cs := name.toList
  match cs.reverse.dropWhile (· != '.') with
  | [] => ""
  | _ :: before =>
    if before.isEmpty || cs.getLast? == some '.' then "" else
    String.ofList ('.' :: (cs.reverse.takeWhile (· != '.')).reverse)

example : pySuffix "ci.yml" = ".yml" := by decide +kernel
example : pySuffix ".yml" = "" := by decide +kernel
example : pySuffix "a.b.yaml" = ".yaml" := by decide +kernel
example : pySuffix "yml" = "" := by decide +kernel
example : pySuffix "a." = "" := by decide +kernel

def run (root : System.FilePath) : IO UInt32 := do
  let directory := root / ".github" / "workflows"
  let entries ← try directory.readDir catch _ =>
    IO.eprintln "workflow no-cache: workflow directory IO error"
    return 2
  let mut files : List (String × Except String Doc) := []
  for entry in entries.qsort (·.fileName < ·.fileName) do
    unless [".yml", ".yaml"].contains (pySuffix entry.fileName) do continue
    let isFile ← try pure ((← entry.path.metadata).type == .file) catch _ => pure false
    unless isFile do continue
    let source ← try pure (some (← IO.FS.readFile entry.path)) catch _ => pure none
    let doc := match source with
      | none => .error ": cannot read"
      | some text => (Yaml.read text).mapError Refusal.render
    files := files ++ [(entry.fileName, doc)]
  let lanes ← try IO.FS.readFile (root / ".github" / "scripts" / "ci-lane.sh") catch _ =>
    IO.eprintln "workflow no-cache: lane script IO error"
    return 2
  let problems := check files lanes
  for problem in problems do IO.eprintln (ciLine ("workflow no-cache: " ++ problem))
  return if problems.isEmpty then 0 else 1

end MitosGate.Workflow.NoCache
