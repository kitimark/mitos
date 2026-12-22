module

public import MitosGate.AcceptAll
public import MitosGate.Base.Text
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.WorkflowNoCache
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate accept --all`, which replaced `.github/scripts/accept-plugins.sh`, run on the gate
binary: every case of the retired `accept-plugins.test.sh` under its label there (A1 to A32), then
the cases of what the Lean command does beyond the script (N1 to N34). A message is checked whole,
as the one `::error::` line the command prints.

Each case runs the binary at the root of a scratch Git repository whose `examples/acme` holds the
plugins `GoMod` and `ToyRequire` and their records, with the script test's stub `lake` first on
`PATH`. The stub logs its arguments, exits 9 unless called as `exe mitos-gate accept` and 8 without
`--paranoid`, rejects the plugin named by `REJECT` (with exit `REJECT_CODE`, 1 by default), and on
`--record` writes the record with the core `CORE`. A10 and A16-lint read the live tree. A10: no
workflow or lane judges a plugin but through `accept --all`, and the command holds no plugin list.
A16-lint is the script test's Python check, ported: no judged build runs before the lint step has
passed. Each of the two also rejects mutations of the live files, one for each of its rules.
-/

namespace MitosGateTest.Suite.AcceptAll

open System (FilePath)
open Workspace (has)
open WorkflowNoCache (clip replaceOnce Tree liveTree)

/-- The bound on one call of the gate. -/
def childMs : Nat := 30000

/-- The script test's stub `lake`, with three additions: `REJECT_CODE`, the `LC_ALL` it sees
logged to `LAKE_ENV_LOG` when that is set, and on `--record` an empty file left at the path
`LEAVE` names under `accepted/`, when it is set. -/
def stub : String :=
  "#!/usr/bin/env bash\n" ++
  "set -euo pipefail\n" ++
  "echo \"$*\" >> \"$LAKE_LOG\"\n" ++
  "[ -z \"${LAKE_ENV_LOG:-}\" ] || echo \"${LC_ALL-unset}\" >> \"$LAKE_ENV_LOG\"\n" ++
  "[ \"$1 $2 $3\" = \"exe mitos-gate accept\" ] || exit 9\n" ++
  "case \" $* \" in *\" --paranoid \"*) ;; *) exit 8 ;; esac\n" ++
  "plugin=; model=; record=false\n" ++
  "while [ $# -gt 0 ]; do\n" ++
  "  case $1 in --plugin) plugin=$2; shift ;; --model) model=$2; shift ;; --record) record=true ;; esac\n" ++
  "  shift\n" ++
  "done\n" ++
  "if [ \"$plugin\" = \"${REJECT:-}\" ]; then echo \"VERDICT: REJECTED\"; exit \"${REJECT_CODE:-1}\"; fi\n" ++
  "if $record; then printf '{\"plugin\": \"%s\", \"model\": \"%s\", \"core\": \"%s\"}\\n' " ++
  "\"$plugin\" \"$model\" \"${CORE:-c1}\" > \"examples/acme/accepted/$plugin.json\"; fi\n" ++
  "if $record && [ -n \"${LEAVE:-}\" ]; then\n" ++
  "  mkdir -p \"$(dirname \"examples/acme/accepted/$LEAVE\")\"; : > \"examples/acme/accepted/$LEAVE\"\n" ++
  "fi\n" ++
  "echo \"VERDICT: ACCEPTED\"\n"

/-- A `git` that runs each command with the real one, logs its first argument and the `LC_ALL` it
sees to `GIT_ENV_LOG` when that is set, and fails `git status` when `GIT_FAIL_STATUS` is set. -/
def gitStub (realGit : String) : String :=
  "#!/usr/bin/env bash\n" ++
  "[ -z \"${GIT_ENV_LOG:-}\" ] || echo \"$1 ${LC_ALL-unset}\" >> \"$GIT_ENV_LOG\"\n" ++
  "if [ \"$1\" = status ] && [ -n \"${GIT_FAIL_STATUS:-}\" ]; then\n" ++
  "  echo 'fatal: the stub refuses status' >&2; exit 128\n" ++
  "fi\n" ++
  s!"exec '{realGit}' \"$@\"\n"

/-- The scratch folders of one run of the suite. -/
structure Fx where
  /-- The repository whose gate binary runs. -/
  root : FilePath
  tmp : FilePath
  /-- `PATH` as the suite found it. -/
  path : String

namespace Fx

def repo (fx : Fx) : FilePath := fx.tmp / "repo"
def acme (fx : Fx) : FilePath := fx.repo / "examples" / "acme"
def bin (fx : Fx) : FilePath := fx.tmp / "bin"
def gitBin (fx : Fx) : FilePath := fx.tmp / "gitbin"
def log (fx : Fx) : FilePath := fx.tmp / "lake.log"
def envLog (fx : Fx) : FilePath := fx.tmp / "lake-env.log"
def gitLog (fx : Fx) : FilePath := fx.tmp / "git-env.log"

def recordText (p model : String) : String :=
  "{\"plugin\": \"" ++ p ++ "\", \"model\": \"" ++ model ++ "\", \"core\": \"c1\"}\n"

/-- The script test's `record`: the record the stub writes for `p` with the core `c1`. -/
def record (fx : Fx) (p : String) : IO Unit :=
  IO.FS.writeFile (fx.acme / "accepted" / s!"{p}.json") (recordText p s!"Models.{p}.model")

def plugin (fx : Fx) (p : String) : IO Unit :=
  IO.FS.writeFile (fx.acme / "Plugins" / s!"{p}.lean") ""

def setRecord (fx : Fx) (p text : String) : IO Unit :=
  IO.FS.writeFile (fx.acme / "accepted" / s!"{p}.json") text

def commit (fx : Fx) (msg : String) : IO Unit := do
  discard <| Workspace.git fx.repo #["add", "-A"]
  discard <| Workspace.git fx.repo #["commit", "-qm", msg]

/-- The script test's `fresh`: a repository with the two plugins and their records, committed,
and an empty log. -/
def fresh (fx : Fx) : IO Unit := do
  if ← fx.repo.pathExists then IO.FS.removeDirAll fx.repo
  IO.FS.createDirAll (fx.acme / "Plugins")
  IO.FS.createDirAll (fx.acme / "accepted")
  for p in ["ToyRequire", "GoMod"] do
    fx.plugin p
    fx.record p
  discard <| Workspace.git fx.repo #["init", "-q"]
  fx.commit "base"
  IO.FS.writeFile fx.log ""
  for f in [fx.envLog, fx.gitLog] do
    if ← f.pathExists then IO.FS.removeFile f

def lakeLog (fx : Fx) : IO String := IO.FS.readFile fx.log

def logLines (fx : Fx) : IO (List String) :=
  return (MitosGate.Base.Text.linesOf (← fx.lakeLog)).filter (· ≠ "")

end Fx

/-- What one call printed. -/
structure Out where
  code : UInt32
  out : String
  err : String

/-- Both streams, as the script test's `> out 2>&1` gave them. -/
def Out.all (o : Out) : String := o.out ++ o.err

def Out.show (o : Out) : String :=
  s!"exit {o.code}, stdout {repr (clip o.out)}, stderr {repr (clip o.err)}"

/-- Run `mitos-gate accept --all <args>` at the root of the scratch repository, with the stub
first on `PATH` and the stub's variables unset but those that `env` sets. -/
def gate (fx : Fx) (args : List String) (env : List (String × String) := [])
    (pathFirst : List FilePath := []) : IO Out := do
  let path := ":".intercalate ((pathFirst ++ [fx.bin]).map (·.toString) ++ [fx.path])
  let base : List (String × Option String) :=
    [("PATH", some path), ("LAKE_LOG", some fx.log.toString), ("REJECT", none),
      ("REJECT_CODE", none), ("CORE", none), ("LAKE_ENV_LOG", none), ("LEAVE", none),
      ("GIT_ENV_LOG", none), ("GIT_FAIL_STATUS", none)]
  let kept := base.filter fun (p : String × Option String) => !env.any (·.1 == p.1)
  let r ← Workspace.runGate fx.root (#["accept", "--all"] ++ args.toArray) (some fx.repo)
    (kept ++ env.map fun (p : String × String) => (p.1, some p.2)).toArray (some childMs)
  return { code := r.exitCode, out := r.stdout, err := r.stderr }

/-- The one `::error::` line that `accept --all` prints for `msg`. -/
def errorLine (msg : String) : String := s!"::error::accept --all: {msg}\n"

/-- The messages of `accept --all`, as the script worded them. -/
def recordedMsg : String :=
  "a committed record is not what accept --record writes for this tree; re-record it at the " ++
    "head, after the last rebase"
def leftMsg (left : String) : String := s!"the gate left files that are not committed: {left}"
def namesMsg (plugins records : String) : String :=
  s!"Plugins/ holds [{plugins}] and accepted/ holds records for [{records}]"
def strayRecords (paths : String) : String :=
  s!"accepted/ holds something that is not a record: {paths}"
def strayPlugins (paths : String) : String :=
  s!"Plugins/ holds a nonregular Lean entry, subdirectory or invalid plugin name: {paths}"
def noRecordMsg : String := "accepted/ holds no record to accept"
def noPluginMsg (p : String) : String :=
  s!"examples/acme/accepted/{p}.json does not name the plugin {p}"
def noModelMsg (p : String) : String :=
  s!"examples/acme/accepted/{p}.json does not name the model Models.{p}.model, the one plugin " ++
    s!"{p} is judged against"
def notOneMsg (p : String) : String := s!"examples/acme/accepted/{p}.json is not one JSON document"

/-- The call exited `code`, printed `part` when it is not empty, and did not panic. -/
def expectRun (name : String) (o : Out) (code : UInt32) (part : String := "") : CheckM Unit :=
  expect name (o.code == code && (part.isEmpty || has o.all part) && !has o.err "PANIC")
    s!"{o.show}, want exit {code} and {repr part}"

/-- The script test's `no_accept`: the stub was never called. -/
def noAccept (fx : Fx) (name : String) : CheckM Unit := do
  let log ← fx.lakeLog
  expect s!"{name}: no accept ran" log.isEmpty s!"the stub ran: {repr (clip log)}"

/-- The accept call of the stub's log for plugin `p` in `mode`. -/
def call (p mode : String) : String :=
  s!"exe mitos-gate accept --workspace examples/acme --plugin {p} --model Models.{p}.model --paranoid" ++
    (if mode.isEmpty then "" else s!" {mode}")

/-! ## A10: every accept goes through `accept --all`, which holds no plugin list -/

/-- Only these two entire lane lines may use the `accept-ci` subcommand.
The worker uses `accept --all --list` and AcceptAll.childArgs for each plugin.
Suite.AcceptanceEvidence checks the exact child arguments and order. -/
def verifyAcceptance := "    gate-bin/mitos-gate accept-ci verify \"$LANES\" \"$RUNNER_TEMP/accept-logs\""
def runAcceptance := "  step \"Lint and judge the full inventory\" " ++
  "/usr/bin/time -v .lake/build/bin/mitos-gate accept-ci run \"$1\" \"$out\""

/-- What A10 finds wrong in the command's source, the live plugins, the workflows, the lane script
and `nightly.yml`. The script test asked the same of `accept-plugins.sh`: no `PLUGINS` array, no
`mitos-gate accept` but its own in a workflow or the lane script, the accept lane's exact step, and
the nightly's `--record` and `--no-record` runs. -/
def a10Problems (source : String) (plugins : List String) (workflows : List (String × String))
    (lanes nightly : String) : List String :=
  let named := plugins.filter fun p => has source ("\"" ++ p ++ "\"")
  let steps := [verifyAcceptance, runAcceptance]
  let (partition, rest) := (lanes.splitOn "\n").partition steps.contains
  let direct := (workflows ++ [("ci-lane.sh", String.intercalate "\n" rest)]).filter fun (_, text) =>
    MitosGate.Base.Text.count "mitos-gate accept".toList text.toList !=
      MitosGate.Base.Text.count "mitos-gate accept --all".toList text.toList
  let step := "  step \"Every record is accepted, and the gate writes the committed record\" " ++
    "lake exe mitos-gate accept --all --record"
  (named.map fun p => s!"AcceptAll.lean names the plugin {p}, a list the records must give") ++
  (direct.map fun (n, _) => s!"{n} runs mitos-gate accept but through accept --all") ++
  (if partition == steps then [] else ["the exact PR worker and verifier are required once each"]) ++
  (if (lanes.splitOn "\n").contains step then [] else
    ["the CI accept lane does not accept every record through accept --all --record"]) ++
  (if has nightly "mitos-gate accept --all --record" then [] else
    ["nightly does not run accept --all --record"]) ++
  (if has nightly "mitos-gate accept --all --no-record" then [] else
    ["the canary does not run accept --all --no-record"])

/-! ## A16-lint: the script test's Python check, on the lane script and two workflows -/

/-- Python's `\s` and `str.isspace`, as `NoCache.pySpace` spells them. The suite keeps its own copy:
importing `NoCache` would bring the YAML reader and its audit into the test driver. -/
def sp (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
    n == 0x3000

/-- The text as Python's `open(path).read()` gives it: `\r\n` and `\r` read as `\n`. -/
def universal : List Char → List Char
  | '\r' :: '\n' :: cs => '\n' :: universal cs
  | '\r' :: cs => '\n' :: universal cs
  | c :: cs => c :: universal cs
  | [] => []

/-- The line breaks of Python's `str.splitlines()`. -/
def lineBreak (c : Char) : Bool :=
  c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' || c == '\x1c' || c == '\x1d' ||
    c == '\x1e' || c == '\x85' || c == '\u2028' || c == '\u2029'

/-- Python's `str.splitlines()`. -/
def splitlines (s : String) : List String :=
  go [] s.toList
where
  go (cur : List Char) : List Char → List String
    | [] => if cur.isEmpty then [] else [String.ofList cur.reverse]
    | '\r' :: '\n' :: cs => String.ofList cur.reverse :: go [] cs
    | c :: cs => if lineBreak c then String.ofList cur.reverse :: go [] cs else go (c :: cur) cs

def lstrip (s : String) : String := String.ofList (s.toList.dropWhile sp)
def strip (s : String) : String := String.ofList ((s.toList.dropWhile sp).reverse.dropWhile sp).reverse

/-- `build`: `cd examples/acme && lake build|lake --dir eval/(?:score|diff) (?:build|exe)`. -/
def judgedBuild (s : String) : Bool :=
  ["cd examples/acme && lake build", "lake --dir eval/score build", "lake --dir eval/score exe",
    "lake --dir eval/diff build", "lake --dir eval/diff exe"].any (has s)

def nameChar (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || c == '_'

/-- The name of a line that is exactly `NAME() {`, `NAME` in `[a-z_]+`. -/
def header (line : String) : Option String :=
  let cs := line.toList
  let name := cs.takeWhile nameChar
  if !name.isEmpty && cs.drop name.length == "() {".toList then some (String.ofList name) else none

/-- The matches of `(?ms)^([a-z_]+)\(\) \{\n(.*?)^\}$`, in order, on the lines of the text split at
`\n`: the name, the body, and the numbers of the header line and of the closing `}` line. The lazy
body ends at the first line that is exactly `}`. A header that no such line follows leaves none
after it either, so no match starts after it. -/
def blocks (lines : List String) : List (String × String × Nat × Nat) :=
  go 0 none lines
where
  go : Nat → Option (String × Nat × List String) → List String → List (String × String × Nat × Nat)
    | _, _, [] => []
    | i, none, l :: ls =>
      match header l with
      | some name => go (i + 1) (some (name, i, [])) ls
      | none => go (i + 1) none ls
    | i, some (name, start, acc), l :: ls =>
      if l == "}" then (name, String.join (acc.reverse.map (· ++ "\n")), start, i) :: go (i + 1) none ls
      else go (i + 1) (some (name, start, l :: acc)) ls

/-- A match of `(?m)^([a-z_]+)\(\) \{ (.*) \}$` on one line: the name and the body. -/
def oneLiner (line : String) : Option (String × String) :=
  let cs := line.toList
  let name := cs.takeWhile nameChar
  let r := cs.drop name.length
  if !name.isEmpty && "() { ".toList.isPrefixOf r then
    let body := r.drop 5
    if body.length ≥ 2 && body.drop (body.length - 2) == [' ', '}'] then
      some (String.ofList name, String.ofList (body.take (body.length - 2)))
    else none
  else none

/-- Python's `funcs[name] = body` on a dict: a new name goes last, a known one keeps its place. -/
def upsert (fs : List (String × String)) (k v : String) : List (String × String) :=
  if fs.any (·.1 == k) then fs.map fun (a, b) => if a == k then (a, v) else (a, b) else fs ++ [(k, v)]

/-- The script's `funcs`: the multi-line functions, then the one-line ones. -/
def funcs (src : String) : List (String × String) :=
  let lines := src.splitOn "\n"
  let multi := (blocks lines).foldl (fun fs (n, b, _, _) => upsert fs n b) []
  (lines.filterMap oneLiner).foldl (fun fs (n, b) => upsert fs n b) multi

/-- How many non-overlapping matches of `(?m)(?:^\s+|["';|&(] *)NAME(?:\s|;|$)` the text holds, as
`len(call.findall(text))` counts them. -/
def calls (name : String) (text : String) : Nat :=
  go true text.toList (text.length + 1)
where
  /-- The rest of a match after `NAME`: what it consumes, or `none`. -/
  tail (r : List Char) : Option (List Char) :=
    match r with
    | [] => some []
    | c :: cs => if sp c || c == ';' then some cs else none
  /-- A match at the start of `cs`, `atStart` when that is the start of a line: the rest after it. -/
  matchAt (atStart : Bool) (cs : List Char) : Option (List Char) :=
    match cs with
    | [] => none
    | c :: rest =>
      if atStart && sp c then
        let r := rest.dropWhile sp
        if name.toList.isPrefixOf r then tail (r.drop name.length) else none
      else if "\"';|&(".toList.contains c then
        let r := rest.dropWhile (· == ' ')
        if name.toList.isPrefixOf r then tail (r.drop name.length) else none
      else none
  go (atStart : Bool) (cs : List Char) : Nat → Nat
    | 0 => 0
    | fuel + 1 =>
      match cs with
      | [] => 0
      | c :: rest =>
        match matchAt atStart cs with
        | some after =>
          let before := cs.take (cs.length - after.length)
          1 + (if after.isEmpty then 0 else go (before.getLast? == some '\n') after fuel)
        | none => go (c == '\n') rest fuel

/-- `(?m)^\s*continue-on-error:`. -/
def continueOnError (text : String) : Bool :=
  (text.splitOn "\n").any fun l => "continue-on-error:".toList.isPrefixOf (l.toList.dropWhile sp)

/-- The group of the first match of `(?m)^\s*id:\s*(\S+)`. Each `\s*` may cross line ends. -/
def idOf (text : String) : Option String :=
  go true text.toList (text.length + 1)
where
  go (atStart : Bool) (cs : List Char) : Nat → Option String
    | 0 => none
    | fuel + 1 =>
      match cs with
      | [] => none
      | c :: rest =>
        let found := if atStart then
            let r := cs.dropWhile sp
            if "id:".toList.isPrefixOf r then
              let tok := ((r.drop 3).dropWhile sp).takeWhile (!sp ·)
              if tok.isEmpty then none else some (String.ofList tok)
            else none
          else none
        match found with
        | some t => some t
        | none => go (c == '\n') rest fuel

/-- The script's `steps_of`: each step of each job after `jobs:`, its lines joined by `\n`. -/
def stepsOf (text : String) : List (Option String × String) := Id.run do
  let mut inJobs := false
  let mut job : Option String := none
  let mut step : Option (List String) := none
  let mut found : Array (Option String × String) := #[]
  for line in splitlines (String.ofList (universal text.toList)) do
    if line == "jobs:" then
      inJobs := true
      continue
    if !inJobs then continue
    if line.startsWith "  " && !line.startsWith "   " && line.endsWith ":" then
      if let some s := step then found := found.push (job, "\n".intercalate s)
      step := none
      job := some (String.ofList ((strip line).toList.dropLast))
      continue
    if line.startsWith "      - " then
      if let some s := step then found := found.push (job, "\n".intercalate s)
      step := some [line]
      continue
    match step with
    | some s =>
      if line.startsWith "       " || strip line == "" then step := some (s ++ [line])
      else
        found := found.push (job, "\n".intercalate s)
        step := none
    | none => pure ()
  if let some s := step then found := found.push (job, "\n".intercalate s)
  return found.toList

/-- The lint step's command. -/
def lintCall : String := "mitos-gate accept --all --lint-only"

/-- The first line of `eval_lane` must be exactly the lint step:
`  step "[^"]*" lake exe mitos-gate accept --all --lint-only`. -/
def lintStepLine (l : String) : Bool :=
  let cs := l.toList
  let pre := "  step \"".toList
  let r := cs.drop pre.length
  pre.isPrefixOf cs && r.dropWhile (· != '"') == ("\" lake exe " ++ lintCall).toList

/-- The checks of one workflow, `needed` the jobs that must hold a gated judged build. -/
def workflowProblem (path : String) (text : String) (needed : List String) : Option String := Id.run do
  let mut current : Option String := none
  let mut lintId : Option String := none
  let mut gated : List (Option String) := []
  for (job, t) in stepsOf text do
    if current != job then
      current := job
      lintId := none
    let jobName := job.getD "None"
    if has t lintCall then
      if continueOnError t then return some s!"{path} {jobName}: the lint step sets continue-on-error"
      match idOf t with
      | none => return some s!"{path} {jobName}: the lint step has no id"
      | some i => lintId := some i
    if judgedBuild t then
      match lintId with
      | none => return some s!"{path} {jobName}: a judged build has no lint step before it"
      | some i =>
        if !has t s!"steps.{i}.outcome == 'success'" then
          return some s!"{path} {jobName}: a judged build does not require {i} to succeed"
      gated := gated ++ [job]
  let missing := needed.filter fun j => !gated.contains (some j)
  if missing.isEmpty then return none
  return some s!"{path}: no gated judged build in {", ".intercalate missing}"

/-- The script test's A16-lint on the lane script and `ci.yml` and `nightly.yml`: the first problem,
in its order, or none. -/
def lintFirst (lanesText ciText nightlyText : String) : Option String := Id.run do
  let lanesPath := ".github/scripts/ci-lane.sh"
  let src := String.ofList (universal lanesText.toList)
  let lines := src.splitOn "\n"
  if !lines.contains "set -euo pipefail" then
    return some s!"{lanesPath}: no set -euo pipefail, so a failed lint does not stop the lane"
  let fs := funcs src
  let some lane := fs.lookup "eval_lane"
    | return some s!"{lanesPath}: eval_lane does not build the example workspace"
  if !judgedBuild lane then
    return some s!"{lanesPath}: eval_lane does not build the example workspace"
  let kept := (splitlines lane).filter fun l => !(strip l).isEmpty && !(lstrip l).startsWith "#"
  let some first := kept.head? | return some s!"{lanesPath}: eval_lane has no line"
  if !lintStepLine first then
    return some s!"{lanesPath}: the first step of eval_lane is not the bare lint: {first}"
  for (name, body) in fs do
    if name == "eval_lane" || !judgedBuild body then continue
    if calls name src != calls name lane then
      return some s!"{lanesPath}: {name} runs a judged build and is called outside eval_lane"
  let inBlock := fun (i : Nat) => (blocks lines).any fun (_, _, a, b) => a ≤ i && i ≤ b
  let outside := (lines.zipIdx.filter fun (_, i) => !inBlock i).map (·.1)
  if outside.any judgedBuild then
    return some s!"{lanesPath}: a judged build runs outside a function"
  if let some p := workflowProblem ".github/workflows/ci.yml" ciText [] then return some p
  workflowProblem ".github/workflows/nightly.yml" nightlyText ["full", "diff"]

example : splitlines "a\r\nb\rc\n\nd\n" = ["a", "b", "c", "", "d"] := by decide +kernel
example : splitlines "" = [] := by decide +kernel
example : oneLiner "f() { a } }" = some ("f", "a }") := by decide +kernel
example : oneLiner "f() { }" = none := by decide +kernel
example : lintStepLine "  step \"t\" lake exe mitos-gate accept --all --lint-only" = true := by
  decide +kernel
example : lintStepLine "  step \"t\" lake exe mitos-gate accept --all --lint-only x" = false := by
  decide +kernel

/-! ## The cases -/

/-- The first line that `locale -a` lists as `en_US.utf8` or `en_US.utf-8`, in any case. -/
def utf8Locale : IO (Option String) := do
  try
    let r ← Workspace.runProc "locale" #["-a"] (timeoutMs := some 10000)
    if r.exitCode != 0 then return none
    return (MitosGate.Base.Text.linesOf r.stdout).find? fun l =>
      l.toLower == "en_us.utf8" || l.toLower == "en_us.utf-8"
  catch _ => return none

/-- The script test's cases, in its order and under its labels. -/
def scriptCases (fx : Fx) (live : Tree) (source : String) (plugins : List String) : CheckM Unit := do
  let acme := fx.acme
  -- A1 to A7: --record
  fx.fresh
  let o ← gate fx ["--record"]
  expectRun "A1 both plugins accepted with --paranoid --record, records unchanged" o 0
  let ls ← fx.logLines
  expect "A1: two --paranoid --record calls"
    ((ls.filter (·.endsWith "--paranoid --record")).length == 2) s!"log {repr ls}"
  fx.fresh
  let o ← gate fx ["--record"] [("CORE", "c2")]
  expectRun "A2 a record that differs from the gate's is red" o 1 (errorLine recordedMsg)
  discard <| Workspace.git fx.repo #["add", "--", "examples/acme/accepted/"]
  let o ← gate fx ["--record"] [("CORE", "c2")]
  expectRun "A2-staged a staged record that matches the gate's is red" o 1
    (errorLine (leftMsg ("M  examples/acme/accepted/GoMod.json, " ++
      "M  examples/acme/accepted/ToyRequire.json")))
  fx.fresh
  fx.record "Notes"
  fx.plugin "Notes"
  let o ← gate fx ["--record"]
  expectRun "A2-untracked an untracked record that matches the gate's is red" o 1
    (errorLine (leftMsg "?? examples/acme/accepted/Notes.json"))
  fx.fresh
  discard <| Workspace.git fx.repo #["rm", "-q", "examples/acme/accepted/GoMod.json"]
  let o ← gate fx ["--record"]
  expectRun "A3 a deleted record is red" o 1
    (errorLine (namesMsg "GoMod ToyRequire " "ToyRequire "))
  fx.fresh
  fx.plugin "Evil"
  let o ← gate fx ["--record"]
  expectRun "A4 an extra plugin is red before any accept" o 1
    (errorLine (namesMsg "Evil GoMod ToyRequire " "GoMod ToyRequire "))
  noAccept fx "A4"
  fx.fresh
  fx.setRecord "Evil" "{}\n"
  let o ← gate fx ["--record"]
  expectRun "A5 an orphan record is red" o 1
    (errorLine (namesMsg "GoMod ToyRequire " "Evil GoMod ToyRequire "))
  fx.fresh
  IO.FS.writeFile (acme / "accepted" / ".GoMod.json.1.tmp") ""
  let o ← gate fx ["--record"]
  expectRun "A6 a temp file in accepted/ is red" o 1
    (errorLine (strayRecords "examples/acme/accepted/.GoMod.json.1.tmp"))
  fx.fresh
  let o ← gate fx ["--record"] [("REJECT", "GoMod")]
  expectRun "A7 a rejected plugin is red" o 1 "VERDICT: REJECTED"
  -- A8, A9
  fx.fresh
  let o ← gate fx ["--no-record"] [("CORE", "c2")]
  expectRun "A8 --no-record passes no --record and checks no record" o 0
  let log ← fx.lakeLog
  expect "A8: --record was not passed" (!has log "--record") s!"log {repr log}"
  expect "A8: two accepts" ((← fx.logLines).length == 2) s!"log {repr log}"
  fx.fresh
  let o ← gate fx ["--bogus"]
  expectRun "A9 an unknown mode is a usage error" o 2 "usage:"
  -- A10
  let ps := a10Problems source plugins live.workflows live.lanes
    ((live.workflows.lookup "nightly.yml").getD "")
  expect "A10 every workflow accepts through accept --all, which holds no plugin list"
    (ps.isEmpty && !plugins.isEmpty) s!"{ps}, live plugins {plugins}"
  -- A11 to A13: --record
  fx.fresh
  Workspace.runOk "ln" #["-s", "GoMod.lean", (acme / "Plugins" / "Evil.lean").toString]
  let o ← gate fx ["--record"]
  expectRun "A11 an extra symlink plugin is red before any accept" o 1
    (errorLine (strayPlugins "examples/acme/Plugins/Evil.lean"))
  noAccept fx "A11"
  fx.fresh
  Workspace.writeFile acme "Plugins/Evil/X.lean" ""
  let o ← gate fx ["--record"]
  expectRun "A12 a plugin in a subdirectory of Plugins/ is red before any accept" o 1
    (errorLine (strayPlugins "examples/acme/Plugins/Evil, examples/acme/Plugins/Evil/X.lean"))
  noAccept fx "A12"
  fx.fresh
  Workspace.writeFile acme "Models/X.lean" ""
  Workspace.runOk "ln" #["-s", "../Models", (acme / "Plugins" / "Evil").toString]
  let o ← gate fx ["--record"]
  expectRun "A13 a symlink to a directory in Plugins/ is red before any accept" o 1
    (errorLine (strayPlugins "examples/acme/Plugins/Evil"))
  noAccept fx "A13"
  -- A14-lint, A15-lint, A16-lint
  fx.fresh
  let o ← gate fx ["--lint-only"]
  expectRun "A14-lint --lint-only runs gate 0 and gate 1 for each plugin and does not record" o 0
  let ls ← fx.logLines
  expect "A14-lint: two --lint-only calls" ((ls.filter (·.endsWith "--lint-only")).length == 2)
    s!"log {repr ls}"
  expect "A14-lint: --record was not passed" (!ls.any (has · "--record")) s!"log {repr ls}"
  expect "A14-lint: no build ran" (!ls.any (has · " build")) s!"log {repr ls}"
  fx.fresh
  let o ← gate fx ["--lint-only"] [("REJECT", "GoMod")]
  expectRun "A15-lint a lint rejection stops the step" o 1 "VERDICT: REJECTED"
  let ls ← fx.logLines
  expect "A15-lint: the rejection stopped at the first plugin" (ls.length == 1) s!"log {repr ls}"
  let nightly := (live.workflows.lookup "nightly.yml").getD ""
  let lint := lintFirst live.lanes ((live.workflows.lookup "ci.yml").getD "") nightly
  expect "A16-lint judged builds require the lint step to succeed" lint.isNone s!"{lint}"
  -- A14, A15: --list and a third record
  fx.fresh
  let o ← gate fx ["--list"]
  expectRun "A14 --list prints the matrix and runs no accept" o 0
  expect "A14: the matrix" (o.out == "[\"GoMod\",\"ToyRequire\"]\n" && o.err.isEmpty) o.show
  noAccept fx "A14"
  fx.fresh
  fx.plugin "Docs_2"
  fx.record "Docs_2"
  fx.commit "add Docs_2"
  let o ← gate fx ["--list"]
  expectRun "A15 a third committed record expands the matrix" o 0
  expect "A15: the matrix" (o.out == "[\"Docs_2\",\"GoMod\",\"ToyRequire\"]\n" && o.err.isEmpty) o.show
  noAccept fx "A15"
  for mode in ["--lint-only", "--record"] do
    IO.FS.writeFile fx.log ""
    let o ← gate fx [mode]
    expectRun s!"A15 a new committed record adds one gate call ({mode})" o 0
    let ls ← fx.logLines
    expect s!"A15: three gate calls ({mode})" (ls.length == 3) s!"log {repr ls}"
    for p in ["Docs_2", "GoMod", "ToyRequire"] do
      expect s!"A15: the call of {p} ({mode})" (ls.contains (call p mode)) s!"log {repr ls}"
  -- A16, A17
  for mode in ["--record", "--no-record"] do
    fx.fresh
    let o ← gate fx [mode, "ToyRequire"]
    expectRun s!"A16 a named plugin runs alone ({mode})" o 0
    let log ← fx.lakeLog
    let want := call "ToyRequire" (if mode == "--record" then mode else "") ++ "\n"
    expect s!"A16: the one accept call ({mode})" (log == want) s!"log {repr log}, want {repr want}"
  fx.fresh
  let o ← gate fx ["--record", "Unknown"]
  expectRun "A17 an unknown plugin is refused" o 1 (errorLine "accepted/ holds no record for Unknown")
  noAccept fx "A17"
  -- A18: no records
  for mode in ["--list", "--lint-only", "--record", "--no-record"] do
    fx.fresh
    for p in ["ToyRequire", "GoMod"] do
      IO.FS.removeFile (acme / "Plugins" / s!"{p}.lean")
      IO.FS.removeFile (acme / "accepted" / s!"{p}.json")
    let o ← gate fx [mode]
    expectRun s!"A18 no records is red ({mode})" o 1 (errorLine noRecordMsg)
    noAccept fx s!"A18 ({mode})"
  -- A19 to A21: the records
  fx.fresh
  fx.setRecord "ToyRequire" (Fx.recordText "ToyRequire" "Models.GoMod.model")
  let o ← gate fx ["--record", "GoMod"]
  expectRun "A19 an unselected record with the wrong model is red before any accept" o 1
    (errorLine (noModelMsg "ToyRequire"))
  noAccept fx "A19"
  fx.fresh
  fx.setRecord "GoMod" "{\n"
  let o ← gate fx ["--no-record"]
  expectRun "A20 malformed JSON is red before any accept" o 1 (errorLine (noPluginMsg "GoMod"))
  noAccept fx "A20"
  fx.fresh
  fx.setRecord "GoMod" "{\"plugin\": \"Other\", \"model\": \"Models.GoMod.model\", \"core\": \"c1\"}\n"
  let o ← gate fx ["--list"]
  expectRun "A21 a record naming a different plugin is red" o 1 (errorLine (noPluginMsg "GoMod"))
  noAccept fx "A21"
  -- A22: extra arguments
  for args in [["--list", "GoMod"], ["--lint-only", "GoMod"], ["--record", "GoMod", "ToyRequire"],
      ["--no-record", "GoMod", "ToyRequire"]] do
    fx.fresh
    let o ← gate fx args
    let mode := args.headD ""
    expectRun s!"A22 extra arguments are a usage error ({mode})" o 2 "usage:"
    noAccept fx s!"A22 ({mode})"
  -- A23: byte order, whatever the locale
  fx.fresh
  for p in ["ToyRequire", "GoMod"] do
    IO.FS.removeFile (acme / "Plugins" / s!"{p}.lean")
    IO.FS.removeFile (acme / "accepted" / s!"{p}.json")
  for p in ["Zed", "alpha"] do
    fx.plugin p
    fx.record p
  let loc ← utf8Locale
  let o ← gate fx ["--list"] (loc.toList.map fun l => ("LC_ALL", l))
  expectRun s!"A23 --list sorts in the C locale{(loc.map (s!", also under LC_ALL={·}")).getD ""}" o 0
  expect "A23: the order" (o.out == "[\"Zed\",\"alpha\"]\n" && o.err.isEmpty) o.show
  -- A24 to A29
  fx.fresh
  Workspace.runOk "mv" #[(acme / "accepted" / "GoMod.json").toString, (fx.repo / "GoMod.json").toString]
  Workspace.runOk "ln" #["-s", "../../../GoMod.json", (acme / "accepted" / "GoMod.json").toString]
  let o ← gate fx ["--record"]
  expectRun "A24 a record that links to a regular file outside accepted/ is red before any accept" o 1
    (errorLine (strayRecords "examples/acme/accepted/GoMod.json"))
  noAccept fx "A24"
  for mode in ["--record", "--no-record", "--list"] do
    fx.fresh
    fx.setRecord "GoMod" ("{\"plugin\":\"GoMod\",\"model\":\"Models.ToyRequire.model\"}\n" ++
      "{\"plugin\":\"GoMod\",\"model\":\"Models.GoMod.model\"}\n")
    let o ← gate fx [mode]
    expectRun s!"A25 a record of two JSON documents is red before any accept ({mode})" o 1
      (errorLine (notOneMsg "GoMod"))
    noAccept fx s!"A25 ({mode})"
  for mode in ["--record", "--no-record"] do
    fx.fresh
    let o ← gate fx [mode, ""]
    expectRun s!"A26 an empty plugin name is a usage error ({mode})" o 2 "usage:"
    noAccept fx s!"A26 ({mode})"
  fx.fresh
  IO.FS.removeDirAll (acme / "accepted")
  IO.FS.removeDirAll (acme / "Plugins")
  let o ← gate fx ["--list"]
  expectRun "A27 no record directories in a checkout is red" o 1 (errorLine noRecordMsg)
  noAccept fx "A27"
  fx.fresh
  Workspace.runOk "mv" #[(acme / "accepted").toString, (fx.repo / "records").toString]
  Workspace.runOk "ln" #["-s", "../../records", (acme / "accepted").toString]
  let o ← gate fx ["--list"]
  expectRun "A28 the record directory itself must reside in the workspace" o 1
    (errorLine "accepted/ must be a directory in the workspace, not a symbolic link")
  noAccept fx "A28"
  fx.fresh
  IO.FS.writeFile (acme / "Plugins" / "README") ""
  let o ← gate fx ["--list"]
  expectRun "A29 Plugins/ holds only valid plugin files" o 1
    (errorLine (strayPlugins "examples/acme/Plugins/README"))
  noAccept fx "A29"
  -- A30, A31: names that are no identifier
  for name in ["2Docs", "_Docs", "Docs-2"] do
    fx.fresh
    fx.record name
    let o ← gate fx ["--record"]
    expectRun s!"A30 invalid record filename {name}.json" o 1
      (errorLine (strayRecords s!"examples/acme/accepted/{name}.json"))
    noAccept fx s!"A30 {name}"
    fx.fresh
    fx.plugin name
    let o ← gate fx ["--record"]
    expectRun s!"A31 invalid plugin filename {name}.lean" o 1
      (errorLine (strayPlugins s!"examples/acme/Plugins/{name}.lean"))
    noAccept fx s!"A31 {name}"
  -- A32: the script edited the record with jq; these are the texts it wrote, compact
  for (field, kind, text) in [
      ("plugin", "missing", "{\"model\": \"Models.GoMod.model\", \"core\": \"c1\"}\n"),
      ("plugin", "array", "{\"plugin\": [\"GoMod\"], \"model\": \"Models.GoMod.model\", \"core\": \"c1\"}\n"),
      ("model", "missing", "{\"plugin\": \"GoMod\", \"core\": \"c1\"}\n"),
      ("model", "array", "{\"plugin\": \"GoMod\", \"model\": [\"Models.GoMod.model\"], \"core\": \"c1\"}\n")] do
    fx.fresh
    fx.setRecord "GoMod" text
    let o ← gate fx ["--record"]
    expectRun s!"A32 invalid {field} field ({kind})" o 1
      (errorLine (if field == "plugin" then noPluginMsg "GoMod" else noModelMsg "GoMod"))
    noAccept fx s!"A32 {field} {kind}"

/-- A record of `GoMod` whose `core` is `value`. -/
def goModWith (value : String) : String :=
  "{\"plugin\": \"GoMod\", \"model\": \"Models.GoMod.model\", \"core\": " ++ value ++ "}\n"

/-- The cases of what the Lean command does beyond the script. -/
def newCases (fx : Fx) : CheckM Unit := do
  let acme := fx.acme
  fx.fresh
  let o ← gate fx []
  expectRun "N1 no mode is a usage error" o 2 "usage:"
  noAccept fx "N1"
  fx.fresh
  let o ← gate fx ["--no-record"] [("REJECT", "GoMod"), ("REJECT_CODE", "7")]
  expectRun "N2 the exit code of the first failed accept is the command's" o 7
  expect "N2: no accept after it" ((← fx.logLines).length == 1) (← fx.lakeLog)
  fx.fresh
  IO.FS.removeDirAll (acme / "Plugins")
  let o ← gate fx ["--list"]
  expectRun "N3 no Plugins/ holds no plugin" o 1
    (errorLine (namesMsg "" "GoMod ToyRequire "))
  noAccept fx "N3"
  fx.fresh
  Workspace.runOk "mv" #[(acme / "Plugins").toString, (fx.repo / "plugins").toString]
  Workspace.runOk "ln" #["-s", "../../plugins", (acme / "Plugins").toString]
  let o ← gate fx ["--list"]
  expectRun "N4 a Plugins/ that links to a directory holds no plugin, as find did not follow it" o 1
    (errorLine (namesMsg "" "GoMod ToyRequire "))
  noAccept fx "N4"
  fx.fresh
  IO.FS.removeDirAll (acme / "accepted")
  IO.FS.writeFile (acme / "accepted") ""
  let o ← gate fx ["--list"]
  expectRun "N5 an accepted/ that is a file holds no record" o 1 (errorLine noRecordMsg)
  noAccept fx "N5"
  fx.fresh
  IO.FS.writeBinFile (acme / "accepted" / "GoMod.json")
    ((Fx.recordText "GoMod" "Models.GoMod.model").toUTF8 ++ ByteArray.mk #[0xff, 0x0a])
  let o ← gate fx ["--list"]
  expectRun "N6 a record that is not UTF-8 is red" o 1 (errorLine (noPluginMsg "GoMod"))
  noAccept fx "N6"
  fx.fresh
  fx.setRecord "GoMod"
    "{\"plugin\": \"GoMod\", \"plugin\": \"GoMod\", \"model\": \"Models.GoMod.model\"}\n"
  let o ← gate fx ["--list"]
  expectRun "N7 a record that repeats a key is red, where jq took the last" o 1
    (errorLine (noPluginMsg "GoMod"))
  noAccept fx "N7"
  fx.fresh
  fx.setRecord "GoMod" ("{\"plugin\": \"Other\", \"model\": \"x\"}\n" ++
    "{\"plugin\": \"GoMod\", \"model\": \"Models.GoMod.model\"}\n")
  let o ← gate fx ["--list"]
  expectRun "N8 the plugin is read from the last document, as jq -e answered for the last" o 1
    (errorLine (notOneMsg "GoMod"))
  fx.fresh
  fx.setRecord "GoMod" ("{\"plugin\": \"GoMod\", \"model\": \"Models.GoMod.model\"}\n" ++
    "{\"plugin\": \"Other\", \"model\": \"Models.GoMod.model\"}\n")
  let o ← gate fx ["--list"]
  expectRun "N9 a last document that names another plugin is red" o 1
    (errorLine (noPluginMsg "GoMod"))
  fx.fresh
  fx.setRecord "GoMod" ("{\"plugin\": \"GoMod\", \"model\": \"Models.GoMod.model\"}\n" ++
    "{\"plugin\": \"GoMod\", \"model\": \"y\"}\n")
  let o ← gate fx ["--list"]
  expectRun "N10 the model may be in any document, as jq's select printed it from any" o 1
    (errorLine (notOneMsg "GoMod"))
  fx.fresh
  fx.setRecord "GoMod" (goModWith "\"c1\"" ++ "1\n")
  let o ← gate fx ["--list"]
  expectRun "N11 a last document that is no object is red" o 1 (errorLine (noPluginMsg "GoMod"))
  fx.fresh
  fx.setRecord "GoMod" (goModWith "\"\\ud800\"")
  let o ← gate fx ["--list"]
  expectRun "N12 a lone high surrogate escape is red, as jq refuses it" o 1
    (errorLine (noPluginMsg "GoMod"))
  fx.fresh
  fx.setRecord "GoMod" (goModWith "\"\\udc00\"")
  let o ← gate fx ["--list"]
  expectRun "N13 a lone low surrogate escape passes, as jq takes it" o 0
  let nest (n : Nat) := String.ofList (List.replicate n '[' ++ List.replicate n ']')
  fx.fresh
  fx.setRecord "GoMod" (goModWith (nest 254))
  let o ← gate fx ["--list"]
  expectRun "N14 254 arrays in the object pass, as jq's parse stack holds them" o 0
  fx.fresh
  fx.setRecord "GoMod" (goModWith (nest 255))
  let o ← gate fx ["--list"]
  expectRun "N15 255 arrays in the object are red, as jq's parse stack is full" o 1
    (errorLine (noPluginMsg "GoMod"))
  noAccept fx "N15"
  fx.fresh
  fx.setRecord "GoMod" ("1true" ++ goModWith "\"c1\"")
  let o ← gate fx ["--list"]
  expectRun "N16 a literal that jq reads as one bad token is red as unreadable" o 1
    (errorLine (noPluginMsg "GoMod"))
  fx.fresh
  IO.FS.writeBinFile (acme / "accepted" / "GoMod.json")
    (ByteArray.mk #[0xef, 0xbb, 0xbf] ++ (goModWith "\"c1\"").toUTF8)
  let o ← gate fx ["--list"]
  expectRun "N17 a record that starts with a byte order mark is red" o 1
    (errorLine (noPluginMsg "GoMod"))
  fx.fresh
  fx.setRecord "GoMod" "  \n"
  let o ← gate fx ["--list"]
  expectRun "N18 a record with no document is red" o 1 (errorLine (noPluginMsg "GoMod"))
  fx.fresh
  fx.setRecord "GoMod" "{\"plugin\": \"Other\"}\n"
  fx.setRecord "ToyRequire" (Fx.recordText "ToyRequire" "Models.Other.model")
  let o ← gate fx ["--list"]
  expectRun "N19 the records are checked in byte order, and the first problem is reported" o 1
    (errorLine (noPluginMsg "GoMod"))
  expect "N19: one problem" (!has o.err "ToyRequire") o.show
  fx.fresh
  IO.FS.writeFile (acme / "accepted" / "50%.json") ""
  let o ← gate fx ["--list"]
  expectRun "N20 a message escapes % for the workflow command" o 1
    (errorLine (strayRecords "examples/acme/accepted/50%25.json"))
  expect "N20: no raw %" (!has o.err "50%.json") o.show
  fx.fresh
  IO.FS.writeFile (acme / "accepted" / "a\n::warning::x.json") ""
  let o ← gate fx ["--list"]
  expectRun "N21 a name with a line break stays on the one ::error:: line" o 1
    (errorLine (strayRecords "examples/acme/accepted/a\\u{000A}::warning::x.json"))
  expect "N21: one line" (((MitosGate.Base.Text.linesOf o.err).filter (· ≠ "")).length == 1) o.show
  fx.fresh
  let strays := ["d", "a", "g", "c", "h", "b", "f", "e"]
  for s in strays do IO.FS.writeFile (acme / "accepted" / s!"{s}.tmp") ""
  let o ← gate fx ["--list"]
  let want := ", ".intercalate ((strays.mergeSort).map (s!"examples/acme/accepted/{·}.tmp"))
  expect "N22 strays are listed in byte order, one line"
    (o.code == 1 && o.err == errorLine (strayRecords want)) o.show
  fx.fresh
  IO.FS.removeDirAll (fx.repo / ".git")
  let o ← gate fx ["--record"] [("GIT_CEILING_DIRECTORIES", fx.tmp.toString)]
  expectRun "N23 --record outside a Git repository is red" o 1 (errorLine recordedMsg)
  fx.fresh
  IO.FS.writeFile (fx.repo / "README") "untracked\n"
  IO.FS.writeFile (acme / "Plugins" / "GoMod.lean") "-- changed\n"
  let o ← gate fx ["--record"]
  expectRun "N24 --record looks only at accepted/: other files may be uncommitted" o 0
  fx.fresh
  fx.setRecord "GoMod" ("{\"plugin\": \"GoMod\", \"model\": \"Models.GoMod.model\", " ++
    "\"core\": \"c1\", \"note\": \"##[error]forged\"}\n")
  fx.commit "a record the gate does not write"
  let o ← gate fx ["--record"]
  expectRun "N25 a committed record that differs is red" o 1 (errorLine recordedMsg)
  expect "N25: the diff is printed with no workflow command in it"
    (has o.out "##\\u{005B}error]forged" && !has o.all "##[error]") o.show
  for mode in ["--no-record", "--lint-only"] do
    fx.fresh
    fx.record "Notes"
    fx.plugin "Notes"
    fx.setRecord "GoMod" (Fx.recordText "GoMod" "Models.GoMod.model" ++ "\n")
    let o ← gate fx [mode]
    expectRun s!"N26 {mode} does not check the committed records" o 0
    expect s!"N26: three accepts ({mode})" ((← fx.logLines).length == 3) (← fx.lakeLog)
  fx.fresh
  let o ← gate fx ["--no-record"] [("LC_ALL", "POSIX"), ("LAKE_ENV_LOG", fx.envLog.toString)]
  expectRun "N27 each accept runs under LC_ALL=C" o 0
  let seen ← IO.FS.readFile fx.envLog
  expect "N27: the locale each accept saw" (seen == "C\nC\n") s!"{repr seen}"
  match ← Workspace.findOnPath "git" with
  | none => expect "N28 the git on PATH" false "no git"
  | some realGit =>
    IO.FS.createDirAll fx.gitBin
    IO.FS.writeFile (fx.gitBin / "git") (gitStub realGit.toString)
    Workspace.runOk "chmod" #["+x", (fx.gitBin / "git").toString]
    fx.fresh
    let o ← gate fx ["--record"] [("GIT_FAIL_STATUS", "1")] (pathFirst := [fx.gitBin])
    expect "N28 a git status that fails is red with its exit code"
      (o.code == 1 && o.err ==
        errorLine "git status failed with exit 128: fatal: the stub refuses status\\u{000A}")
      o.show
    fx.fresh
    let o ← gate fx ["--record"] [("LC_ALL", "POSIX"), ("GIT_ENV_LOG", fx.gitLog.toString)]
      (pathFirst := [fx.gitBin])
    expectRun "N29 each git call runs under LC_ALL=C" o 0
    let seen ← IO.FS.readFile fx.gitLog
    expect "N29: the locale each git call saw" (seen == "diff C\nstatus C\n") s!"{repr seen}"
  fx.fresh
  let o ← gate fx ["--record", "Unknown"]
  expect "N30 the message is one workflow error command"
    (o.code == 1 && o.out.isEmpty && o.err == errorLine "accepted/ holds no record for Unknown")
    o.show
  fx.fresh
  -- the name is `a`, the byte 0xFF and `.json`; Lean's own calls cannot spell it, nor remove it
  let bad := "\"$1/$(printf 'a\\377.json')\""
  Workspace.runOk "bash" #["-c", s!"touch {bad}", "_", (acme / "accepted").toString]
  let o ← gate fx ["--list"]
  Workspace.runOk "bash" #["-c", s!"mv -- {bad} \"$1/gone\"", "_", (acme / "accepted").toString]
  let lines := (MitosGate.Base.Text.linesOf o.err).filter (· ≠ "")
  expect "N31 a name that is not UTF-8 stops the command on one ::error:: line"
    (o.code == 1 && o.out.isEmpty && lines.length == 1 && !has o.err "PANIC" &&
      o.err.startsWith "::error::accept --all: stopped on an I/O error: ") o.show
  noAccept fx "N31"
  fx.fresh
  let o ← gate fx ["--record"] [("LEAVE", "tmp/x.json")]
  expectRun "N32 --record names each file the gate left, also in a folder it made" o 1
    (errorLine (leftMsg "?? examples/acme/accepted/tmp/x.json"))
  -- the script passed each of these records: jq 1.7.1 stopped reading at the NUL byte, and it read
  -- each of these numbers
  for (kind, text) in [
      ("a NUL byte and text after the document", goModWith "\"c1\"" ++ "\x00garbage"),
      ("the number 01", goModWith "01"), ("the number .5", goModWith ".5"),
      ("the number 5.", goModWith "5."), ("the number +1", goModWith "+1"),
      ("nan", goModWith "nan"), ("NaN", goModWith "NaN"),
      ("an exponent above 100000", goModWith "1e100001")] do
    fx.fresh
    fx.setRecord "GoMod" text
    let o ← gate fx ["--no-record"]
    expectRun s!"N33 a record that jq read is red when Lean's reader refuses it: {kind}" o 1
      (errorLine (noPluginMsg "GoMod"))
    noAccept fx s!"N33 {kind}"
  fx.fresh
  fx.setRecord "GoMod" (goModWith "\"c1\", \"model\": \"x\"")
  let o ← gate fx ["--no-record"]
  expectRun "N34 a record that repeats its model key gets the plugin message, not the model's" o 1
    (errorLine (noPluginMsg "GoMod"))
  noAccept fx "N34"

/-! ## The mutations of A10 and A16-lint -/

def a10Mutations (live : Tree) (source : String) (plugins : List String) : CheckM Unit := do
  let nightly := (live.workflows.lookup "nightly.yml").getD ""
  let direct := "lake exe mitos-gate accept --workspace examples/acme --plugin GoMod " ++
    "--model Models.GoMod.model --paranoid"
  let cases : List (String × String × List (String × String) × String × String) :=
    [ ("X1 a plugin list in the command", source ++ "\ndef plugins : List String := [\"GoMod\"]\n",
        live.workflows, live.lanes, nightly),
      ("X2 a workflow judges one plugin itself", source,
        live.workflows.map (fun (n, t) => if n == "nightly.yml" then
          (n, replaceOnce t "        run: lake exe mitos-gate accept --all --record\n"
            s!"        run: lake exe mitos-gate accept --all --record && {direct}\n") else (n, t)),
        live.lanes, nightly),
      ("X3 the lane script judges one plugin itself", source, live.workflows,
        replaceOnce live.lanes "accept() {\n" s!"accept() \{\n  {direct}\n", nightly),
      ("X4 the accept lane does not record", source, live.workflows,
        replaceOnce live.lanes "lake exe mitos-gate accept --all --record\n"
          "lake exe mitos-gate accept --all --no-record\n", nightly),
      ("X5 nightly does not record", source, live.workflows, live.lanes,
        replaceOnce nightly "mitos-gate accept --all --record" "mitos-gate accept --all --no-record"),
      ("X6 the canary does not run --no-record", source, live.workflows, live.lanes,
        replaceOnce nightly "mitos-gate accept --all --no-record" "mitos-gate accept --all --list"),
      ("X7 the PR worker is absent", source, live.workflows,
        replaceOnce live.lanes runAcceptance "  :", nightly),
      ("X8 a second PR verifier", source, live.workflows,
        live.lanes ++ "\n" ++ verifyAcceptance ++ "\n", nightly),
      ("X9 a direct judgment alongside the PR worker", source, live.workflows,
        replaceOnce live.lanes runAcceptance (runAcceptance ++ "\n  " ++ direct), nightly) ]
  for (name, src, wfs, lanes, n) in cases do
    let changed := src != source || wfs.map (·.2) != live.workflows.map (·.2) || lanes != live.lanes ||
      n != nightly
    let ps := a10Problems src plugins wfs lanes n
    expect s!"A10 mutation {name} is rejected" (changed && ps.length == 1) s!"changed {changed}, {ps}"

def lintMutations (live : Tree) : CheckM Unit := do
  let ci := (live.workflows.lookup "ci.yml").getD ""
  let nightly := (live.workflows.lookup "nightly.yml").getD ""
  let lintLine := "  step \"Judged files pass gate 1 before any build\" lake exe mitos-gate accept --all --lint-only\n"
  let buildLine := "  step \"Example workspace builds\" bash -c 'cd examples/acme && lake build'\n"
  let lanes := live.lanes
  let gatedBuild := "        if: ${{ success() && steps.judged.outcome == 'success' }}\n" ++
    "        run: cd examples/acme && lake build\n"
  let diffLint := "      - name: Judged files pass gate 1 before any build\n        id: judged\n" ++
    "        run: lake exe mitos-gate accept --all --lint-only\n\n      - name: Build eval/diff"
  let cases : List (String × String × String × String × Option String) :=
    [ ("M1 no set -euo pipefail", replaceOnce lanes "set -euo pipefail\n" "set -eu\n", ci, nightly,
        some "no set -euo pipefail"),
      ("M2 eval_lane builds no judged workspace", replaceOnce lanes buildLine "", ci, nightly,
        some "eval_lane does not build the example workspace"),
      ("M3 the build before the lint", replaceOnce lanes (lintLine ++ buildLine) (buildLine ++ lintLine),
        ci, nightly, some "the first step of eval_lane is not the bare lint"),
      ("M4 a comment and a blank line before the lint are skipped",
        replaceOnce lanes ("eval_lane() {\n" ++ lintLine) ("eval_lane() {\n  # lint first\n\n" ++ lintLine),
        ci, nightly, none),
      ("M5 the lint runs another mode",
        replaceOnce lanes lintLine (lintLine.replace "--lint-only" "--no-record"), ci, nightly,
        some "the first step of eval_lane is not the bare lint"),
      ("M6 a function with a judged build runs outside eval_lane",
        replaceOnce lanes "accept() {\n" "accept() {\n  diff_runner\n", ci, nightly,
        some "diff_runner runs a judged build and is called outside eval_lane"),
      ("M7 a one-line function with a judged build runs outside eval_lane",
        replaceOnce lanes "core() {\n" "judge_now() { lake --dir eval/diff build; }\ncore() {\n  judge_now\n",
        ci, nightly, some "judge_now runs a judged build and is called outside eval_lane"),
      ("M8 a judged build outside a function",
        replaceOnce lanes "# --- dispatch" "lake --dir eval/score build\n# --- dispatch", ci, nightly,
        some "a judged build runs outside a function"),
      ("W1 the lint step has no id", lanes, ci, replaceOnce nightly "        id: judged\n" "",
        some "nightly.yml full: the lint step has no id"),
      ("W2 the lint step may fail", lanes, ci,
        replaceOnce nightly "        id: judged\n" "        id: judged\n        continue-on-error: true\n",
        some "nightly.yml full: the lint step sets continue-on-error"),
      ("W3 a judged build does not wait for the lint", lanes, ci,
        replaceOnce nightly gatedBuild "        run: cd examples/acme && lake build\n",
        some "nightly.yml full: a judged build does not require judged to succeed"),
      ("W4 a job's judged build waits on another job's lint", lanes, ci,
        replaceOnce nightly diffLint "      - name: Build eval/diff",
        some "nightly.yml diff: a judged build has no lint step before it"),
      ("W5 a ci.yml job runs a judged build", lanes,
        replaceOnce ci "  scorecard-comment:\n"
          "  extra:\n    steps:\n      - run: cd examples/acme && lake build\n  scorecard-comment:\n",
        nightly, some "ci.yml extra: a judged build has no lint step before it"),
      ("W6 nightly's diff job is gone", lanes, ci, replaceOnce nightly "\n  diff:\n" "\n  difference:\n",
        some "nightly.yml: no gated judged build in diff") ]
  for (name, l, c, n, want) in cases do
    let changed := l != lanes || c != ci || n != nightly
    let got := lintFirst l c n
    let ok := match want, got with
      | none, none => true
      | some w, some g => has g w
      | _, _ => false
    expect s!"A16-lint mutation {name}" (changed && ok) s!"changed {changed}, got {got}, want {want}"

/-- Exercise the one-value parser after the jq-compatible scan. A single-document
reader would conflate two valid documents with a malformed second document. -/
def parserCases : CheckM Unit := do
  let parse := MitosGate.AcceptAll.parseDocs
  let nested := fun n => String.ofList (List.replicate n '[' ++ ['0'] ++ List.replicate n ']')
  expect "adjacent values keep their order"
    (parse " \n{}[true] \t\"λ\"" == some [.obj ∅, .arr #[.bool true], .str "λ"])
  expect "a malformed second document fails the whole read" (parse "{}[").isNone
  expect "a duplicate key in a later document fails the whole read" (parse "{}\n{\"k\":1,\"k\":2}").isNone
  expect "a full depth budget is available for each document"
    ((parse (nested 256 ++ nested 256)).map List.length == some 2)
  expect "the jq depth boundary still applies after a valid document"
    (parse ("{}" ++ nested 257)).isNone

def run (ctx : Context) : CheckM Unit := do
  parserCases
  let root := ctx.root
  let live ← liveTree root
  let source ← IO.FS.readFile (root / "gate" / "MitosGate" / "AcceptAll.lean")
  let plugins := (((← (root / "examples" / "acme" / "Plugins").readDir).map (·.fileName)).toList.filterMap
    fun n => if n.endsWith ".lean" then some (String.ofList (n.toList.take (n.length - 5))) else none)
  expect "A16-lint port: calls counts the matches findall finds, none overlapping"
    (calls "f" "  f\n  f x; g f\n\"f;  ( f\nxf f" == 4 && calls "f" "  f f" == 1) ""
  expect "A16-lint port: idOf takes the first id, its blanks crossing line ends"
    (idOf "x\n  id:\n  judged\n" == some "judged" && idOf "x id: a\n  id:  b c" == some "b") ""
  a10Mutations live source plugins
  lintMutations live
  IO.FS.withTempDir fun tmp => do
    let fx : Fx := { root, tmp, path := (← IO.getEnv "PATH").getD "" }
    IO.FS.createDirAll fx.bin
    IO.FS.writeFile (fx.bin / "lake") stub
    Workspace.runOk "chmod" #["+x", (fx.bin / "lake").toString]
    scriptCases fx live source plugins
    newCases fx

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.AcceptAll
