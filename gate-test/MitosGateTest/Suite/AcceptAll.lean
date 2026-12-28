module

public import MitosGate.AcceptAll
public import MitosGate.Base.Text
public import MitosGate.Workflow.NoCache
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.WorkflowNoCache
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate accept --all`, run on the gate binary. The cases A1 to A23 began in a shell script's
test, and N1 to N15 cover what the Lean command does beyond that script. A message is checked
whole, as the one `::error::` line the command prints.

Each case runs the binary at the root of a scratch folder whose `examples/acme/Plugins` holds the
plugins `GoMod` and `ToyRequire`, with a stub `lake` first on `PATH`. The stub logs its arguments,
exits 9 unless called as `exe mitos-gate accept` and 8 without `--paranoid`, and rejects the plugin
named by `REJECT` (with exit `REJECT_CODE`, 1 by default). A10 and A16-lint read the live tree. A10:
no workflow or lane judges a plugin but through `accept --all`, and the command holds no plugin
list. A16-lint is a port of a Python check: no judged build runs before the lint step has passed.
Each of the two also rejects mutations of the live files, one for each of its rules.
-/

namespace MitosGateTest.Suite.AcceptAll

open System (FilePath)
open MitosGate.Workflow.NoCache (pySpace)
open Workspace (has)
open WorkflowNoCache (clip replaceOnce Tree liveTree)

/-- The bound on one call of the gate. -/
def childMs : Nat := 30000

/-- The stub `lake`. It logs the `LC_ALL` it sees to `LAKE_ENV_LOG` when that is set. -/
def stub : String :=
  "#!/usr/bin/env bash\n" ++
  "set -euo pipefail\n" ++
  "echo \"$*\" >> \"$LAKE_LOG\"\n" ++
  "[ -z \"${LAKE_ENV_LOG:-}\" ] || echo \"${LC_ALL-unset}\" >> \"$LAKE_ENV_LOG\"\n" ++
  "[ \"$1 $2 $3\" = \"exe mitos-gate accept\" ] || exit 9\n" ++
  "case \" $* \" in *\" --paranoid \"*) ;; *) exit 8 ;; esac\n" ++
  "plugin=\n" ++
  "while [ $# -gt 0 ]; do\n" ++
  "  case $1 in --plugin) plugin=$2; shift ;; esac\n" ++
  "  shift\n" ++
  "done\n" ++
  "if [ \"$plugin\" = \"${REJECT:-}\" ]; then echo \"VERDICT: REJECTED\"; exit \"${REJECT_CODE:-1}\"; fi\n" ++
  "echo \"VERDICT: ACCEPTED\"\n"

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
def log (fx : Fx) : FilePath := fx.tmp / "lake.log"
def envLog (fx : Fx) : FilePath := fx.tmp / "lake-env.log"

def plugin (fx : Fx) (p : String) : IO Unit :=
  IO.FS.writeFile (fx.acme / "Plugins" / s!"{p}.lean") ""

/-- A workspace with the two plugins, and an empty log. -/
def fresh (fx : Fx) : IO Unit := do
  if ← fx.repo.pathExists then IO.FS.removeDirAll fx.repo
  IO.FS.createDirAll (fx.acme / "Plugins")
  for p in ["ToyRequire", "GoMod"] do fx.plugin p
  IO.FS.writeFile fx.log ""
  if ← fx.envLog.pathExists then IO.FS.removeFile fx.envLog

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

/-- Run `mitos-gate accept --all <args>` at the root of the scratch folder, with the stub
first on `PATH` and the stub's variables unset but those that `env` sets. -/
def gate (fx : Fx) (args : List String) (env : List (String × String) := []) : IO Out := do
  let path := s!"{fx.bin}:{fx.path}"
  let base : List (String × Option String) :=
    [("PATH", some path), ("LAKE_LOG", some fx.log.toString), ("REJECT", none),
      ("REJECT_CODE", none), ("LAKE_ENV_LOG", none)]
  let kept := base.filter fun (p : String × Option String) => !env.any (·.1 == p.1)
  let r ← Workspace.runGate fx.root (#["accept", "--all"] ++ args.toArray) (some fx.repo)
    (kept ++ env.map fun (p : String × String) => (p.1, some p.2)).toArray (some childMs)
  return { code := r.exitCode, out := r.stdout, err := r.stderr }

/-- The one `::error::` line that `accept --all` prints for `msg`. -/
def errorLine (msg : String) : String := s!"::error::accept --all: {msg}\n"

def strayPlugins (paths : String) : String :=
  s!"Plugins/ holds a nonregular Lean entry, a folder of no plugin or an invalid name: {paths}"
def noPluginsMsg : String := "Plugins/ holds no plugin to judge"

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

/-- The two calls of the `accept-ci` subcommand that the lane script makes, once each.
The worker uses `accept --all --list` and AcceptAll.childArgs for each plugin.
Suite.AcceptanceEvidence checks the exact child arguments and order. -/
def verifyAcceptance := "mitos-gate accept-ci verify "
def runAcceptance := "mitos-gate accept-ci run "

/-- The live `nightly.yml` and `canary.yml`. -/
def nightlies (live : Tree) : String × String :=
  ((live.workflows.lookup "nightly.yml").getD "", (live.workflows.lookup "canary.yml").getD "")

/-- What A10 finds wrong in the command's source, the live plugins, the workflows, the lane script,
`nightly.yml` and `canary.yml`. The script test asked the same of `accept-plugins.sh`: no `PLUGINS`
array, no `mitos-gate accept` but its own in a workflow or the lane script, one run in the accept lane,
and one in the nightly, on the committed pins, and one in the canary, on its own. -/
def a10Problems (source : String) (plugins : List String) (workflows : List (String × String))
    (lanes : String) (nightlies : String × String) : List String :=
  let named := plugins.filter fun p => has source ("\"" ++ p ++ "\"")
  let count (part text : String) := MitosGate.Base.Text.count part.toList text.toList
  let own (n : String) := if n == "ci-lane.sh" then count verifyAcceptance lanes + count runAcceptance lanes else 0
  let direct := (workflows ++ [("ci-lane.sh", lanes)]).filter fun (n, text) =>
    count "mitos-gate accept" text != count "mitos-gate accept --all" text + own n
  (named.map fun p => s!"AcceptAll.lean names the plugin {p}, a list Plugins/ must give") ++
  (direct.map fun (n, _) => s!"{n} runs mitos-gate accept but through accept --all") ++
  (if [verifyAcceptance, runAcceptance].all (count · lanes == 1) then [] else
    ["the PR worker and its verifier are required once each"]) ++
  (if count "mitos-gate accept --all --judge" lanes == 1 then [] else
    ["the CI accept lane does not judge every plugin through accept --all --judge"]) ++
  (if [nightlies.1, nightlies.2].all fun text => count "mitos-gate accept --all --judge" text == 1 then []
    else ["nightly and canary do not each run accept --all --judge once"])

/-! ## A16-lint: the script test's Python check, on the lane script and two workflows -/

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

def lstrip (s : String) : String := String.ofList (s.toList.dropWhile pySpace)
def strip (s : String) : String := String.ofList ((s.toList.dropWhile pySpace).reverse.dropWhile pySpace).reverse

/-- The build of the example workspace in the sandbox (#720). -/
def sandboxBuild : String := "lake exe mitos-gate sandbox build --workspace examples/acme"

/-- A step that builds or runs judged files: the sandboxed build, one that skips the sandbox, or
`lake --dir eval/(?:score|diff) (?:build|exe)`, also in the script that does so for the eval lane. -/
def judgedBuild (s : String) : Bool :=
  [sandboxBuild, "cd examples/acme && lake", "lake --dir examples/acme", "lake -d examples/acme",
    "lake --dir eval/score build", "lake --dir eval/score exe",
    "lake --dir eval/diff build", "lake --dir eval/diff exe",
    ".github/scripts/oracles.sh"].any (has s)

/-- A build of the example workspace on the runner, in the ways a step would spell it. A guard
against putting the old step back, not against a hostile workflow, which the owner reviews. -/
def bareBuild (s : String) : Bool :=
  ["cd examples/acme && lake", "lake --dir examples/acme", "lake -d examples/acme"].any (has s)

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
    | c :: cs => if pySpace c || c == ';' then some cs else none
  /-- A match at the start of `cs`, `atStart` when that is the start of a line: the rest after it. -/
  matchAt (atStart : Bool) (cs : List Char) : Option (List Char) :=
    match cs with
    | [] => none
    | c :: rest =>
      if atStart && pySpace c then
        let r := rest.dropWhile pySpace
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
  (text.splitOn "\n").any fun l => "continue-on-error:".toList.isPrefixOf (l.toList.dropWhile pySpace)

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
            let r := cs.dropWhile pySpace
            if "id:".toList.isPrefixOf r then
              let tok := ((r.drop 3).dropWhile pySpace).takeWhile (!pySpace ·)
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

/-- The checks of one workflow, `needed` the jobs that must hold a gated judged build. The scorer,
which takes the judged modules from the sandboxed build, waits for that build too. -/
def workflowProblem (path : String) (text : String) (needed : List String) : Option String := Id.run do
  let mut current : Option String := none
  let mut lintId : Option String := none
  let mut buildId : Option String := none
  let mut gated : List (Option String) := []
  for (job, t) in stepsOf text do
    if current != job then
      current := job
      lintId := none
      buildId := none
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
      if bareBuild t then return some s!"{path} {jobName}: the example workspace builds outside the sandbox"
      if has t sandboxBuild then buildId := idOf t
      if has t "lake --dir eval/score" then
        let some b := buildId
          | return some s!"{path} {jobName}: the scorer has no sandboxed build with an id before it"
        if !has t s!"steps.{b}.outcome == 'success'" then
          return some s!"{path} {jobName}: the scorer does not require {b} to succeed"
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
  if bareBuild src then
    return some s!"{lanesPath}: the example workspace builds outside the sandbox"
  if !has lane sandboxBuild then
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

/-- The script test's cases, in its order. -/
def scriptCases (fx : Fx) (live : Tree) (source : String) (plugins : List String) : CheckM Unit := do
  let acme := fx.acme
  fx.fresh
  let o ← gate fx ["--judge"]
  expectRun "A1 both plugins accepted with --paranoid" o 0
  expectEq "A1: one call for each plugin, in byte order" (← fx.logLines)
    [call "GoMod" "", call "ToyRequire" ""]
  fx.fresh
  let o ← gate fx ["--judge"] [("REJECT", "GoMod")]
  expectRun "A7 a rejected plugin is red" o 1 "VERDICT: REJECTED"
  fx.fresh
  let o ← gate fx ["--bogus"]
  expectRun "A9 an unknown mode is a usage error" o 2 "usage:"
  for mode in ["--record", "--no-record"] do
    fx.fresh
    let o ← gate fx [mode]
    expectRun s!"A9 {mode} is a usage error" o 2 "usage:"
    noAccept fx s!"A9 ({mode})"
  -- A10
  let ps := a10Problems source plugins live.workflows live.lanes (nightlies live)
  expect "A10 every workflow accepts through accept --all, which holds no plugin list"
    (ps.isEmpty && !plugins.isEmpty) s!"{ps}, live plugins {plugins}"
  -- A11 to A13: entries that are not plugins, in every mode
  for mode in ["--list", "--lint-only", "--judge"] do
    fx.fresh
    Workspace.runOk "ln" #["-s", "GoMod.lean", (acme / "Plugins" / "Evil.lean").toString]
    let o ← gate fx [mode]
    expectRun s!"A11 an extra symlink plugin is red before any accept ({mode})" o 1
      (errorLine (strayPlugins "examples/acme/Plugins/Evil.lean"))
    noAccept fx s!"A11 ({mode})"
    fx.fresh
    Workspace.writeFile acme "Plugins/Evil/X.lean" ""
    let o ← gate fx [mode]
    expectRun s!"A12 a plugin in a subdirectory of Plugins/ is red before any accept ({mode})" o 1
      (errorLine (strayPlugins "examples/acme/Plugins/Evil, examples/acme/Plugins/Evil/X.lean"))
    noAccept fx s!"A12 ({mode})"
    fx.fresh
    Workspace.writeFile acme "Models/X.lean" ""
    Workspace.runOk "ln" #["-s", "../Models", (acme / "Plugins" / "Evil").toString]
    let o ← gate fx [mode]
    expectRun s!"A13 a symlink to a directory in Plugins/ is red before any accept ({mode})" o 1
      (errorLine (strayPlugins "examples/acme/Plugins/Evil"))
    noAccept fx s!"A13 ({mode})"
  -- A14-lint, A15-lint, A16-lint
  fx.fresh
  let o ← gate fx ["--lint-only"]
  expectRun "A14-lint --lint-only runs gate 0 and gate 1 for each plugin" o 0
  expectEq "A14-lint: two --lint-only calls" (← fx.logLines)
    [call "GoMod" "--lint-only", call "ToyRequire" "--lint-only"]
  fx.fresh
  let o ← gate fx ["--lint-only"] [("REJECT", "GoMod")]
  expectRun "A15-lint a lint rejection stops the step" o 1 "VERDICT: REJECTED"
  let ls ← fx.logLines
  expect "A15-lint: the rejection stopped at the first plugin" (ls.length == 1) s!"log {repr ls}"
  let nightly := (live.workflows.lookup "nightly.yml").getD ""
  let lint := lintFirst live.lanes ((live.workflows.lookup "ci.yml").getD "") nightly
  expect "A16-lint judged builds require the lint step to succeed" lint.isNone s!"{lint}"
  let canary := workflowProblem ".github/workflows/canary.yml" (nightlies live).2 []
  expect "A16-lint the canary has no judged build without a lint step" canary.isNone s!"{canary}"
  -- A14, A15: --list and a third plugin
  fx.fresh
  let o ← gate fx ["--list"]
  expectRun "A14 --list prints the plugins and runs no accept" o 0
  expect "A14: the list" (o.out == "[\"GoMod\",\"ToyRequire\"]\n" && o.err.isEmpty) o.show
  noAccept fx "A14"
  fx.fresh
  fx.plugin "Docs_2"
  let o ← gate fx ["--list"]
  expectRun "A15 a third plugin expands the list" o 0
  expect "A15: the list" (o.out == "[\"Docs_2\",\"GoMod\",\"ToyRequire\"]\n" && o.err.isEmpty) o.show
  noAccept fx "A15"
  for (mode, extra) in [("--lint-only", "--lint-only"), ("--judge", "")] do
    IO.FS.writeFile fx.log ""
    let o ← gate fx [mode]
    expectRun s!"A15 a new plugin adds one gate call ({mode})" o 0
    expectEq s!"A15: three gate calls ({mode})" (← fx.logLines)
      (["Docs_2", "GoMod", "ToyRequire"].map (call · extra))
  -- A16, A17
  fx.fresh
  let o ← gate fx ["--judge", "ToyRequire"]
  expectRun "A16 a named plugin runs alone" o 0
  expectEq "A16: the one accept call" (← fx.logLines) [call "ToyRequire" ""]
  fx.fresh
  let o ← gate fx ["--judge", "Unknown"]
  expectRun "A17 an unknown plugin is refused" o 1 (errorLine "there is no plugin Unknown")
  noAccept fx "A17"
  -- A18: no plugins
  for mode in ["--list", "--lint-only", "--judge"] do
    fx.fresh
    for p in ["ToyRequire", "GoMod"] do IO.FS.removeFile (acme / "Plugins" / s!"{p}.lean")
    let o ← gate fx [mode]
    expectRun s!"A18 no plugins is red ({mode})" o 1 (errorLine noPluginsMsg)
    noAccept fx s!"A18 ({mode})"
  -- A19: extra arguments
  for args in [["--list", "GoMod"], ["--lint-only", "GoMod"], ["--judge", "GoMod", "ToyRequire"]] do
    fx.fresh
    let o ← gate fx args
    let mode := args.headD ""
    expectRun s!"A19 extra arguments are a usage error ({mode})" o 2 "usage:"
    noAccept fx s!"A19 ({mode})"
  -- A20: byte order, whatever the locale
  fx.fresh
  for p in ["ToyRequire", "GoMod"] do IO.FS.removeFile (acme / "Plugins" / s!"{p}.lean")
  for p in ["Zed", "alpha"] do fx.plugin p
  let loc ← utf8Locale
  let o ← gate fx ["--list"] (loc.toList.map fun l => ("LC_ALL", l))
  expectRun s!"A20 --list sorts in the C locale{(loc.map (s!", also under LC_ALL={·}")).getD ""}" o 0
  expect "A20: the order" (o.out == "[\"Zed\",\"alpha\"]\n" && o.err.isEmpty) o.show
  fx.fresh
  let o ← gate fx ["--judge", ""]
  expectRun "A21 an empty plugin name is a usage error" o 2 "usage:"
  noAccept fx "A21"
  fx.fresh
  IO.FS.writeFile (acme / "Plugins" / "README") ""
  let o ← gate fx ["--list"]
  expectRun "A22 Plugins/ holds only valid plugin files" o 1
    (errorLine (strayPlugins "examples/acme/Plugins/README"))
  noAccept fx "A22"
  for name in ["2Docs", "_Docs", "Docs-2"] do
    fx.fresh
    fx.plugin name
    let o ← gate fx ["--judge"]
    expectRun s!"A23 invalid plugin filename {name}.lean" o 1
      (errorLine (strayPlugins s!"examples/acme/Plugins/{name}.lean"))
    noAccept fx s!"A23 {name}"

/-- The cases of what the Lean command does beyond the script. -/
def newCases (fx : Fx) : CheckM Unit := do
  let acme := fx.acme
  fx.fresh
  let o ← gate fx []
  expectRun "N1 no mode is a usage error" o 2 "usage:"
  noAccept fx "N1"
  fx.fresh
  let o ← gate fx ["--judge"] [("REJECT", "GoMod"), ("REJECT_CODE", "7")]
  expectRun "N2 the exit code of the first failed accept is the command's" o 7
  expect "N2: no accept after it" ((← fx.logLines).length == 1) (← fx.lakeLog)
  fx.fresh
  IO.FS.removeDirAll (acme / "Plugins")
  let o ← gate fx ["--list"]
  expectRun "N3 no Plugins/ holds no plugin" o 1 (errorLine noPluginsMsg)
  noAccept fx "N3"
  fx.fresh
  Workspace.runOk "mv" #[(acme / "Plugins").toString, (fx.repo / "plugins").toString]
  Workspace.runOk "ln" #["-s", "../../plugins", (acme / "Plugins").toString]
  let o ← gate fx ["--list"]
  expectRun "N4 Plugins/ itself must reside in the workspace" o 1
    (errorLine "Plugins/ must be a directory in the workspace, not a symbolic link")
  noAccept fx "N4"
  fx.fresh
  IO.FS.removeDirAll (acme / "Plugins")
  IO.FS.writeFile (acme / "Plugins") ""
  let o ← gate fx ["--list"]
  expectRun "N5 a Plugins/ that is a file holds no plugin" o 1 (errorLine noPluginsMsg)
  noAccept fx "N5"
  fx.fresh
  IO.FS.writeFile (acme / "Plugins" / "50%.lean") ""
  let o ← gate fx ["--list"]
  expectRun "N6 a message escapes % for the workflow command" o 1
    (errorLine (strayPlugins "examples/acme/Plugins/50%25.lean"))
  expect "N6: no raw %" (!has o.err "50%.lean") o.show
  fx.fresh
  IO.FS.writeFile (acme / "Plugins" / "a\n::warning::x.lean") ""
  let o ← gate fx ["--list"]
  expectRun "N7 a name with a line break stays on the one ::error:: line" o 1
    (errorLine (strayPlugins "examples/acme/Plugins/a\\u{000A}::warning::x.lean"))
  expect "N7: one line" (((MitosGate.Base.Text.linesOf o.err).filter (· ≠ "")).length == 1) o.show
  fx.fresh
  let strays := ["d", "a", "g", "c", "h", "b", "f", "e"]
  for s in strays do IO.FS.writeFile (acme / "Plugins" / s!"{s}.tmp") ""
  let o ← gate fx ["--list"]
  let want := ", ".intercalate ((strays.mergeSort).map (s!"examples/acme/Plugins/{·}.tmp"))
  expect "N8 strays are listed in byte order, one line"
    (o.code == 1 && o.err == errorLine (strayPlugins want)) o.show
  fx.fresh
  let o ← gate fx ["--judge"] [("LC_ALL", "POSIX"), ("LAKE_ENV_LOG", fx.envLog.toString)]
  expectRun "N9 each accept runs under LC_ALL=C" o 0
  let seen ← IO.FS.readFile fx.envLog
  expect "N9: the locale each accept saw" (seen == "C\nC\n") s!"{repr seen}"
  fx.fresh
  let o ← gate fx ["--judge", "Unknown"]
  expect "N10 the message is one workflow error command"
    (o.code == 1 && o.out.isEmpty && o.err == errorLine "there is no plugin Unknown") o.show
  fx.fresh
  -- the name is `a`, the byte 0xFF and `.lean`; Lean's own calls cannot spell it, nor remove it
  let bad := "\"$1/$(printf 'a\\377.lean')\""
  Workspace.runOk "bash" #["-c", s!"touch {bad}", "_", (acme / "Plugins").toString]
  let o ← gate fx ["--list"]
  Workspace.runOk "bash" #["-c", s!"mv -- {bad} \"$1/gone\"", "_", (acme / "Plugins").toString]
  let lines := (MitosGate.Base.Text.linesOf o.err).filter (· ≠ "")
  expect "N11 a name that is not UTF-8 stops the command on one ::error:: line"
    (o.code == 1 && o.out.isEmpty && lines.length == 1 && !has o.err "PANIC" &&
      o.err.startsWith "::error::accept --all: stopped on an I/O error: ") o.show
  noAccept fx "N11"
  fx.fresh
  Workspace.writeFile acme "accepted/GoMod.json" "not a record\n"
  Workspace.writeFile acme "models.lock" "not a lock\n"
  let o ← gate fx ["--judge"]
  expectRun "N12 files left from the retired records and lock are not read" o 0
  fx.fresh
  for (m, imported) in [("GoMod", "GoMod.Reads"), ("GoMod/Reads", "GoMod.Sub.Rows"),
      ("GoMod/Sub/Rows", "Shared.Go.Tokens")] do
    Workspace.writeFile acme s!"Plugins/{m}.lean" s!"module\npublic import Plugins.{imported}\n"
  Workspace.writeFile acme "Plugins/Shared/Go/Tokens.lean" "module\n"
  let o ← gate fx ["--list"]
  expectRun "N13 the modules of a plugin and the shared ones are no plugins" o 0
  expect "N13: the list" (o.out == "[\"GoMod\",\"ToyRequire\"]\n" && o.err.isEmpty) o.show
  for (stray, make) in [("Shared.lean", "touch"), ("GoMod/README", "touch"), ("GoMod/2X.lean", "touch"),
      ("Shared/X.lean", "ln -s ../GoMod.lean"), ("GoMod/Sub", "ln -s ../../Models")] do
    fx.fresh
    for d in ["GoMod", "Shared"] do IO.FS.createDirAll (acme / "Plugins" / d)
    Workspace.runOk "bash" #["-c", s!"{make} \"$1\"", "_", (acme / "Plugins" / stray).toString]
    let o ← gate fx ["--judge"]
    expectRun s!"N14 {stray} ({make}) is no plugin and no module" o 1
      (errorLine (strayPlugins s!"examples/acme/Plugins/{stray}"))
    noAccept fx s!"N14 {stray}"
  -- A workspace build compiles such a module, and no plugin's gate 1 lints it.
  for unread in ["GoMod/Unused.lean", "Shared/Unused.lean"] do
    for mode in ["--list", "--lint-only", "--judge"] do
      fx.fresh
      Workspace.writeFile acme s!"Plugins/{unread}" "module\n"
      let o ← gate fx [mode]
      expectRun s!"N15 a module that no plugin imports is red before any accept ({mode}, {unread})" o 1
        (errorLine s!"no plugin imports Plugins/{unread}, so no gate would judge it")
      noAccept fx s!"N15 {unread} ({mode})"

/-! ## The mutations of A10 and A16-lint -/

def a10Mutations (live : Tree) (source : String) (plugins : List String) : CheckM Unit := do
  let (nightly, canary) := nightlies live
  let direct := "lake exe mitos-gate accept --workspace examples/acme --plugin GoMod " ++
    "--model Models.GoMod.model --paranoid"
  let cases : List (String × String × List (String × String) × String × String × String) :=
    [ ("X1 a plugin list in the command", source ++ "\ndef plugins : List String := [\"GoMod\"]\n",
        live.workflows, live.lanes, nightly, canary),
      ("X2 a workflow judges one plugin itself", source,
        live.workflows.map (fun (n, t) => if n == "nightly.yml" then
          (n, replaceOnce t "        run: lake exe mitos-gate accept --all --judge\n"
            s!"        run: lake exe mitos-gate accept --all --judge && {direct}\n") else (n, t)),
        live.lanes, nightly, canary),
      ("X3 the lane script judges one plugin itself", source, live.workflows,
        replaceOnce live.lanes "accept() {\n" s!"accept() \{\n  {direct}\n", nightly, canary),
      ("X4 the accept lane judges no plugin", source, live.workflows,
        replaceOnce live.lanes "lake exe mitos-gate accept --all --judge\n"
          "lake exe mitos-gate accept --all --lint-only\n", nightly, canary),
      ("X5 nightly judges no plugin", source, live.workflows, live.lanes,
        replaceOnce nightly "        run: lake exe mitos-gate accept --all --judge\n"
          "        run: lake exe mitos-gate accept --all --list\n", canary),
      ("X6 the canary judges no plugin", source, live.workflows, live.lanes, nightly,
        replaceOnce canary "          lake exe mitos-gate accept --all --judge\n"
          "          lake exe mitos-gate accept --all --list\n"),
      ("X7 the PR worker is absent", source, live.workflows,
        replaceOnce live.lanes runAcceptance "  :", nightly, canary),
      ("X8 a second PR verifier", source, live.workflows,
        live.lanes ++ "\n" ++ verifyAcceptance ++ "\n", nightly, canary),
      ("X9 a direct judgment alongside the PR worker", source, live.workflows,
        replaceOnce live.lanes runAcceptance (runAcceptance ++ "\n  " ++ direct), nightly, canary) ]
  for (name, src, wfs, lanes, n, c) in cases do
    let changed := src != source || wfs.map (·.2) != live.workflows.map (·.2) || lanes != live.lanes ||
      n != nightly || c != canary
    let ps := a10Problems src plugins wfs lanes (n, c)
    expect s!"A10 mutation {name} is rejected" (changed && ps.length == 1) s!"changed {changed}, {ps}"

def lintMutations (live : Tree) : CheckM Unit := do
  let ci := (live.workflows.lookup "ci.yml").getD ""
  let nightly := (live.workflows.lookup "nightly.yml").getD ""
  let lintLine := "  step \"Judged files pass gate 1 before any build\" lake exe mitos-gate accept --all --lint-only\n"
  let buildLine := "  step \"Example workspace builds in the sandbox, with no network and only its .lake writable\" " ++
    sandboxBuild ++ "\n"
  let bareLine := "  step \"Example workspace builds\" bash -c 'cd examples/acme && lake build --wfail'\n"
  let lanes := live.lanes
  let gatedBuild := "        if: ${{ success() && steps.judged.outcome == 'success' }}\n" ++
    s!"        run: {sandboxBuild}\n"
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
        replaceOnce lanes lintLine (lintLine.replace "--lint-only" "--judge"), ci, nightly,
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
      ("M9 the lane builds the workspace on the runner", replaceOnce lanes buildLine bareLine, ci, nightly,
        some "ci-lane.sh: the example workspace builds outside the sandbox"),
      ("M10 the lane builds the workspace on the runner too",
        replaceOnce lanes buildLine (buildLine ++ bareLine), ci, nightly,
        some "ci-lane.sh: the example workspace builds outside the sandbox"),
      ("W1 the lint step has no id", lanes, ci, replaceOnce nightly "        id: judged\n" "",
        some "nightly.yml full: the lint step has no id"),
      ("W2 the lint step may fail", lanes, ci,
        replaceOnce nightly "        id: judged\n" "        id: judged\n        continue-on-error: true\n",
        some "nightly.yml full: the lint step sets continue-on-error"),
      ("W3 a judged build does not wait for the lint", lanes, ci,
        replaceOnce nightly gatedBuild s!"        run: {sandboxBuild}\n",
        some "nightly.yml full: a judged build does not require judged to succeed"),
      ("W4 a job's judged build waits on another job's lint", lanes, ci,
        replaceOnce nightly diffLint "      - name: Build eval/diff",
        some "nightly.yml diff: a judged build has no lint step before it"),
      ("W5 a ci.yml job runs a judged build", lanes,
        replaceOnce ci "  scorecard-comment:\n"
          "  extra:\n    steps:\n      - run: cd examples/acme && lake build\n  scorecard-comment:\n",
        nightly, some "ci.yml extra: a judged build has no lint step before it"),
      ("W7 nightly builds the workspace on the runner", lanes, ci,
        replaceOnce nightly s!"        run: {sandboxBuild}\n"
          "        run: cd examples/acme && lake build --wfail\n",
        some "nightly.yml full: the example workspace builds outside the sandbox"),
      ("W8 the sandboxed build has no id", lanes, ci, replaceOnce nightly "        id: acme\n" "",
        some "nightly.yml full: the scorer has no sandboxed build with an id before it"),
      ("W9 the scorer does not wait for the sandboxed build", lanes, ci,
        replaceOnce nightly " && steps.acme.outcome == 'success'" "",
        some "nightly.yml full: the scorer does not require acme to succeed"),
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

def run (ctx : Context) : CheckM Unit := do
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
