module

-- Only so that a build of the tests checks the proofs about the program.
import Cli.Claims
import Cli.Proofs.CaseWords
import Cli.Proofs.Spelled
import CliTest.Kit
import CliTest.Speak
import CliTest.Suite.Acme
import CliTest.Suite.Agents
import CliTest.Suite.Before
import CliTest.Suite.Callers
import CliTest.Suite.Cheats
import CliTest.Suite.Case
import CliTest.Suite.Checks
import CliTest.Suite.Config
import CliTest.Suite.Connect
import CliTest.Suite.Contract
import CliTest.Suite.Coverage
import CliTest.Suite.Cut
import CliTest.Suite.Direct
import CliTest.Suite.Ends
import CliTest.Suite.First
import CliTest.Suite.Forms
import CliTest.Suite.Get
import CliTest.Suite.GoBroken
import CliTest.Suite.Grpc
import CliTest.Suite.Hidden
import CliTest.Suite.Holes
import CliTest.Suite.Impact
import CliTest.Suite.Imports
import CliTest.Suite.Kit
import CliTest.Suite.Lean
import CliTest.Suite.LeanActs
import CliTest.Suite.LeanRan
import CliTest.Suite.LeanRuns
import CliTest.Suite.LeanUnfolds
import CliTest.Suite.Library
import CliTest.Suite.Lines
import CliTest.Suite.Meets
import CliTest.Suite.Names
import CliTest.Suite.Outline
import CliTest.Suite.Pages
import CliTest.Suite.Programs
import CliTest.Suite.Projects
import CliTest.Suite.Ran
import CliTest.Suite.Random
import CliTest.Suite.Reader
import CliTest.Suite.Reads
import CliTest.Suite.Red
import CliTest.Suite.Requests
import CliTest.Suite.Routes
import CliTest.Suite.Run
import CliTest.Suite.Scripts
import CliTest.Suite.Show
import CliTest.Suite.Sends
import CliTest.Suite.Skills
import CliTest.Suite.Spelled
import CliTest.Suite.Stale
import CliTest.Suite.StandsIn
import CliTest.Suite.Still
import CliTest.Suite.Swaps
import CliTest.Suite.Targets
import CliTest.Suite.TypeScript
import CliTest.Suite.Units
import CliTest.Suite.Uses
import CliTest.Suite.Values
import CliTest.Suite.Written
import CliTest.Suite.Yaml

/-!
# `lake --dir cli test`

    lake --dir cli test                       every suite
    lake --dir cli test -- Grpc Holes         only these
    lake --dir cli test -- --list             their names
    lake --dir cli test -- --jobs 2           two at a time. The default is 4
    lake --dir cli test -- --part cases       only the suites that run the cases of `eval/coverage`, and with `--part rest` all others. CI has a job for each

It needs Lean, Git, Go, Node with npm, Clang, and Python with PyYAML. A tool that is missing is a failure, never a skip.
-/

namespace CliTest

-- The longest comes first, so that it does not run alone at the end.
def suites : List Suite := Suite.coverageSuites ++ [
  Suite.coverage, Suite.acme, Suite.agents, Suite.before, Suite.callers, Suite.madeUpCase, Suite.cheats, Suite.checks, Suite.config, Suite.connect, Suite.contract, Suite.direct, Suite.ends, Suite.first, Suite.forms, Suite.get,
  Suite.cut_, Suite.goBroken, Suite.grpc, Suite.hidden, Suite.holes, Suite.impact_, Suite.imports, Suite.kit, Suite.lean, Suite.leanActs, Suite.leanRan, Suite.leanUnfolds, Suite.library,
  Suite.lines, Suite.names, Suite.outline_, Suite.pages, Suite.programs, Suite.testsAlone, Suite.projects, Suite.reader, Suite.reads_, Suite.routes, Suite.runs, Suite.scripts, Suite.sends, Suite.show_, Suite.stale, Suite.skills, Suite.standsIn, Suite.swaps, Suite.targets, Suite.still, Suite.redChecks, Suite.leanRuns, Suite.random, Suite.spelled, Suite.ran, Suite.requests_, Suite.meets_,
  Suite.typescript, Suite.keptUnits, Suite.uses, Suite.values, Suite.written, Suite.yaml_]

structure Options where
  names : List String := []
  jobs : Nat := 4
  list : Bool := false
  part : Option Bool := none

/-- Whether this suite runs cases of `eval/coverage`. Each other one is in the rest, also a new one, so **each suite is in exactly one of the two parts**. -/
def hasCases (s : Suite) : Bool := (Suite.coverageParts.map (·.1)).contains s.name

def Options.picks (o : Options) (s : Suite) : Bool := (o.names.isEmpty || o.names.contains s.name) && o.part.all (· == hasCases s)

theorem parts_whole (s : Suite) : ({ part := some true : Options }.picks s != { part := some false : Options }.picks s) = true := by
  cases h : hasCases s <;> simp [Options.picks, h]

def options : List String → Options → Except String Options
  | [], o => .ok o
  | "--list" :: as, o => options as { o with list := true }
  | "--jobs" :: n :: as, o => match n.toNat? with
    | some (k + 1) => options as { o with jobs := k + 1 }
    | _ => .error s!"--jobs needs a number above 0, and not {n}"
  | "--part" :: p :: as, o => match p with
    | "cases" => options as { o with part := some true }
    | "rest" => options as { o with part := some false }
    | _ => .error s!"--part takes cases or rest, and not {p}"
  | a :: as, o => if (suites.map (·.name)).contains a then options as { o with names := o.names ++ [a] } else .error s!"no suite or option {a}"

structure Done where
  suite : String
  checks : Array Checked
  ms : Nat

def one (cli : System.FilePath) (s : Suite) : IO Done := do
  let t ← IO.monoMsNow
  let tmp ← IO.FS.createTempDir
  let (_, checks) ← try (group s.name (s.run ⟨cli, tmp⟩) : CheckM Unit).run #[] finally
    -- A program that the last question started can still write there. What stays is no fault of the suite.
    try IO.FS.removeDirAll tmp catch _ => IO.sleep 2000; try IO.FS.removeDirAll tmp catch e => IO.eprintln s!"{tmp} stays: {e}"
  return ⟨s.name, checks, (← IO.monoMsNow) - t⟩

/-- How long a suite can take, in minutes. The one that asks each case of `eval/coverage` takes longer than all others. -/
def limit (s : Suite) : Nat := if hasCases s then 60 else 10

/-- One that waits for ever would say nothing at all, and nobody would know which one it is. What it started ends with this program. -/
def within (cli : System.FilePath) (s : Suite) : IO Done := do
  let t ← IO.monoMsNow
  let run ← IO.asTask (one cli s) .dedicated
  repeat
    -- One that throws is a check that fails. If it ended the program, the other suites would wait for ever for a thread that runs their tasks.
    if ← IO.hasFinished run then match run.get with
      | .ok d => return d
      | .error e => return ⟨s.name, #[{ name := s!"{s.name}: runs to its end", ok := false, detail := toString e }], (← IO.monoMsNow) - t⟩
    if (← IO.monoMsNow) - t > limit s * 60000 then
      return ⟨s.name, #[{ name := s!"{s.name}: ends within {limit s} minutes", ok := false, detail := "it still runs" }], (← IO.monoMsNow) - t⟩
    IO.sleep 50
  throw (.userError "unreachable")

/-- The next one of `left`, and what is left then. One that is `big` has four questions at a time itself, so it waits while another big one is `busy`. -/
def take {α : Type} (big : α → Bool) (busy : Bool) : List α → Option α × List α
  | [] => (none, [])
  | a :: as => if busy && big a then let (b, bs) := take big busy as; (b, a :: bs) else (some a, as)

/-- **None is lost.** -/
theorem take_keeps {α : Type} (big : α → Bool) (busy : Bool) (as : List α) : ((take big busy as).1.toList ++ (take big busy as).2).Perm as := by
  induction as with
  | nil => simp [take]
  | cons a as ih =>
    unfold take
    split
    · exact List.perm_middle.trans (ih.cons a)
    · simp

/-- **Nobody stops while one can start.** If a worker gets none, all that is left is big, and the worker of the busy one takes it later. -/
theorem take_none {α : Type} {big : α → Bool} {busy : Bool} {as : List α} (h : (take big busy as).1 = none) : as = [] ∨ busy = true := by
  cases as with
  | nil => exact .inl rfl
  | cons a as => cases busy <;> simp_all [take]

/-- `jobs` workers take the next suite until none is left. -/
def all (cli : System.FilePath) (todo : List Suite) (jobs : Nat) : IO (List Done) := do
  let left ← IO.mkRef (todo, false)
  let worker : IO (List Done) := do
    let mut out := []
    for _ in todo do
      let next ← left.modifyGet fun (ss, busy) => let (s, ss) := take hasCases busy ss; (s, ss, busy || s.any hasCases)
      let some s := next | break
      out := (← within cli s) :: out
      if hasCases s then left.modify fun (ss, _) => (ss, false)
    return out
  let tasks ← (List.range (min jobs todo.length)).mapM fun _ => IO.asTask worker .dedicated
  return (← tasks.mapM fun t => do IO.ofExcept t.get).flatten

def Done.text (d : Done) : String :=
  let bad := d.checks.filter (!·.ok)
  let head := s!"{if bad.isEmpty then "ok  " else "FAIL"} {d.suite}: {d.checks.size} checks, {bad.size} failed, {d.ms / 1000}.{d.ms % 1000 / 100} s"
  "\n".intercalate (head :: bad.toList.map fun c => s!"  FAIL {c.name}\n" ++ "\n".intercalate ((c.detail.splitOn "\n").map ("       " ++ ·)))

end CliTest

open CliTest in
public def main (args : List String) : IO UInt32 := do
  if let ["--reader", "hides", real, root] := args then Speak.hides real root; return 0
  if let ["--reader", "edits", real, root] := args then Speak.edits real root; return 0
  if let ["--reader", "forgets", real, root] := args then Speak.forgets real root; return 0
  let o ← match options args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  if o.list then for s in suites.filter o.picks do IO.println s.name
                 return 0
  -- `<cli>/.lake/build/bin/mitos-cli-test`
  let some cli := ((((← IO.appPath).parent >>= (·.parent)) >>= (·.parent)) >>= (·.parent)) | IO.eprintln "the driver is not in a Lake package"; return 2
  -- A suite that nobody lists would never run, and nothing would say so.
  let onDisk := (← (cli / "CliTest" / "Suite").readDir).toList.filterMap fun e => (e.fileName.dropSuffix? ".lean").map (·.copy)
  let lost := onDisk.filter fun f => !(suites.map (·.name)).contains f
  unless lost.isEmpty do IO.eprintln s!"not in `suites` of CliTest/Main.lean: {lost}"; return 2
  let todo := suites.filter o.picks
  let done := (← all cli todo o.jobs).mergeSort fun a b => a.suite ≤ b.suite
  for d in done do IO.println d.text
  let failed := done.filter (·.checks.any (!·.ok))
  IO.println s!"{done.length} suites, {(done.map (·.checks.size)).sum} checks, {failed.length} suites failed"
  let code : UInt8 := if failed.isEmpty && done.length == todo.length then 0 else 1
  -- A suite that is stuck would keep the program here.
  (← IO.getStdout).flush; IO.Process.exit code
