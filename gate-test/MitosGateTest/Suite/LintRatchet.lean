module

public import MitosGate.Built
public import MitosGate.Lint
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

/-!
The ban ratchet: every ban of `Lint.bannedRules` (a word of `Lint.banned` or a syntax kind of
`Lint.bannedKinds`) is guarded by a cheat case (a `guards=` line in its `expect`) or listed in
`unguardedBans` or `unguardedSyntaxBans`, those lists together equal `eval/cheats/unguarded`, their
entries stay banned, and a cheat case guards `include_str`.

The built ratchet: every rule of gate 2's built check (`Built.Rule.all`) is named by a cheat case's
`built=` line or listed in `unguardedBuilt`, whose ids are the `built:` lines of
`eval/cheats/unguarded`.
-/

namespace MitosGateTest.Suite.LintRatchet

open MitosGate
open System (FilePath)

def unguardedBans : List String :=
  [ "sorry", "admit", "axiom", "noncomputable", "csimp", "init",
    "builtin_init", "never_extract", "native_decide", "native", "ofReduceBool", "reduceBool",
    "trustCompiler", "leading_parser", "trailing_parser", "scoped", "debug", "Lean",
    "run_tac", "builtin_run_tac", "by_elab", "builtin_by_elab", "try?", "suggestions", "autoParam",
    "eval%", "by_elabq", "run_tacq", "run_conv", "success_if_fail_with_msg", "pi_lower_bound",
    "pi_upper_bound", "from_lrat", "plausible", "calc?" ]

/-- The syntax-kind bans no cheat case guards yet. A `guards=` line needs a case whose
comparator-only run gets past the comparator (`Cheats.pastComparator`). -/
def unguardedSyntaxBans : List Lint.Rule :=
  [ .bannedKind "Inclusion.inclusion", .bannedKind "Inclusion.inclusion?",
    .bannedKind "Mathlib.Tactic.Hint.hintStx", .bannedKind "Lean.Parser.Tactic.tacticStop_" ]

/-- The `guards=` lines of the cheat cases under `root`, as (case, rule id), sorted by case. -/
def cheatGuards (root : FilePath) : IO (Array (String × String)) := do
  let mut out := #[]
  for e in ← System.FilePath.readDir (root / "eval" / "cheats") do
    let f := e.path / "expect"
    if !e.fileName.startsWith "." && (← e.path.isDir) && (← f.pathExists) then
      for l in (← IO.FS.readFile f).splitOn "\n" do
        if l.startsWith "guards=" then out := out.push (e.fileName, (l.drop 7).toString)
  return out.qsort (fun a b => a.1 < b.1)

/-- The built-check rules that no cheat case's `built=` line names yet. -/
def unguardedBuilt : List Built.Rule := []

/-- The ids of the `built=` lines of the cheat cases under `root`, as (case, rule id). -/
def cheatBuilt (root : FilePath) : IO (Array (String × String)) := do
  let mut out := #[]
  for e in ← System.FilePath.readDir (root / "eval" / "cheats") do
    let f := e.path / "expect"
    if !e.fileName.startsWith "." && (← e.path.isDir) && (← f.pathExists) then
      for l in (← IO.FS.readFile f).splitOn "\n" do
        if l.startsWith "built=" then
          for r in (l.drop 6).toString.splitOn "," do out := out.push (e.fileName, r)
  return out.qsort (fun a b => a.1 < b.1)

def isBuiltId (r : String) : Bool := r.startsWith "built:"

def builtRatchet (built : Array (String × String)) (unguarded : List String) : Array String := Id.run do
  let listed := unguardedBuilt.map (·.id)
  let mut errs := #[]
  for r in Built.Rule.all do
    let by_ := built.filter (·.2 == r.id) |>.map (·.1)
    if by_.isEmpty && !listed.contains r.id then
      errs := errs.push s!"{r.id} is named by no cheat case's built= line and not listed in unguardedBuilt"
    if !by_.isEmpty && listed.contains r.id then
      errs := errs.push s!"{r.id} is named by {", ".intercalate by_.toList}, so take it off unguardedBuilt and eval/cheats/unguarded"
  for r in listed do
    unless unguarded.contains r do
      errs := errs.push s!"eval/cheats/unguarded does not list {r}, which unguardedBuilt lists"
  for r in unguarded.filter isBuiltId do
    unless listed.contains r do
      errs := errs.push s!"eval/cheats/unguarded lists {r}, which unguardedBuilt does not"
  return errs

/-- The rule ids `eval/cheats/unguarded` lists, without blank and comment lines. -/
def unguardedRules (root : FilePath) : IO (List String) := do
  let txt ← IO.FS.readFile (root / "eval" / "cheats" / "unguarded")
  return (txt.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#"

def includeStrGuardError : String :=
  let includeId := Lint.Rule.includeStr.id
  s!"{includeId} is guarded by no cheat case (guards={includeId})"

/-- Add `includeStrGuardError` when no guard names `include_str`, tested with `Init`'s
`List.all`. -/
def appendMissingIncludeStr (guards : Array (String × String)) (errs : Array String) : Array String :=
  if guards.toList.all (·.2 != Lint.Rule.includeStr.id) then errs.push includeStrGuardError else errs

/-- What `appendMissingIncludeStr` adds: `includeStrGuardError`, exactly when no guard names
`include_str`. -/
theorem mem_appendMissingIncludeStr {guards : Array (String × String)} {errs : Array String}
    {e : String} :
    e ∈ (appendMissingIncludeStr guards errs).toList ↔
      e ∈ errs.toList ∨
        (e = includeStrGuardError ∧ ∀ g ∈ guards.toList, g.2 ≠ Lint.Rule.includeStr.id) := by
  unfold appendMissingIncludeStr
  split <;> rename_i h <;> simp only [List.all_eq_true, bne_iff_ne] at h
  · rw [Array.toList_push, List.mem_append, List.mem_singleton]
    exact ⟨fun | .inl he => .inl he | .inr he => .inr ⟨he, h⟩,
      fun | .inl he => .inl he | .inr ⟨he, _⟩ => .inr he⟩
  · exact ⟨Or.inl, fun | .inl he => he | .inr ⟨_, hall⟩ => absurd hall h⟩

theorem appendMissingIncludeStr_of_absent {guards : Array (String × String)} {errs : Array String}
    (h : ∀ g ∈ guards.toList, g.2 ≠ Lint.Rule.includeStr.id) :
    includeStrGuardError ∈ (appendMissingIncludeStr guards errs).toList :=
  mem_appendMissingIncludeStr.mpr (.inr ⟨rfl, h⟩)

def ratchet (guards : Array (String × String)) (unguarded : List String) : Array String :=
  let unguarded := unguarded.filter (!isBuiltId ·)
  appendMissingIncludeStr guards <| Id.run do
    let guardable := (Lint.Rule.fixed ++ Lint.bannedRules).filter (·.guardable) |>.map (·.id)
    let bans := Lint.bannedRules.map (·.id)
    let pinned := unguardedBans.map (fun b => (Lint.Rule.banned b).id) ++
      unguardedSyntaxBans.map (·.id)
    let mut errs := #[]
    for (c, r) in guards do
      unless guardable.contains r do
        errs := errs.push s!"eval/cheats/{c} has guards={r}, which names no lint rule a case can guard"
    for r in bans do
      let by_ := guards.filter (·.2 == r) |>.map (·.1)
      if by_.isEmpty && !pinned.contains r then
        errs := errs.push s!"{r} is guarded by no cheat case (guards={r}) and not listed in unguardedBans or unguardedSyntaxBans"
      if !by_.isEmpty && pinned.contains r then
        errs := errs.push s!"{r} is guarded by {", ".intercalate by_.toList}, so take it off unguardedBans or unguardedSyntaxBans, and eval/cheats/unguarded"
    for r in pinned do
      unless bans.contains r do
        errs := errs.push s!"unguardedBans or unguardedSyntaxBans lists {r}, which is not an entry of Lint.bannedRules"
      unless unguarded.contains r do
        errs := errs.push s!"eval/cheats/unguarded does not list {r}, which unguardedBans or unguardedSyntaxBans lists"
    for r in unguarded.eraseDups do
      unless pinned.contains r do
        errs := errs.push s!"eval/cheats/unguarded lists {r}, which neither unguardedBans nor unguardedSyntaxBans does (a merge may have dropped that ban from Lint.bannedRules and those lists)"
      if (unguarded.filter (· == r)).length > 1 then
        errs := errs.push s!"eval/cheats/unguarded lists {r} more than once"
    return errs

theorem ratchet_reports_missing_includeStr (guards : Array (String × String))
    (unguarded : List String) (h : ∀ g ∈ guards.toList, g.2 ≠ Lint.Rule.includeStr.id) :
    includeStrGuardError ∈ (ratchet guards unguarded).toList := by
  simp only [ratchet]
  exact appendMissingIncludeStr_of_absent h


def run (ctx : Context) : CheckM Unit := do
  let guards ← cheatGuards ctx.root
  let unguarded ← unguardedRules ctx.root
  let errs := ratchet guards unguarded
  expect "ratchet: every ban is guarded by a cheat case or listed in unguardedBans and eval/cheats/unguarded"
    errs.isEmpty ("; ".intercalate errs.toList)
  let built ← cheatBuilt ctx.root
  let builtErrs := builtRatchet built unguarded
  expect "built ratchet: every built-check rule is named by a cheat case's built= line or listed in unguardedBuilt and eval/cheats/unguarded"
    builtErrs.isEmpty ("; ".intercalate builtErrs.toList)
  for r in Built.Rule.all do
    let dropped := builtRatchet (built.filter (·.2 != r.id)) unguarded
    expect s!"built ratchet: dropping every built={r.id} is reported" (!dropped.isEmpty)
      s!"the built ratchet without built={r.id} reports nothing"
  let includeId := Lint.Rule.includeStr.id
  let dropped := ratchet (guards.filter (·.2 != includeId)) unguarded
  expect s!"ratchet: dropping guards={includeId} is reported" (dropped.any (· == includeStrGuardError))
    s!"the ratchet without guards={includeId} reports {dropped}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LintRatchet
