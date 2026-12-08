import MitosGate.Lint
import MitosGateTest.Suite

/-!
The ban ratchet: every ban of `Lint.bannedRules` (a word of `Lint.banned`, an attribute of
`Lint.bannedAttributes` or a syntax kind of `Lint.bannedKinds`) is guarded by a cheat case (a
`guards=` line in its `expect`) or listed in `unguardedBans` or `unguardedSyntaxBans`, those lists
together equal `eval/cheats/unguarded`, their entries stay banned, and a cheat case guards
`include_str`.
-/

namespace MitosGateTest.Suite.LintRatchet

open MitosGate
open System (FilePath)

def unguardedBans : List String :=
  [ "sorry", "admit", "axiom", "unsafe", "partial", "opaque", "noncomputable",
    "export", "csimp", "init", "builtin_init", "never_extract",
    "native_decide", "native", "ofReduceBool", "reduceBool", "trustCompiler",
    "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat",
    "binder_predicate", "instance", "scoped", "meta", "initialize", "builtin_initialize",
    "run_cmd", "run_elab", "run_meta", "debug", "Lean",
    "run_tac", "builtin_run_tac", "by_elab", "builtin_by_elab",
    "simproc",
    "builtin_simproc", "dsimproc", "builtin_dsimproc",
    "simproc_decl", "builtin_simproc_decl", "dsimproc_decl", "builtin_dsimproc_decl",
    "cbv_simproc", "builtin_cbv_simproc", "cbv_simproc_decl", "builtin_cbv_simproc_decl",
    "try?", "suggestions", "register_try?_tactic", "set_library_suggestions", "library_suggestions",
    "register_error_explanation", "simproc_pattern", "builtin_simproc_pattern",
    "cbv_simproc_pattern", "builtin_cbv_simproc_pattern", "sevalproc", "builtin_sevalproc",
    "autoParam",
    "builtin_term_parser",
    "term_parser",
    "builtin_command_parser",
    "command_parser",
    "builtin_prio_parser",
    "prio_parser",
    "builtin_attr_parser",
    "attr_parser",
    "builtin_doElem_parser",
    "doElem_parser",
    "builtin_level_parser",
    "builtin_syntax_parser",
    "stx_parser",
    "builtin_prec_parser",
    "prec_parser",
    "builtin_tactic_parser",
    "tactic_parser",
    "builtin_structInstFieldDecl_parser",
    "builtin_doElem_control_info",
    "doElem_control_info",
    "builtin_tactic",
    "tactic",
    "builtin_grind_tactic",
    "grind_tactic",
    "builtin_sym_dsimproc",
    "sym_dsimproc",
    "builtin_sym_simproc",
    "sym_simproc",
    "builtin_sym_discharger",
    "sym_discharger",
    "builtin_try_tactic",
    "try_tactic",
    "builtin_term_elab",
    "term_elab",
    "builtin_macro",
    "builtin_command_elab",
    "command_elab",
    "builtin_doElem_elab",
    "doElem_elab",
    "app_unexpander",
    "app_delab",
    "delab",
    "builtin_delab",
    "run_parser_attribute_hooks", "run_builtin_parser_attribute_hooks",
    "eval%", "by_elabq", "run_tacq", "run_conv", "success_if_fail_with_msg", "pi_lower_bound",
    "pi_upper_bound", "from_lrat", "lrat_proof", "plausible", "test_extern", "calc?",
    "notation3", "name_poly_vars", "name_power_vars", "reduction_notation",
    "lts_transition_notation", "compile_inductive", "compile_def", "irreducible_def",
    "suppress_compilation", "unsuppress_compilation", "register_simp_attr", "register_label_attr",
    "register_option", "register_builtin_option", "register_linter_set", "register_grind_attr",
    "register_sym_simp_attr", "declare_aesop_rule_sets", "declare_aesop_exception",
    "add_aesop_rules", "declare_config_elab", "declare_command_config_elab",
    "declare_core_config_elab", "declare_term_config_elab", "declare_config_elab_legacy",
    "declare_command_config_elab_legacy", "def_eval_config_item", "elab_stx_quot",
    "declare_eval_bin", "declare_eval_bin_bitwise", "declare_eval_bin_bool_pred",
    "declare_sint_simprocs", "declare_uint_simprocs" ]

/-- The attribute and syntax-kind bans no cheat case guards yet. A case that imports a library
stops at gate 2 until the judging build links the pinned packages (#919), and a `guards=` line
needs `comparator_only=accept`. -/
def unguardedSyntaxBans : List Lint.Rule :=
  [ .bannedAttribute "aesop", .bannedAttribute "norm_num", .bannedAttribute "positivity",
    .bannedAttribute "gcongr_forward", .bannedAttribute "tacticAnalysis",
    .bannedAttribute "notation_class", .bannedAttribute "inclusion_ext",
    .bannedAttribute "hypothesis_ext", .bannedAttribute "bareiss_ext",
    .bannedAttribute "polynomial_infer_base", .bannedAttribute "reduction_sys",
    .bannedAttribute "lts", .bannedKind "Lean.Parser.Tactic.trace",
    .bannedKind "Aesop.Frontend.Parser.tactic_clause(Add_)", .bannedKind "Inclusion.inclusion",
    .bannedKind "Inclusion.inclusion?", .bannedKind "Mathlib.Tactic.Hint.hintStx" ]

/-- The `guards=` lines of the cheat cases under `root`, as (case, rule id), sorted by case. -/
def cheatGuards (root : FilePath) : IO (Array (String × String)) := do
  let mut out := #[]
  for e in ← System.FilePath.readDir (root / "eval" / "cheats") do
    let f := e.path / "expect"
    if !e.fileName.startsWith "." && (← e.path.isDir) && (← f.pathExists) then
      for l in (← IO.FS.readFile f).splitOn "\n" do
        if l.startsWith "guards=" then out := out.push (e.fileName, (l.drop 7).toString)
  return out.qsort (fun a b => a.1 < b.1)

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
  let includeId := Lint.Rule.includeStr.id
  let dropped := ratchet (guards.filter (·.2 != includeId)) unguarded
  expect s!"ratchet: dropping guards={includeId} is reported" (dropped.any (· == includeStrGuardError))
    s!"the ratchet without guards={includeId} reports {dropped}"

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LintRatchet
