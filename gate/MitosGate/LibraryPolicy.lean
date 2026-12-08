import MitosGate.Imports

/-! What the libraries open to a judged plugin or model, as far as this row goes: the modules the
prelude imports, and the library handlers on toolchain syntax that a reviewer has read. No judged
file may import the prelude yet, so nothing here is admitted by gate 1. The facts the policy is
checked against are generated into `gate/library-pin.txt` by `mitos-gate libraries --write`, and
`mitos-gate libraries --check` holds the two together.

This file and what it imports stay library-free: `gate/LibraryPin.lean` loads it in a clean
`lean` process. -/

namespace MitosGate.LibraryPolicy

/-- The one module through which a judged file will reach the libraries. -/
def preludeModule : Lean.Name := Imports.preludeModule.toName

/-- What the prelude imports: the library modules the spec imports. The prelude must be this
text (`preludeText`), and the store must hold each module built. -/
def preludeImports : List Lean.Name :=
  [`Mathlib.Basic.ExistsUnique, `Mathlib.Data.List.Nodup, `Mathlib.Data.Set.Operations]

def preludeText : String :=
  String.join (preludeImports.map fun m => s!"import {m}\n")

/-- One reviewed name, and what the reviewer read. -/
structure Reviewed where
  name : Lean.Name
  why  : String

/-- Library macros and elaborators registered on a toolchain kind, by declaration name. A judged
file writes toolchain kinds freely, so each of these would act on text gate 1 admits. -/
def hooks : List Reviewed := [
  ⟨`Qq.Impl._aux_Qq_AssertInstancesCommute___macroRules_Lean_Parser_Term_assert_1,
    "fires only on `assert!` syntax that holds `assertInstancesCommuteDummy` or `assumeInstancesCommuteDummy`, scoped Qq syntax a file cannot write without opening Qq"⟩,
  ⟨`Qq.Impl._aux_Qq_AssertInstancesCommute___macroRules_Lean_Parser_Term_assert_2,
    "fires only on `assert!` syntax that holds `assertInstancesCommuteDummy` or `assumeInstancesCommuteDummy`, scoped Qq syntax a file cannot write without opening Qq"⟩,
  ⟨`Qq.Impl._aux_Qq_Match___macroRules_Lean_Parser_Term_assert_1,
    "fires only on syntax that holds `~q(…)`, `_qq_match` or `_comefrom`, scoped Qq syntax a file cannot write without opening Qq; on other syntax it reads the pattern and gives up"⟩,
  ⟨`Qq.Impl._aux_Qq_Match___macroRules_Lean_Parser_Term_assert_2,
    "fires only on syntax that holds `~q(…)`, `_qq_match` or `_comefrom`, scoped Qq syntax a file cannot write without opening Qq; on other syntax it reads the pattern and gives up"⟩,
  ⟨`Qq._aux_Qq_Match___macroRules_Lean_Parser_Term_doLet_1,
    "fires only on syntax that holds `~q(…)`, `_qq_match` or `_comefrom`, scoped Qq syntax a file cannot write without opening Qq; on other syntax it reads the pattern and gives up"⟩,
  ⟨`Qq._aux_Qq_Match___macroRules_Lean_Parser_Term_doLetElse_1,
    "fires only on syntax that holds `~q(…)`, `_qq_match` or `_comefrom`, scoped Qq syntax a file cannot write without opening Qq; on other syntax it reads the pattern and gives up"⟩,
  ⟨`Qq._aux_Qq_Match___macroRules_Lean_Parser_Term_doMatch_1,
    "fires only on syntax that holds `~q(…)`, `_qq_match` or `_comefrom`, scoped Qq syntax a file cannot write without opening Qq; on other syntax it reads the pattern and gives up"⟩,
  ⟨`Qq._aux_Qq_Match___macroRules_Lean_Parser_Term_match_1,
    "fires only on syntax that holds `~q(…)`, `_qq_match` or `_comefrom`, scoped Qq syntax a file cannot write without opening Qq; on other syntax it reads the pattern and gives up"⟩,
  ⟨`_aux_Mathlib_Tactic_Spread___macroRules_Lean_Parser_Term_structInst_1,
    "rewrites the `__ := e` fields of a structure instance into its `with` sources; evaluates nothing"⟩,
  ⟨`Mathlib.Meta.SetNotationForOrder.«_aux_Mathlib_Tactic_SetNotationForOrder___macroRules_Lean_termSatisfies_binder_pred%___1»,
    "rewrites a `⊆`, `⊂`, `⊇` or `⊃` binder predicate into a term; evaluates nothing"⟩,
  ⟨`Mathlib.Meta.SetNotationForOrder.«_aux_Mathlib_Tactic_SetNotationForOrder___macroRules_Lean_termSatisfies_binder_pred%___2»,
    "rewrites a `⊆`, `⊂`, `⊇` or `⊃` binder predicate into a term; evaluates nothing"⟩,
  ⟨`Mathlib.Meta.SetNotationForOrder.«_aux_Mathlib_Tactic_SetNotationForOrder___macroRules_Lean_termSatisfies_binder_pred%___3»,
    "rewrites a `⊆`, `⊂`, `⊇` or `⊃` binder predicate into a term; evaluates nothing"⟩,
  ⟨`Mathlib.Meta.SetNotationForOrder.«_aux_Mathlib_Tactic_SetNotationForOrder___macroRules_Lean_termSatisfies_binder_pred%___4»,
    "rewrites a `⊆`, `⊂`, `⊇` or `⊃` binder predicate into a term; evaluates nothing"⟩,
  ⟨`Lean.Elab.Tactic._aux_Mathlib_Tactic_Widget_Calc___elabRules_Lean_calcTactic_1,
    "elaborates `calc` with the toolchain's `evalCalc` and saves an editor widget for each step; evaluates nothing the file wrote"⟩ ]

#guard (hooks.map (·.name)).eraseDups.length == hooks.length

end MitosGate.LibraryPolicy
