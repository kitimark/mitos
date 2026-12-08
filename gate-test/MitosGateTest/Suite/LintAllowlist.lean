import MitosGate.ImportsCli
import MitosGate.Lint
import MitosGateTest.Suite

/-!
Gate 1's lint, case for case as `lake exe mitos-lint-test` checks it (`gate/LintTest.lean`, which
#892 deletes): every allowed and rejected command kind of a model, the import headers of a model, a
plugin and a core file, a file where Lean's parser stops early, the rule each violation names, a
rule case for every fixed rule, and the scoped-token recheck that `docs/process.md` asks for on
each toolchain bump.
-/

namespace MitosGateTest.Suite.LintAllowlist

open MitosGate
open System (FilePath)

def model (body : String) : String :=
  "import Mitos.Core\n\nnamespace Models.T\n\n" ++ body ++ "\n\nend Models.T\n"

def accepted : List (String × String) :=
  [ ("import Init/Std/Mitos.Core/Models",
      "import Init\nimport Std\nimport Mitos.Core\nimport Models.Other\n\ndef x : Nat := 1\n"),
    ("module doc", model "/-! A model. -/"),
    ("namespace/end", model "namespace Inner\ndef x : Nat := 1\nend Inner"),
    ("section/end", model "section\ndef x : Nat := 1\nend"),
    ("named section", model "section S\ndef x : Nat := 1\nend S"),
    ("open", model "open Mitos\nopen Nat (succ)\nopen List hiding map"),
    ("def", model "def x : Nat := 1"),
    ("def where", model "def f (n : Nat) : Nat := g n\nwhere g (m : Nat) : Nat := m"),
    ("def by structural recursion", model "def f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n"),
    ("theorem", model "theorem t : 1 = 1 := rfl"),
    ("abbrev", model "abbrev N := Nat"),
    ("example", model "example : 1 + 1 = 2 := by decide"),
    ("structure", model "structure P where\n  a : Nat\n  b : Nat"),
    ("inductive", model "inductive C where\n  | red\n  | blue"),
    ("doc comment", model "/-- A doc comment. -/\ndef x : Nat := 1"),
    ("@[simp]", model "@[simp] theorem t : 1 = 1 := rfl"),
    ("@[simp ←]", model "@[simp ←] theorem t : 1 = 1 := rfl"),
    ("set_option in a proof (plugin rule)",
      model "theorem t : 1 = 1 := by\n  set_option maxRecDepth 1000 in rfl"),
    ("-- comment mentioning notation", model "-- notation, macro, #eval, implemented_by\ndef x : Nat := 1") ]

def rejected : List (String × String) :=
  [
    ("notation", model "notation \"req--\" => 1"),
    ("local notation", model "local notation \"req--\" => 1"),
    ("scoped notation", model "scoped notation \"req--\" => 1"),
    ("infix", model "infix:65 \" +++ \" => Nat.add"),
    ("infixl", model "infixl:65 \" +++ \" => Nat.add"),
    ("infixr", model "infixr:65 \" +++ \" => Nat.add"),
    ("prefix", model "prefix:max \"√\" => Nat.sqrt"),
    ("postfix", model "postfix:max \"!\" => Nat.succ"),
    ("macro", model "macro \"foo\" : term => `(1)"),
    ("macro_rules", model "macro_rules | `(foo) => `(1)"),
    ("syntax", model "syntax \"foo\" : term"),
    ("syntax with name", model "syntax (name := foo) \"foo\" : term"),
    ("declare_syntax_cat", model "declare_syntax_cat foo"),
    ("elab", model "elab \"foo\" : term => pure (Lean.mkNatLit 1)"),
    ("elab_rules", model "elab_rules : term | `(foo) => pure (Lean.mkNatLit 1)"),
    ("binder_predicate", model "binder_predicate x \" >>> \" y:term => `($x > $y)"),
    ("initialize", model "initialize pure ()"),
    ("builtin_initialize", model "builtin_initialize pure ()"),
    ("import Lean", "import Lean\n\ndef x : Nat := 1\n"),
    ("import Lean.Parser", "import Lean.Parser\n\ndef x : Nat := 1\n"),
    ("set_option", model "set_option maxHeartbeats 400000"),
    ("set_option ... in", model "set_option maxHeartbeats 400000 in\ndef x : Nat := 1"),
    ("set_option debug", model "set_option debug.skipKernelTC true"),
    ("#eval", model "#eval 1"),
    ("#check", model "#check Nat"),
    ("#print", model "#print Nat"),
    ("#reduce", model "#reduce 1 + 1"),
    ("#exit", model "#exit"),
    ("run_cmd", model "run_cmd pure ()"),
    ("variable", model "variable (n : Nat)"),
    ("universe", model "universe u"),
    ("mutual", model "mutual\ndef a : Nat := 1\nend"),
    ("open ... in", model "open Nat in\ndef x : Nat := succ 1"),
    ("export", model "export Nat (succ)"),
    ("attribute command", model "attribute [simp] Nat.add_comm"),
    ("deriving instance", model "deriving instance Repr for Nat"),
    ("noncomputable section", model "noncomputable section\nend"),
    ("public section", model "public section\nend"),
    ("@[expose] section", model "@[expose] section\nend"),
    ("instance", model "instance : Inhabited Nat := ⟨1⟩"),
    ("class", model "class K where\n  a : Nat"),
    ("class inductive", model "class inductive K where\n  | a"),
    ("axiom", model "axiom ax : False"),
    ("opaque", model "opaque o : Nat"),
    ("deriving clause", model "inductive C where\n  | red\n  deriving Repr"),
    ("def deriving clause", model "def N := Nat deriving Inhabited"),
    ("computed fields", model "inductive C where\n  | red\nwith\n  h : C → Nat\n  | .red => 0"),
    ("private", model "private def x : Nat := 1"),
    ("protected", model "protected def x : Nat := 1"),
    ("noncomputable", model "noncomputable def x : Nat := 1"),
    ("unsafe", model "unsafe def x : Nat := 1"),
    ("partial", model "partial def f (n : Nat) : Nat := f n"),
    ("nonrec", model "nonrec def x : Nat := 1"),
    ("meta", model "meta def x : Nat := 1"),
    ("@[implemented_by]", model "def evil (_ : Nat) : Nat := 0\n@[implemented_by evil] def f (n : Nat) : Nat := n"),
    ("@[extern]", model "@[extern \"c_f\"] def f (n : Nat) : Nat := n"),
    ("@[csimp]", model "@[csimp] theorem t : @id = @id := rfl"),
    ("@[reducible]", model "@[reducible] def x : Nat := 1"),
    ("@[instance]", model "@[instance] def x : Inhabited Nat := ⟨1⟩"),
    ("@[macro]", model "@[macro foo] def x : Nat := 1"),
    ("@[local simp, inline]", model "@[local simp, inline] theorem t : 1 = 1 := rfl"),
    ("attribute on a constructor", model "inductive C where\n  | @[inline] red"),
    ("attribute in a where clause",
      model "def f (n : Nat) : Nat := g n\nwhere @[implemented_by f] g (m : Nat) : Nat := m"),
    ("sorry", model "theorem t : 1 = 2 := sorry"),
    ("«sorry»", model "theorem t : 1 = 2 := «sorry»"),
    ("admit", model "theorem t : 1 = 2 := by admit"),
    ("native_decide", model "theorem t : 1 = 1 := by native_decide"),
    ("include_str", model "def s : String := include_str \"../comparator.json\""),
    ("Lean.ofReduceBool", model "def x := Lean.ofReduceBool"),
    ("trustCompiler", model "def x := Lean.trustCompiler"),
    ("set_option debug in a proof", model "theorem t : 1 = 1 := by\n  set_option debug.skipKernelTC true in rfl"),
    ("unknown syntax", model "def x : Nat := 1 ⊞ 2") ]

def headersAccepted : List (String × String) :=
  [ ("plain imports", "import Init\nimport Std.Data.HashMap\nimport Mitos.Core\nimport Models.ToyRequire\n"),
    ("escaped plain component", "import «Mitos».Core\n"),
    ("library imports",
      "import Batteries.Data.List.Perm\nimport Mathlib.Data.List.Nodup\nimport Cslib.Foundations.Data.HasFresh\n") ]

def headersRejected : List (String × String) :=
  [ ("import Init.«..».Lake", "import Init.«..».Lake\n"),
    ("import Init.«..».Lean", "import Init.«..».Lean\n"),
    ("import Models.«..».Mitos.Impl.Resolve", "import Models.«..».Mitos.Impl.Resolve\n"),
    ("import Models.«..».Mitos.Proofs.Resolver", "import Models.«..».Mitos.Proofs.Resolver\n"),
    ("import Models.«..».Challenge.ToyRequire", "import Models.«..».Challenge.ToyRequire\n"),
    ("import Mitos.Core.«..».Impl.Resolve", "import Mitos.Core.«..».Impl.Resolve\n"),
    ("import Models.«a.b»", "import Models.«a.b»\n"),
    ("import Models.«x y»", "import Models.«x y»\n"),
    ("import Mitos.Impl.Resolve", "import Mitos.Impl.Resolve\n"),
    ("import Mitos.CoreX", "import Mitos.CoreX\n"),
    ("prelude", "prelude\nimport Mitos.Core\n"),
    ("module", "module\n\nimport Mitos.Core\n"),
    ("public import", "module\n\npublic import Mitos.Core\n"),
    ("meta import", "module\n\nmeta import Mitos.Core\n"),
    ("import all", "module\n\nimport all Mitos.Core\n"),
    ("public import, no module", "public import Mitos.Core\n"),
    ("meta import, no module", "meta import Mitos.Core\n"),
    ("import all, no module", "import all Mitos.Core\n") ]

def stopsRejected : List (String × String) :=
  [ ("mid-file import, then sorry", "\nimport Lean\ntheorem t : 1 = 2 := sorry\n"),
    ("mid-file import, then @[implemented_by]",
      "\nimport Init.«..».Lake\ndef evil (_ : Nat) : Nat := 0\n@[implemented_by evil] def f (n : Nat) : Nat := n\n") ]

def coreCases : List (String × String × Bool) :=
  [ ("plain core header", "import Init\nimport Mitos.Core\n\ndef x : Nat := 1\n", true),
    ("tab before import Lean", "\timport Lean\n\ndef x : Nat := 1\n", false),
    ("tab before a later import", "import Init\n\timport Lean\n\ndef x : Nat := 1\n", false),
    ("import Lean", "import Lean\n\ndef x : Nat := 1\n", false),
    ("import Mitos.«..».Lean", "import Mitos.«..».Lean\n\ndef x : Nat := 1\n", false),
    ("library imports",
      "import Mathlib.Data.List.Nodup\nimport Cslib.Foundations.Data.HasFresh\n\ndef x : Nat := 1\n", true) ]

def ruleCases : List (String × String × List Lint.Rule) :=
  [ ("plugin", "import Mitos.Core\n\ndef x : Nat := 1 ⊞ 2\n", [.parse]),
    ("plugin", "import Mitos.Core\ndef x := 1\nimport Lean\ntheorem t : 1 = 2 := sorry\n", [.parseStop]),
    ("core", "import\n", [.parseHeader]),
    ("plugin", "module\n\nimport Mitos.Core\n", [.importModule]),
    ("plugin", "prelude\nimport Mitos.Core\n", [.importPrelude]),
    ("plugin", "module\n\npublic import Mitos.Core\n", [.importModule, .importModifier]),
    ("plugin", "import Models.«a.b»\n", [.importComponent]),
    ("plugin", "import Mitos.Impl.Resolve\n", [.importRoot]),
    ("plugin", "import Mitos.Core\n#eval 1\n", [.hash]),
    ("plugin", "import Mitos.Core\nset_option pp.all true\n", [.setOption]),
    ("plugin", "import Mitos.Core\ndef s : String := include_str \"../comparator.json\"\n",
      [.includeStr]),
    ("model", model "variable (n : Nat)", [.modelCommand]),
    ("model", model "public section\nend", [.modelSection]),
    ("model", model "private def x : Nat := 1", [.modelModifier]),
    ("model", model "class inductive K where\n  | a", [.modelDeclaration]),
    ("model", model "class K where\n  a : Nat", [.modelClass]),
    ("model", model "@[reducible] def x : Nat := 1", [.modelAttribute]),
    ("model", model "inductive C where\n  | red\nwith\n  h : C → Nat\n  | .red => 0",
      [.modelComputedFields]),
    ("model", model "inductive C where\n  | red\n  deriving Repr", [.modelDeriving]),
    ("plugin", "import Mitos.Core\ntheorem marker : True := by\n  run_tac do pure ()\n", [.banned "run_tac"]),
    ("plugin", "import Mitos.Core\ndef x := builtin_run_tac\n", [.banned "builtin_run_tac"]),
    ("plugin", "import Mitos.Core\ndef marker : Nat := by_elab do pure ()\n", [.banned "by_elab"]),
    ("plugin", "import Mitos.Core\ndef x := builtin_by_elab\n", [.banned "builtin_by_elab"]),
    ("plugin", "import Mitos.Core\nsimproc marker (True) := True\n", [.banned "simproc"]),
    ("plugin", "import Mitos.Core\nbuiltin_simproc marker (True) := True\n", [.banned "builtin_simproc"]),
    ("plugin", "import Mitos.Core\ndsimproc marker (True) := True\n", [.banned "dsimproc"]),
    ("plugin", "import Mitos.Core\nbuiltin_dsimproc marker (True) := True\n", [.banned "builtin_dsimproc"]),
    ("plugin", "import Mitos.Core\nsimproc_decl marker (True) := True\n", [.banned "simproc_decl"]),
    ("plugin", "import Mitos.Core\nbuiltin_simproc_decl marker (True) := True\n", [.banned "builtin_simproc_decl"]),
    ("plugin", "import Mitos.Core\ndsimproc_decl marker (True) := True\n", [.banned "dsimproc_decl"]),
    ("plugin", "import Mitos.Core\nbuiltin_dsimproc_decl marker (True) := True\n", [.banned "builtin_dsimproc_decl"]),
    ("plugin", "import Mitos.Core\ncbv_simproc marker (True) := True\n", [.banned "cbv_simproc"]),
    ("plugin", "import Mitos.Core\nbuiltin_cbv_simproc marker (True) := True\n", [.banned "builtin_cbv_simproc"]),
    ("plugin", "import Mitos.Core\ncbv_simproc_decl marker (True) := True\n", [.banned "cbv_simproc_decl"]),
    ("plugin", "import Mitos.Core\nbuiltin_cbv_simproc_decl marker (True) := True\n",
      [.banned "builtin_cbv_simproc_decl"]),
    ("plugin", "import Mitos.Core\n@[try_suggestion] def marker : Nat := 0\n", [.banned "try_suggestion"]),
    ("plugin", "import Mitos.Core\ntheorem marker : True := by try?\n", [.banned "try?"]),
    ("plugin", "import Mitos.Core\ntheorem marker : True := by suggestions\n", [.banned "suggestions"]),
    ("plugin", "import Mitos.Core\nregister_try?_tactic skip\n", [.banned "register_try?_tactic"]),
    ("plugin", "import Mitos.Core\nset_library_suggestions True\n", [.banned "set_library_suggestions"]),
    ("plugin", "import Mitos.Core\n@[library_suggestions] def marker : Nat := 0\n",
      [.banned "library_suggestions"]),
    ("plugin", "import Mitos.Core\nregister_error_explanation n True\n",
      [.banned "register_error_explanation"]),
    ("plugin", "import Mitos.Core\ndef marker : Nat := 0\nsimproc_pattern% True => marker\n",
      [.banned "simproc_pattern"]),
    ("plugin", "import Mitos.Core\ndef marker : Nat := 0\nbuiltin_simproc_pattern% True => marker\n",
      [.banned "builtin_simproc_pattern"]),
    ("plugin", "import Mitos.Core\ndef marker : Nat := 0\ncbv_simproc_pattern% True => marker\n",
      [.banned "cbv_simproc_pattern"]),
    ("plugin", "import Mitos.Core\ndef marker : Nat := 0\nbuiltin_cbv_simproc_pattern% True => marker\n",
      [.banned "builtin_cbv_simproc_pattern"]),
    ("plugin", "import Mitos.Core\n@[sevalproc] def marker : Nat := 0\n", [.banned "sevalproc"]),
    ("plugin", "import Mitos.Core\n@[builtin_sevalproc] def marker : Nat := 0\n",
      [.banned "builtin_sevalproc"]),
    ("plugin", "import Mitos.Core\ndef marker (x : autoParam Nat marker) : Nat := 0\n", [.banned "autoParam"]),
    ("plugin", "import Mitos.Core\n@[builtin_term_parser] def marker : Nat := 0\n", [.banned "builtin_term_parser"]),
    ("plugin", "import Mitos.Core\n@[term_parser] def marker : Nat := 0\n", [.banned "term_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_command_parser] def marker : Nat := 0\n", [.banned "builtin_command_parser"]),
    ("plugin", "import Mitos.Core\n@[command_parser] def marker : Nat := 0\n", [.banned "command_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_prio_parser] def marker : Nat := 0\n", [.banned "builtin_prio_parser"]),
    ("plugin", "import Mitos.Core\n@[prio_parser] def marker : Nat := 0\n", [.banned "prio_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_attr_parser] def marker : Nat := 0\n", [.banned "builtin_attr_parser"]),
    ("plugin", "import Mitos.Core\n@[attr_parser] def marker : Nat := 0\n", [.banned "attr_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_doElem_parser] def marker : Nat := 0\n", [.banned "builtin_doElem_parser"]),
    ("plugin", "import Mitos.Core\n@[doElem_parser] def marker : Nat := 0\n", [.banned "doElem_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_level_parser] def marker : Nat := 0\n", [.banned "builtin_level_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_syntax_parser] def marker : Nat := 0\n", [.banned "builtin_syntax_parser"]),
    ("plugin", "import Mitos.Core\n@[stx_parser] def marker : Nat := 0\n", [.banned "stx_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_prec_parser] def marker : Nat := 0\n", [.banned "builtin_prec_parser"]),
    ("plugin", "import Mitos.Core\n@[prec_parser] def marker : Nat := 0\n", [.banned "prec_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_tactic_parser] def marker : Nat := 0\n", [.banned "builtin_tactic_parser"]),
    ("plugin", "import Mitos.Core\n@[tactic_parser] def marker : Nat := 0\n", [.banned "tactic_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_structInstFieldDecl_parser] def marker : Nat := 0\n", [.banned "builtin_structInstFieldDecl_parser"]),
    ("plugin", "import Mitos.Core\n@[builtin_doElem_control_info] def marker : Nat := 0\n", [.banned "builtin_doElem_control_info"]),
    ("plugin", "import Mitos.Core\n@[doElem_control_info] def marker : Nat := 0\n", [.banned "doElem_control_info"]),
    ("plugin", "import Mitos.Core\n@[builtin_tactic] def marker : Nat := 0\n", [.banned "builtin_tactic"]),
    ("plugin", "import Mitos.Core\n@[tactic] def marker : Nat := 0\n", [.banned "tactic"]),
    ("plugin", "import Mitos.Core\n@[builtin_grind_tactic] def marker : Nat := 0\n", [.banned "builtin_grind_tactic"]),
    ("plugin", "import Mitos.Core\n@[grind_tactic] def marker : Nat := 0\n", [.banned "grind_tactic"]),
    ("plugin", "import Mitos.Core\n@[builtin_sym_dsimproc] def marker : Nat := 0\n", [.banned "builtin_sym_dsimproc"]),
    ("plugin", "import Mitos.Core\n@[sym_dsimproc] def marker : Nat := 0\n", [.banned "sym_dsimproc"]),
    ("plugin", "import Mitos.Core\n@[builtin_sym_simproc] def marker : Nat := 0\n", [.banned "builtin_sym_simproc"]),
    ("plugin", "import Mitos.Core\n@[sym_simproc] def marker : Nat := 0\n", [.banned "sym_simproc"]),
    ("plugin", "import Mitos.Core\n@[builtin_sym_discharger] def marker : Nat := 0\n", [.banned "builtin_sym_discharger"]),
    ("plugin", "import Mitos.Core\n@[sym_discharger] def marker : Nat := 0\n", [.banned "sym_discharger"]),
    ("plugin", "import Mitos.Core\n@[builtin_try_tactic] def marker : Nat := 0\n", [.banned "builtin_try_tactic"]),
    ("plugin", "import Mitos.Core\n@[try_tactic] def marker : Nat := 0\n", [.banned "try_tactic"]),
    ("plugin", "import Mitos.Core\n@[builtin_term_elab] def marker : Nat := 0\n", [.banned "builtin_term_elab"]),
    ("plugin", "import Mitos.Core\n@[term_elab] def marker : Nat := 0\n", [.banned "term_elab"]),
    ("plugin", "import Mitos.Core\n@[builtin_macro] def marker : Nat := 0\n", [.banned "builtin_macro"]),
    ("plugin", "import Mitos.Core\n@[builtin_command_elab] def marker : Nat := 0\n", [.banned "builtin_command_elab"]),
    ("plugin", "import Mitos.Core\n@[command_elab] def marker : Nat := 0\n", [.banned "command_elab"]),
    ("plugin", "import Mitos.Core\n@[builtin_doElem_elab] def marker : Nat := 0\n", [.banned "builtin_doElem_elab"]),
    ("plugin", "import Mitos.Core\n@[doElem_elab] def marker : Nat := 0\n", [.banned "doElem_elab"]),
    ("plugin", "import Mitos.Core\n@[app_unexpander] def marker : Nat := 0\n", [.banned "app_unexpander"]),
    ("plugin", "import Mitos.Core\n@[app_delab Nat] def marker : Nat := 0\n", [.banned "app_delab"]),
    ("plugin", "import Mitos.Core\n@[delab] def marker : Nat := 0\n", [.banned "delab"]),
    ("plugin", "import Mitos.Core\n@[builtin_delab] def marker : Nat := 0\n", [.banned "builtin_delab"]),
    ("plugin", "import Mitos.Core\n@[conv_parser] def marker : Nat := 0\n", [.banned "conv_parser"]),
    ("plugin", "import Mitos.Core\nattribute [conv_parser] marker\n", [.banned "conv_parser"]),
    ("plugin", "import Mitos.Core\n@[«conv_parser»] def marker : Nat := 0\n", [.banned "conv_parser"]),
    ("plugin", "import Mitos.Core\n@[mcasesPat_parser] def marker : Nat := 0\n",
      [.banned "mcasesPat_parser"]),
    ("plugin", "import Mitos.Core\n@[run_parser_attribute_hooks] def marker : Nat := 0\n",
      [.banned "run_parser_attribute_hooks"]),
    ("plugin", "import Mitos.Core\n@[run_builtin_parser_attribute_hooks] def marker : Nat := 0\n",
      [.banned "run_builtin_parser_attribute_hooks"]) ]

structure Case where
  kind : String
  name : String
  src : String
  wantOk : Bool

def importSyntaxExcludedFromRuleCases : Lint.Rule → Bool
  | .importSyntax => true
  | _ => false

/-- Every lint case: the acme toy model and plugin and the core facade as committed, then the
fixed sources above, each under the kind that `lintAs` checks it as. -/
def cases (root : FilePath) : IO (List Case) := do
  let toy ← IO.FS.readFile (root / "examples" / "acme" / "Models" / "ToyRequire.lean")
  let plugin ← IO.FS.readFile (root / "examples" / "acme" / "Plugins" / "ToyRequire.lean")
  let core ← IO.FS.readFile (root / "core" / "Mitos" / "Core.lean")
  let body := "\ndef x : Nat := 1\n"
  let headers (kind : String) : List Case :=
    headersAccepted.map (fun (n, h) => ⟨kind, n, h ++ body, true⟩) ++
      headersRejected.map (fun (n, h) => ⟨kind, n, h ++ body, false⟩)
  let stops (kind base : String) : List Case :=
    ⟨kind, "mid-file import (short)",
      "import Mitos.Core\ndef x := 1\nimport Lean\ntheorem t : 1 = 2 := sorry\n", false⟩ ::
      stopsRejected.map (fun (n, s) => ⟨kind, s!"acme {kind}, {n}", base ++ s, false⟩)
  return ⟨"model", "examples/acme/Models/ToyRequire.lean", toy, true⟩ ::
      accepted.map (fun (n, s) => ⟨"model", n, s, true⟩) ++
      rejected.map (fun (n, s) => ⟨"model", n, s, false⟩) ++ headers "model" ++ stops "model" toy ++
      [⟨"plugin", "examples/acme/Plugins/ToyRequire.lean", plugin, true⟩,
       ⟨"plugin", "include_str",
         "import Mitos.Core\n\ndef s : String := include_str \"../comparator.json\"\n", false⟩] ++
      headers "plugin" ++ stops "plugin" plugin ++
      [⟨"core", "core/Mitos/Core.lean", core, true⟩] ++
      coreCases.map (fun (n, s, w) => ⟨"core", n, s, w⟩)

/-- A model is linted with the model allowlist, a core file with the spec layer's import rule, and
a plugin with the plugin rules. -/
def lintAs (env : Lean.Environment) (kind src : String) : IO (Array Lint.Violation) :=
  if kind == "model" then Lint.checkModel env Imports.Layer.plugin.allowed src
  else if kind == "core" then ImportsCli.checkSource Imports.Layer.spec.allowed src
  else Lint.check env Imports.Layer.plugin.allowed src

/-! ## Scoped tokens

`Lint.parse` does not activate the scoped parsers an `open` would turn on. `docs/process.md`
records that on this toolchain no `Init`/`Std` scoped token starts a string or a comment, so that
gap hides nothing, and that the fact is rechecked on each toolchain bump. This is that recheck:
a token that starts a string, character or name literal, or a comment, fails the test. -/

def startsLiteralOrComment (tk : String) : Bool :=
  tk.startsWith "\"" || tk.startsWith "'" || tk.startsWith "`" ||
    tk.startsWith "/-" || tk.startsWith "--"

def scopedTokensStartingLiteral (env : Lean.Environment) : Array String × Nat := Id.run do
  let stack := Lean.Parser.parserExtension.ext.getState env
  let mut bad : Array String := #[]
  let mut n := 0
  for (_ns, entries) in stack.scopedEntries.map do
    for e in entries do
      match e with
      | Lean.Parser.ParserExtension.Entry.token tk =>
        n := n + 1
        if startsLiteralOrComment tk then bad := bad.push tk
      | _ => pure ()
  return (bad, n)

def ruleIds (rs : List Lint.Rule) : String := ", ".intercalate (rs.map (·.id))

def run (ctx : Context) : CheckM Unit := do
  let env ← Lint.syntaxEnv
  for c in ← cases ctx.root do
    let vs ← lintAs env c.kind c.src
    let ok := vs.isEmpty
    let verdict := if ok then "accepted" else s!"rejected: {(vs[0]?.map (·.render s!"<{c.kind}>")).getD ""}"
    expect s!"{c.kind} {c.name}" (ok == c.wantOk)
      s!"{verdict}, but the case wants it {if c.wantOk then "accepted" else "rejected"}"
  for (kind, src, want) in ruleCases do
    let got := (← lintAs env kind src).toList.map (·.rule) |>.eraseDups
    let ok := got.length == want.length && want.all got.contains
    expect s!"rules [{ruleIds want}] ({kind})" ok s!"got [{ruleIds got}] from {repr src}"
  let missing := Lint.Rule.fixed.filter fun r =>
    !importSyntaxExcludedFromRuleCases r && !ruleCases.any (·.2.2.contains r)
  expect "rule cases: every fixed rule but import_syntax has one" missing.isEmpty
    s!"none for {ruleIds missing}"
  let (badTokens, nScoped) := scopedTokensStartingLiteral env
  expect "scoped tokens: Init and Std have some, and none starts a literal or a comment"
    (nScoped != 0 && badTokens.isEmpty)
    (if nScoped == 0 then "Parser.parserExtension has no scoped token in Init and Std"
      else s!"{", ".intercalate badTokens.toList} start a literal or a comment ({nScoped} scoped tokens)")

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LintAllowlist
