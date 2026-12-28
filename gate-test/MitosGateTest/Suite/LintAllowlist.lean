module

public import MitosGate.Accept
public import MitosGate.ImportsCli
public import MitosGate.Lint
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Gate 1's lint: every allowed and rejected command kind of a model, what a plugin may write and
what stays rejected around it, the import headers of a model, a plugin and a core file, a file
where Lean's parser stops early, library syntax a judged file may and may not write, the rule each
violation names, a rule case for every fixed rule and every ban of a library form, the
scoped-token recheck on each toolchain bump, and the parser state gate 1 builds for a file against
a fresh import's at the level Lean loads for a `module`.
-/

namespace MitosGateTest.Suite.LintAllowlist

open MitosGate
open System (FilePath)

def model (body : String) : String :=
  "module\n\nimport Mitos.Core\n\nnamespace Models.T\n\n" ++ body ++ "\n\nend Models.T\n"

def accepted : List (String × String) :=
  [ ("import Init/Std/Mitos.Core/Models",
      "module\n\nimport Init\nimport Std\nimport Mitos.Core\nimport Models.Other\n\ndef x : Nat := 1\n"),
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
    ("@[local simp]", model "@[local simp] theorem t : 1 = 1 := rfl"),
    ("instance", model "instance : Inhabited Nat := ⟨1⟩"),
    ("local instance", model "local instance : Inhabited Nat := ⟨1⟩"),
    ("noncomputable instance", model "noncomputable instance : Inhabited Nat := ⟨Classical.choice ⟨1⟩⟩"),
    ("class", model "class K where\n  a : Nat"),
    ("class inductive", model "class inductive K where\n  | a"),
    ("deriving clause", model "inductive C where\n  | red\n  deriving DecidableEq, Repr"),
    ("structure deriving clause", model "structure P where\n  a : Nat\n  deriving DecidableEq"),
    ("def deriving clause", model "def N := Nat deriving Inhabited"),
    ("deriving instance", model "deriving instance Repr for Nat"),
    ("noncomputable def", model "noncomputable def x : Nat := Classical.choice ⟨1⟩"),
    ("noncomputable section", model "noncomputable section\ndef x : Nat := 1\nend"),
    ("noncomputable named section", model "noncomputable section S\ndef x : Nat := 1\nend S"),
    ("@[reducible]", model "@[reducible] def x : Nat := 1"),
    ("@[instance]", model "@[instance] def x : Inhabited Nat := ⟨1⟩"),
    ("@[instance 100, reducible]", model "@[instance 100, reducible] def x : Inhabited Nat := ⟨1⟩"),
    ("@[ext]", model "@[ext] structure P where\n  a : Nat"),
    ("an instance, a class, a deriving clause and a noncomputable def",
      model "class Size (α : Type) where\n  size : α → Nat\n\ninductive Tok where\n  | a\n  | b\n  deriving DecidableEq, Repr\n\ninstance : Size Tok := ⟨fun _ => 1⟩\n\nnoncomputable def pick : Tok := Classical.choice ⟨.a⟩\n\ntheorem t : (Tok.a == Tok.b) = false := by decide"),
    ("set_option in a proof (plugin rule)",
      model "theorem t : 1 = 1 := by\n  set_option maxRecDepth 1000 in rfl"),
    ("-- comment mentioning notation", model "-- notation, macro, #eval, implemented_by\ndef x : Nat := 1"),
    ("set_option", model "set_option maxHeartbeats 400000"),
    ("set_option ... in", model "set_option maxHeartbeats 400000 in\ndef x : Nat := 1"),
    ("set_option ... in, twice, before a mutual block",
      model "set_option maxHeartbeats 400000 in\nset_option maxRecDepth 2000 in\nmutual\ndef a : Nat := 1\nend"),
    ("set_option debug", model "set_option debug.skipKernelTC true"),
    ("set_option debug in a proof", model "theorem t : 1 = 1 := by\n  set_option debug.skipKernelTC true in rfl"),
    ("set_option of an option named with banned words", model "set_option tactic.hygienic false"),
    ("variable", model "variable (n : Nat)"),
    ("variable used by a theorem", model "variable {α : Type} (xs : List α)\ntheorem t : xs = xs := rfl"),
    ("private variable", model "private variable (n : Nat)"),
    ("universe", model "universe u\ndef I (α : Sort u) : Sort u := α"),
    ("mutual", model "mutual\ndef a : Nat := 1\nend"),
    ("mutual definitions",
      model "mutual\ndef isEven : Nat → Bool\n  | 0 => true\n  | n + 1 => isOdd n\ndef isOdd : Nat → Bool\n  | 0 => false\n  | n + 1 => isEven n\nend"),
    ("mutual inductives",
      model "mutual\ninductive Tree where\n  | node : Forest → Tree\ninductive Forest where\n  | nil\n  | cons : Tree → Forest → Forest\nend"),
    ("mutual with modifiers and attributes",
      model "mutual\n@[simp] private def a : Nat → Nat\n  | 0 => 0\n  | n + 1 => b n\nprotected def b : Nat → Nat\n  | 0 => 0\n  | n + 1 => a n\nend"),
    ("private", model "private def x : Nat := 1"),
    ("protected", model "protected def x : Nat := 1"),
    ("nonrec", model "nonrec def x : Nat := 1"),
    ("private instance", model "private instance : Inhabited Nat := ⟨1⟩"),
    ("private protected noncomputable nonrec",
      model "private protected noncomputable nonrec def x : Nat := Classical.choice ⟨1⟩"),
    ("opaque", model "opaque o : Nat"),
    ("opaque with a value", model "opaque f : Nat → Nat := id"),
    ("public section", model "public section\nend"),
    ("@[expose] section", model "@[expose] section\nend"),
    ("@[expose] public section", model "@[expose] public section\ndef x : Nat := 1\nend"),
    ("@[expose] public noncomputable section",
      model "@[expose] public noncomputable section\nnoncomputable def x : Nat := 1\nend"),
    ("private def in a public section", model "@[expose] public section\nprivate def x : Nat := 1\nend") ]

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
    ("import Lean", "module\n\nimport Lean\n\ndef x : Nat := 1\n"),
    ("import Lean.Parser", "module\n\nimport Lean.Parser\n\ndef x : Nat := 1\n"),
    ("#eval", model "#eval 1"),
    ("#check", model "#check Nat"),
    ("#print", model "#print Nat"),
    ("#reduce", model "#reduce 1 + 1"),
    ("#exit", model "#exit"),
    ("run_cmd", model "run_cmd pure ()"),
    ("open ... in", model "open Nat in\ndef x : Nat := succ 1"),
    ("export", model "export Nat (succ)"),
    ("attribute command", model "attribute [simp] Nat.add_comm"),
    ("axiom", model "axiom ax : False"),
    ("computed fields", model "inductive C where\n  | red\nwith\n  h : C → Nat\n  | .red => 0"),
    ("unsafe", model "unsafe def x : Nat := 1"),
    ("partial", model "partial def f (n : Nat) : Nat := f n"),
    ("meta", model "meta def x : Nat := 1"),
    ("@[implemented_by]", model "def evil (_ : Nat) : Nat := 0\n@[implemented_by evil] def f (n : Nat) : Nat := n"),
    ("@[extern]", model "@[extern \"c_f\"] def f (n : Nat) : Nat := n"),
    ("@[csimp]", model "@[csimp] theorem t : @id = @id := rfl"),
    ("@[macro]", model "@[macro foo] def x : Nat := 1"),
    ("@[local simp, inline]", model "@[local simp, inline] theorem t : 1 = 1 := rfl"),
    ("@[inductive_elab]", model "@[inductive_elab] def x : Nat := 1"),
    ("@[inline] on an instance", model "@[inline] instance : Inhabited Nat := ⟨1⟩"),
    ("@[implemented_by] on an instance",
      model "def evil (_ : Nat) : Nat := 0\n@[implemented_by evil] instance : Inhabited Nat := ⟨1⟩"),
    ("@[implemented_by] on a class field", model "class K where\n  @[implemented_by id] f : Nat → Nat"),
    ("scoped instance", model "scoped instance : Inhabited Nat := ⟨1⟩"),
    ("@[scoped instance]", model "@[scoped instance] def x : Inhabited Nat := ⟨1⟩"),
    ("noncomputable unsafe", model "noncomputable unsafe def x : Nat := 1"),
    ("meta section", model "meta section\nend"),
    ("initialize in a noncomputable section", model "noncomputable section\ninitialize pure ()\nend"),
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
    ("unknown syntax", model "def x : Nat := 1 ⊞ 2"),
    ("public", model "public def x : Nat := 1"),
    ("public variable", model "public variable (n : Nat)"),
    ("set_option ... in before open ... in",
      model "set_option maxHeartbeats 400000 in\nopen Nat in\ndef x : Nat := succ 1"),
    ("set_option ... in before an attribute command",
      model "set_option maxHeartbeats 400000 in\nattribute [simp] Nat.add_comm"),
    ("a command in a mutual block that is not a declaration",
      model "mutual\ndef a : Nat := 1\nattribute [simp] a\nend"),
    ("unsafe in a mutual block", model "mutual\nunsafe def a : Nat := 1\nend"),
    ("set_option doc.verso", model "set_option doc.verso true"),
    ("set_option doc.verso.module", model "set_option doc.verso.module true"),
    ("set_option doc.verso in", model "set_option doc.verso true in\n/-- A doc. -/\ndef x : Nat := 1"),
    ("set_option internal", model "set_option internal.parseQuotWithCurrentStage true") ]

def headersAccepted : List (String × String) :=
  [ ("plain imports", "module\n\nimport Init\nimport Std.Data.HashMap\nimport Mitos.Core\nimport Models.ToyRequire\n"),
    ("escaped plain component", "module\n\nimport «Mitos».Core\n"),
    ("library imports",
      "module\n\nimport Batteries.Data.List.Perm\nimport Mathlib.Data.List.Nodup\nimport Cslib.Foundations.Data.HasFresh\n"),
    ("module", "module\n\nimport Mitos.Core\n"),
    ("public import", "module\n\npublic import Mitos.Core\n"),
    ("public and plain imports", "module\n\npublic import Mitos.Core\nimport Mathlib.Data.List.Nodup\n") ]

def headersRejected : List (String × String) :=
  [ ("import Init.«..».Lake", "module\n\nimport Init.«..».Lake\n"),
    ("import Init.«..».Lean", "module\n\nimport Init.«..».Lean\n"),
    ("import Models.«..».Mitos.Impl.Resolve", "module\n\nimport Models.«..».Mitos.Impl.Resolve\n"),
    ("import Models.«..».Mitos.Proofs.Resolver", "module\n\nimport Models.«..».Mitos.Proofs.Resolver\n"),
    ("import Models.«..».Challenge.ToyRequire", "module\n\nimport Models.«..».Challenge.ToyRequire\n"),
    ("import Mitos.Core.«..».Impl.Resolve", "module\n\nimport Mitos.Core.«..».Impl.Resolve\n"),
    ("import Models.«a.b»", "module\n\nimport Models.«a.b»\n"),
    ("import Models.«x y»", "module\n\nimport Models.«x y»\n"),
    ("import Mitos.Impl.Resolve", "module\n\nimport Mitos.Impl.Resolve\n"),
    ("import Mitos.CoreX", "module\n\nimport Mitos.CoreX\n"),
    ("no module", "import Mitos.Core\n"),
    ("empty header", ""),
    ("prelude", "module\n\nprelude\nimport Mitos.Core\n"),
    ("prelude, no module", "prelude\nimport Mitos.Core\n"),
    ("meta import", "module\n\nmeta import Mitos.Core\n"),
    ("public meta import", "module\n\npublic meta import Mitos.Core\n"),
    ("import all", "module\n\nimport all Mitos.Core\n"),
    ("meta import all", "module\n\nmeta import all Mitos.Core\n"),
    ("public import all", "module\n\npublic import all Mitos.Core\n"),
    ("public import, no module", "public import Mitos.Core\n"),
    ("meta import, no module", "meta import Mitos.Core\n"),
    ("import all, no module", "import all Mitos.Core\n") ]

def stopsRejected : List (String × String) :=
  [ ("mid-file import, then sorry", "\nimport Lean\ntheorem t : 1 = 2 := sorry\n"),
    ("mid-file import, then @[implemented_by]",
      "\nimport Init.«..».Lake\ndef evil (_ : Nat) : Nat := 0\n@[implemented_by evil] def f (n : Nat) : Nat := n\n") ]

/-- Names of library commands that `Lint.banned` listed before #461. The closed list of commands
now rejects each command, and a definition of that name is an ordinary one. With only `Mitos.Core`
imported, none of them is a token. -/
def formerCommandWords : List String :=
  [ "test_extern", "name_poly_vars", "name_power_vars", "register_simp_attr",
    "register_label_attr", "register_option", "register_builtin_option", "register_linter_set",
    "register_grind_attr", "register_sym_simp_attr", "declare_aesop_exception",
    "declare_config_elab", "declare_command_config_elab", "declare_core_config_elab",
    "declare_term_config_elab", "declare_config_elab_legacy", "declare_command_config_elab_legacy",
    "def_eval_config_item", "elab_stx_quot", "declare_eval_bin", "declare_eval_bin_bitwise",
    "declare_eval_bin_bool_pred", "declare_sint_simprocs", "declare_uint_simprocs" ]

/-- Plugin sources: what the owner's ruling of 8 Dec 2026 lets a plugin write (`instance`,
`opaque` and any `set_option`), the attributes of `Lint.Attribute`, a name that ends in `_parser`,
the commands of the closed list `TopCommand.forPlugin` after `… in` and in `mutual` (#461), the
names of library commands whose words were banned before #461, and what stays rejected around
them. -/
def pluginAccepted : List (String × String) :=
  [ ("instance", "module\n\nimport Mitos.Core\n\ninstance : Inhabited Nat := ⟨1⟩\n"),
    ("@[instance]", "module\n\nimport Mitos.Core\n\n@[instance] def x : Inhabited Nat := ⟨1⟩\n"),
    ("local instance and deriving instance",
      "module\n\nimport Mitos.Core\n\ninductive C where\n  | a\n\nderiving instance Repr for C\nlocal instance : Inhabited C := ⟨.a⟩\n"),
    ("a name whose component is instance", "module\n\nimport Mitos.Core\n\ndef «instance» : Nat := 1\n"),
    ("opaque", "module\n\nimport Mitos.Core\n\nopaque o : Nat\n"),
    ("opaque with a value", "module\n\nimport Mitos.Core\n\nopaque f : Nat → Nat := id\n"),
    ("set_option pp.all", "module\n\nimport Mitos.Core\nset_option pp.all true\n"),
    ("set_option debug.skipKernelTC in",
      "module\n\nimport Mitos.Core\n\nset_option debug.skipKernelTC true in\ntheorem t : 1 = 1 := rfl\n"),
    ("set_option debug.byAsSorry in a proof",
      "module\n\nimport Mitos.Core\n\ntheorem t : 1 = 1 := by\n  set_option debug.byAsSorry true in rfl\n"),
    ("set_option in a term", "module\n\nimport Mitos.Core\n\ndef x : Nat := set_option maxRecDepth 100 in 1\n"),
    ("set_option of an option named with banned words", "module\n\nimport Mitos.Core\n\nset_option tactic.hygienic false\n"),
    ("grind's set_option of an option named with banned words",
      "module\n\nimport Mitos.Core\n\ntheorem t : True := by\n  grind => set_option tactic.hygienic false in skip\n"),
    ("a quoted set_option of an option named with banned words",
      "module\n\nimport Mitos.Core\n\ndef x := `(set_option debug.byAsSorry true in 1)\n"),
    ("a quoted set_option whose option's name is an antiquotation",
      "module\n\nimport Mitos.Core\n\ndef x := fun n => `(set_option $n true in 1)\n"),
    ("the attributes of the closed list",
      "module\n\nimport Mitos.Core\n\n@[simp] theorem a : 1 = 1 := rfl\n@[simp ←] theorem b : 1 = 1 := rfl\n@[local simp] theorem c : 1 = 1 := rfl\n@[reducible] def d : Nat := 1\n@[instance 100, reducible] def e : Inhabited Nat := ⟨1⟩\n@[ext] structure P where\n  a : Nat\nattribute [simp] Nat.add_comm\n"),
    ("a name ending in _parser (#464)",
      "module\n\nimport Mitos.Core\n\ndef line_parser : Nat := 0\ntheorem t : line_parser = 0 := rfl\n"),
    ("the commands of the closed list, after … in and in mutual (#461)",
      "module\n\nimport Mitos.Core\n\n/-! A plugin. -/\n\nuniverse u\n\nsection S\nvariable (n : Nat) in\ntheorem t : n = n := rfl\nend S\n\nopen Nat in\ndef x : Nat := succ 1\n\nmutual\ndef a : Nat → Nat\n  | 0 => 0\n  | k + 1 => b k\ndef b : Nat → Nat\n  | 0 => 0\n  | k + 1 => a k\nend\n\n#check x\n#print x\n#print \"done\"\nset_option pp.all true in\n#check x\n"),
    ("a name and a range's field spelled like the stop tactic, which is banned by kind (#959)",
      "module\n\nimport Mitos.Core\n\ndef stop : Nat := 1\ndef s (r : Std.Legacy.Range) : Nat := r.stop\n"),
    ("names of library commands, which are no longer word bans (#461)",
      "module\n\nimport Mitos.Core\n\n" ++ String.join (formerCommandWords.map fun w => s!"def {w} : Nat := 0\n")),
    ("public section", "module\n\nimport Mitos.Core\n\npublic section\ndef marker : Nat := 1\nend\n"),
    ("@[expose] public section", "module\n\nimport Mitos.Core\n\n@[expose] public section\ndef marker : Nat := 1\nend\n"),
    ("private def and public theorem",
      "module\n\nimport Mitos.Core\n\npublic section\nprivate def h : Nat := 1\ntheorem t : h = 1 := rfl\nend\n"),
    ("public modifier", "module\n\nimport Mitos.Core\n\npublic def marker : Nat := 1\n") ]

def pluginRejected : List (String × String) :=
  [ ("set_option doc.verso", "module\n\nimport Mitos.Core\n\nset_option doc.verso true\n"),
    ("set_option «doc».verso", "module\n\nimport Mitos.Core\n\nset_option «doc».verso true\n"),
    ("set_option doc.verso.module", "module\n\nimport Mitos.Core\n\nset_option doc.verso.module true\n"),
    ("set_option doc.verso in", "module\n\nimport Mitos.Core\n\nset_option doc.verso true in\n/-- A doc. -/\ndef x : Nat := 1\n"),
    ("set_option doc.verso, then a doc comment whose lean block runs #eval",
      "module\n\nimport Mitos.Core\n\nset_option doc.verso true\n\n/--\n```lean\n#eval IO.println \"runs at build time\"\n```\n-/\ndef x : Nat := 1\n"),
    ("set_option doc.verso in a proof",
      "module\n\nimport Mitos.Core\n\ntheorem t : 1 = 1 := by\n  set_option doc.verso true in rfl\n"),
    ("grind's set_option doc.verso",
      "module\n\nimport Mitos.Core\n\ntheorem t : True := by\n  grind => set_option doc.verso true in skip\n"),
    ("set_option internal.parseQuotWithCurrentStage",
      "module\n\nimport Mitos.Core\n\nset_option internal.parseQuotWithCurrentStage true\n"),
    ("a banned word after an option's name", "module\n\nimport Mitos.Core\n\ntheorem t : 1 = 1 := by\n  set_option maxRecDepth 100 in native_decide\n"),
    ("an identifier named set_option exempts no token",
      "module\n\nimport Mitos.Core\n\ndef «set_option» (n : Nat) : Nat := n\ndef x : Nat := «set_option» sorry\n"),
    ("scoped instance", "module\n\nimport Mitos.Core\n\nscoped instance : Inhabited Nat := ⟨1⟩\n"),
    ("noncomputable instance", "module\n\nimport Mitos.Core\n\nnoncomputable instance : Inhabited Nat := ⟨1⟩\n") ]

def coreCases : List (String × String × Bool) :=
  [ ("plain core header", "import Init\nimport Mitos.Core\n\ndef x : Nat := 1\n", true),
    ("tab before import Lean", "\timport Lean\n\ndef x : Nat := 1\n", false),
    ("tab before a later import", "import Init\n\timport Lean\n\ndef x : Nat := 1\n", false),
    ("import Lean", "import Lean\n\ndef x : Nat := 1\n", false),
    ("import Mitos.«..».Lean", "import Mitos.«..».Lean\n\ndef x : Nat := 1\n", false),
    ("import Models, which only the plugin layer allows",
      "import Models.ToyRequire\n\ndef x : Nat := 1\n", false),
    ("library imports",
      "import Mathlib.Data.List.Nodup\nimport Cslib.Foundations.Data.HasFresh\n\ndef x : Nat := 1\n", true),
    ("module header with every import modifier",
      "module\n\npublic import Init\nmeta import Mitos.Core\nimport all Mitos.Core\n\ndef x : Nat := 1\n", true),
    ("prelude", "prelude\nimport Init.Prelude\n\ndef x : Nat := 1\n", true) ]

/-! ## Library syntax

Gate 1 parses a file with the syntax of the libraries it loads, so library tactics, notation and
term syntax pass. Each module these cases import is built for `lake test`:
`gate-test/LintLibraries.lean` imports it, and the driver `mitos-test` `needs` that library. -/

def libraryAccepted : List (String × String × String) :=
  [ ("plugin", "ring",
      "module\n\nimport Mathlib.Tactic.Ring\n\ntheorem t (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by\n  ring\n"),
    ("plugin", "simp with a Mathlib lemma",
      "module\n\nimport Mitos.Core\nimport Mathlib.Data.List.Nodup\n\ntheorem t (a : Nat) (l : List Nat) (h : (a :: l).Nodup) : a ∉ l := by\n  simp only [List.nodup_cons] at h\n  exact h.1\n"),
    ("plugin", "omega", "module\n\nimport Mitos.Core\n\ntheorem t (n : Nat) (h : n < 3) : n + 1 ≤ 3 := by omega\n"),
    ("plugin", "the aesop tactic", "module\n\nimport Aesop\n\ntheorem t (p q : Prop) (hp : p) (hq : q) : p ∧ q := by aesop\n"),
    ("plugin", "the norm_num tactic",
      "module\n\nimport Mathlib.Tactic.NormNum.Core\n\ntheorem t : (2 : Nat) + 2 = 4 := by norm_num\n"),
    ("plugin", "Lean's trace \"msg\"", "module\n\nimport Mathlib.Tactic.Trace\n\ntheorem t : True := by\n  trace \"here\"\n  trivial\n"),
    ("plugin", "Qq's q(·)", "module\n\nimport Qq\nopen Qq\n\ndef e : Q(Nat) := q(1 + 1)\n"),
    ("plugin", "binder predicates of SetNotation",
      "module\n\nimport Mathlib.Order.SetNotation\n\ntheorem t (s : Set Nat) : ∀ t ⊆ s, t ⊆ s := fun _ h => h\n"),
    ("plugin", "scoped notation after a top-level open",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\nopen Nat\n\ndef f (n : Nat) : Nat := n !\n"),
    ("plugin", "scoped notation after an open inside a namespace",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nnamespace P\nopen Nat\ndef f (n : Nat) : Nat := n !\nend P\n"),
    ("plugin", "scoped notation in open … in",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nnamespace P\nopen Nat in\ndef f (n : Nat) : Nat := n !\nend P\n"),
    ("plugin", "scoped notation after namespace Nat",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nnamespace Nat\ndef f (n : Nat) : Nat := n !\nend Nat\n"),
    ("plugin", "scoped notation after open … hiding",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\nopen Nat hiding succ\n\ndef f (n : Nat) : Nat := n !\n"),
    ("model", "∑ over a Finset",
      "module\n\nimport Mathlib.Algebra.BigOperators.Group.Finset.Defs\n\nnamespace Models.T\n\ndef total (s : Finset Nat) : Nat := ∑ x ∈ s, x\n\nend Models.T\n"),
    ("model", "a Mathlib-style model: noncomputable section, @[ext] structure, deriving, instance",
      "module\n\nimport Mathlib.Algebra.BigOperators.Group.Finset.Defs\n\nnamespace Models.T\n\nnoncomputable section\n\n@[ext] structure Bag where\n  items : Finset Nat\n  deriving DecidableEq\n\ninstance : Inhabited Bag := ⟨⟨∅⟩⟩\n\ndef total (b : Bag) : Nat := ∑ x ∈ b.items, x\n\nend\n\nend Models.T\n"),
    ("model", "a library lemma under @[simp]",
      "module\n\nimport Mathlib.Data.List.Nodup\n\nnamespace Models.T\n\n@[simp] theorem t (a : Nat) : [a].Nodup := List.nodup_singleton a\n\nend Models.T\n"),
    ("plugin", "an open that the file's own namespace may shadow, read both ways",
      "module\n\nimport Std\n\nnamespace P\ntheorem Std.Do.x : True := trivial\nopen Std.Do\ndef spred(n : Nat) : Nat := n\nend P\n"),
    ("plugin", "set-builder notation through Mitos.Core.Spec.Rules",
      "module\n\nimport Mitos.Core.Spec.Rules\n\ndef s : Set Nat := {x | x = 1}\n"),
    ("plugin", "irreducible_def", "module\n\nimport Mathlib.Tactic.IrreducibleDef\n\nirreducible_def marker : Nat := 0\n"),
    ("plugin", "Mathlib's sudo set_option", "module\n\nimport Mathlib.Tactic.SudoSetOption\n\nsudo set_option pp.all true\n") ]

def libraryRejected : List (String × String × String) :=
  [ ("plugin", "scoped notation after its namespace is closed",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nnamespace Nat\nend Nat\ndef f (n : Nat) : Nat := n !\n"),
    ("plugin", "scoped notation without an open",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\ndef f (n : Nat) : Nat := n !\n"),
    ("plugin", "scoped notation after the command of an open … in",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nopen Nat in\ndef f (n : Nat) : Nat := n !\ndef g (n : Nat) : Nat := n !\n"),
    ("plugin", "scoped notation after the section of its open ends",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nsection S\nopen Nat\nend S\ndef f (n : Nat) : Nat := n !\n"),
    ("plugin", "sorry after library notation",
      "module\n\nimport Mathlib.Algebra.BigOperators.Group.Finset.Defs\n\ntheorem t (s : Finset Nat) : ∑ x ∈ s, x = ∑ x ∈ s, x := sorry\n"),
    ("model", "@[aesop] in a model",
      "module\n\nimport Aesop\n\nnamespace Models.T\n\n@[aesop safe apply] theorem t : True := trivial\n\nend Models.T\n"),
    ("plugin", "scoped notation after a dotted namespace ends",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nnamespace Nat.Foo\nend Nat.Foo\ndef f (n : Nat) : Nat := n !\n"),
    ("plugin", "scoped notation in a section named like its namespace",
      "module\n\nimport Mathlib.Data.Nat.Factorial.Basic\n\nsection Nat\ndef f (n : Nat) : Nat := n !\nend Nat\n"),
    ("plugin", "Mathlib's sudo set_option doc.verso",
      "module\n\nimport Mathlib.Tactic.SudoSetOption\n\nsudo set_option doc.verso true\n"),
    ("model", "irreducible_def, which is not a model command",
      "module\n\nimport Mathlib.Tactic.IrreducibleDef\n\nnamespace Models.T\n\nirreducible_def marker : Nat := 0\n\nend Models.T\n") ]

def ruleCases : List (String × String × List Lint.Rule) :=
  [ ("plugin", "module\n\nimport Mitos.Core\n\ndef x : Nat := 1 ⊞ 2\n", [.parse]),
    ("plugin", "module\n\nimport Mitos.Core\ndef x := 1\nimport Lean\ntheorem t : 1 = 2 := sorry\n", [.parseStop]),
    ("core", "import\n", [.parseHeader]),
    ("plugin", "import Mitos.Core\n", [.importModule]),
    ("plugin", "module\n\nprelude\nimport Mitos.Core\n", [.importPrelude]),
    ("plugin", "module\n\nimport all Mitos.Core\n", [.importModifier]),
    ("plugin", "module\n\nimport Models.«a.b»\n", [.importComponent]),
    ("plugin", "module\n\nimport Mitos.Impl.Resolve\n", [.importRoot]),
    ("plugin", "module\n\nmeta import Mitos.Core\n", [.importModifier, .banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\nmeta def marker : Nat := 1\n", [.banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\nmeta section\ndef marker : Nat := 1\nend\n", [.banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic meta section\ndef marker : Nat := 1\nend\n", [.banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\n@[expose] public def marker : Nat := 1\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic section\n@[no_expose] def marker : Nat := 1\nend\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic section\ninitialize marker : Nat ← pure 1\nend\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic section\nrun_cmd pure ()\nend\n", [.command]),
    ("model", model "@[expose] def x : Nat := 1", [.attr]),
    ("model", model "meta section\ndef x : Nat := 1\nend", [.banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n#eval 1\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndef a : Array Nat := #[1]\n", [.hash]),
    ("plugin", "module\n\nimport Mitos.Core\nset_option doc.verso true\n", [.setOption]),
    ("plugin", "module\n\nimport Mitos.Core\ndef s : String := include_str \"../comparator.json\"\n",
      [.includeStr]),
    ("model", model "attribute [simp] Nat.add_comm", [.command]),
    ("model", model "public def x : Nat := 1", [.modelModifier]),
    ("model", model "@[inductive_elab] def x : Nat := 1", [.attr]),
    ("model", model "inductive C where\n  | red\nwith\n  h : C → Nat\n  | .red => 0",
      [.modelComputedFields]),
    ("plugin", "module\n\nimport Mitos.Core\n\nnoncomputable def x : Nat := 1\n", [.banned "noncomputable"]),
    ("plugin", "module\n\nimport Mitos.Core\ntheorem marker : True := by\n  run_tac do pure ()\n", [.banned "run_tac"]),
    ("plugin", "module\n\nimport Mitos.Core\ndef x := builtin_run_tac\n", [.banned "builtin_run_tac"]),
    ("plugin", "module\n\nimport Mitos.Core\ndef marker : Nat := by_elab do pure ()\n", [.banned "by_elab"]),
    ("plugin", "module\n\nimport Mitos.Core\ndef x := builtin_by_elab\n", [.banned "builtin_by_elab"]),
    -- an antiquotation where a quoted `set_option` has its option's name
    ("plugin", "module\n\nimport Mitos.Core\ndef x := `(set_option $(by_elab do pure ()) true in 1)\n",
      [.banned "by_elab"]),
    ("plugin", "module\n\nimport Mitos.Core\ndef x := `(command| set_option $(sorry) true)\n",
      [.banned "sorry"]),
    ("plugin", "module\n\nimport Mitos.Core\ndef x := `(tactic| set_option $(sorry) true in skip)\n",
      [.banned "sorry"]),
    ("plugin", "module\n\nimport Mitos.Core\ndef x := `(grind| set_option $(sorry) true in skip)\n",
      [.banned "sorry"]),
    ("plugin", "module\n\nimport Mitos.Core\ndef x := `(set_option $(#[1]) true in 1)\n", [.hash]),
    ("model", model "def x := `(set_option $(sorry) true in 1)", [.banned "sorry"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef Mitos.lines._unsafe_rec (_ : List Char) : List (Nat × List Char) := []\n",
      [.banned "_unsafe_rec"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef Mitos.lines.«_unsafe_rec» (_ : List Char) : List (Nat × List Char) := []\n",
      [.banned "_unsafe_rec"]),
    ("plugin", "module\n\nimport Mitos.Core\n\nnamespace Mitos.lines\ndef «_unsafe_rec» (_ : List Char) : List (Nat × List Char) := []\nend Mitos.lines\n",
      [.banned "_unsafe_rec"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef f._unsafe_rec (n : Nat) : Nat := n + 1\ndef f (n : Nat) : Nat := n\n",
      [.banned "_unsafe_rec"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef f (n : Nat) : Nat := n\nwhere _unsafe_rec (n : Nat) : Nat := n + 1\n",
      [.banned "_unsafe_rec"]),
    ("model", model "def x.«_unsafe_rec» : Nat := 1\ndef x : Nat := 0", [.banned "_unsafe_rec"]),
    ("plugin", "module\n\nimport Mitos.Core\nsimproc marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nbuiltin_simproc marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndsimproc marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nbuiltin_dsimproc marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nsimproc_decl marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nbuiltin_simproc_decl marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndsimproc_decl marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nbuiltin_dsimproc_decl marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ncbv_simproc marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nbuiltin_cbv_simproc marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ncbv_simproc_decl marker (True) := True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nbuiltin_cbv_simproc_decl marker (True) := True\n",
      [.command]),
    ("plugin", "module\n\nimport Mitos.Core\n@[try_suggestion] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\ntheorem marker : True := by try?\n", [.banned "try?"]),
    ("plugin", "module\n\nimport Mitos.Core\ntheorem marker : True := by suggestions\n", [.banned "suggestions"]),
    ("plugin", "module\n\nimport Mitos.Core\nregister_try?_tactic skip\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nset_library_suggestions True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\n@[library_suggestions] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\nregister_error_explanation n True\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndef marker : Nat := 0\nsimproc_pattern% True => marker\n",
      [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndef marker : Nat := 0\nbuiltin_simproc_pattern% True => marker\n",
      [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndef marker : Nat := 0\ncbv_simproc_pattern% True => marker\n",
      [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndef marker : Nat := 0\nbuiltin_cbv_simproc_pattern% True => marker\n",
      [.command]),
    ("plugin", "module\n\nimport Mitos.Core\n@[sevalproc] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_sevalproc] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\ndef marker (x : autoParam Nat marker) : Nat := 0\n", [.banned "autoParam"]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_term_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[term_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_command_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[command_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_prio_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[prio_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_attr_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[attr_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_doElem_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[doElem_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_level_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_syntax_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[stx_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_prec_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[prec_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_tactic_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[tactic_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_structInstFieldDecl_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_doElem_control_info] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[doElem_control_info] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_tactic] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[tactic] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_grind_tactic] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[grind_tactic] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_sym_dsimproc] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[sym_dsimproc] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_sym_simproc] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[sym_simproc] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_sym_discharger] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[sym_discharger] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_try_tactic] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[try_tactic] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_term_elab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[term_elab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_macro] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_command_elab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[command_elab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_doElem_elab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[doElem_elab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[app_unexpander] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[app_delab Nat] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[delab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[builtin_delab] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[conv_parser] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\nattribute [conv_parser] marker\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[«conv_parser»] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[mcasesPat_parser] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[run_parser_attribute_hooks] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[run_builtin_parser_attribute_hooks] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef p := leading_parser \"marker\"\n", [.banned "leading_parser"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef p := trailing_parser \"marker\"\n", [.banned "trailing_parser"]),
    ("plugin", "module\n\nimport Mathlib.NoSuchModule\n\ndef x : Nat := 1\n", [.parseLibrary]),
    ("plugin", "module\n\nimport Mitos.Core\n\nwith_weak_namespace P\n  open Nat\n", [.parseScope]),
    ("plugin", "module\n\nimport Mitos.Core\n\nwith_weak_namespace P\n  with_weak_namespace Q\n    open Nat\n",
      [.parseScope]),
    ("plugin", "module\n\nimport Std\n\nnamespace P\nopen List Int BitVec Array Vector Std.HashMap\nend P\n",
      [.parseOpen]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Eval\n\ndef x : Nat := eval% 1 + 1\n", [.banned "eval%"]),
    ("plugin", "module\n\nimport Qq\nopen Qq\n\ndef x : Nat := by_elabq pure q(1)\n", [.banned "by_elabq"]),
    ("plugin", "module\n\nimport Qq\nopen Qq\n\ntheorem t : True := by\n  run_tacq pure ()\n  trivial\n",
      [.banned "run_tacq"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef run_conv : Nat := 0\n", [.banned "run_conv"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.SuccessIfFailWithMsg\n\ntheorem t : True := by\n  success_if_fail_with_msg \"x\" exact 1\n  trivial\n",
      [.banned "success_if_fail_with_msg"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef pi_lower_bound : Nat := 0\n", [.banned "pi_lower_bound"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ndef pi_upper_bound : Nat := 0\n", [.banned "pi_upper_bound"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Sat.FromLRAT\n\ntheorem t : True := from_lrat \"p cnf 0 0\" \"\"\n",
      [.banned "from_lrat"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Sat.FromLRAT\n\nlrat_proof marker \"p cnf 0 0\" \"\"\n",
      [.command]),
    ("plugin", "module\n\nimport Plausible\n\ntheorem t (n : Nat) : n = n := by plausible\n", [.banned "plausible"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Widget.Calc\n\ntheorem t (a : Nat) : a = a := by calc?\n",
      [.banned "calc?"]),
    ("plugin", "module\n\nimport Mathlib.Util.Notation3\n\nnotation3 \"marker\" => (1 : Nat)\n", [.command]),
    ("plugin", "module\n\nimport Cslib.Foundations.Relation.Attr\n\nreduction_notation marker\n", [.command]),
    ("plugin", "module\n\nimport Cslib.Foundations.Semantics.LTS.Notation\n\nlts_transition_notation marker\n",
      [.command]),
    ("plugin", "module\n\nimport Mathlib.Util.CompileInductive\n\ncompile_inductive% Nat\n", [.command]),
    ("plugin", "module\n\nimport Mathlib.Util.CompileInductive\n\ncompile_def% Nat.rec\n", [.command]),
    ("plugin", "module\n\nimport Mathlib.Tactic.SuppressCompilation\n\nsuppress_compilation\n", [.command]),
    ("plugin", "module\n\nimport Mathlib.Tactic.SuppressCompilation\n\nunsuppress_compilation in\ndef x : Nat := 0\n",
      [.command]),
    ("plugin", "module\n\nimport Aesop\n\ndeclare_aesop_rule_sets [Marker]\n", [.command]),
    ("plugin", "module\n\nimport Aesop\n\ntheorem marker : True := trivial\nadd_aesop_rules safe apply marker\n",
      [.command]),
    ("plugin", "module\n\nimport Aesop\n\n@[aesop safe apply] theorem marker : True := trivial\n",
      [.attr]),
    ("plugin", "module\n\nimport Aesop\n\ntheorem marker : True := trivial\nattribute [aesop safe apply] marker\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.NormNum.Core\n\n@[norm_num _ + _] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Positivity.Core\n\n@[positivity _ + _] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.GCongr.ForwardAttr\n\n@[gcongr_forward] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.TacticAnalysis\n\n@[tacticAnalysis] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Simps.NotationClass\n\n@[notation_class] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Inclusion.Core.Elab\n\n@[inclusion_ext 1] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Inclusion.Core.Elab\n\n@[hypothesis_ext 1] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Echelon.Core\n\n@[bareiss_ext] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Polynomial.Core\n\n@[polynomial_infer_base] def marker : Nat := 0\n",
      [.attr]),
    ("plugin", "module\n\nimport Cslib.Foundations.Relation.Attr\n\n@[reduction_sys] def marker : Nat → Nat → Prop := fun _ _ => True\n",
      [.attr]),
    ("plugin", "module\n\nimport Cslib.Foundations.Semantics.LTS.Notation\n\n@[lts marker] def step : Nat → Nat → Nat → Prop := fun _ _ _ => True\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Variable\n\n@[unused_variables_ignore_fn]\ndef marker : type_of% Mathlib.Command.Variable.ignorevariable? := fun _ _ _ => true\n",
      [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Continuity\n\n@[continuity] theorem marker : True := trivial\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[formatter Nat] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[frameproc] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[cpass] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[env_linter] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[widget_module] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n@[inline] def marker : Nat := 0\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\ndef evil (_ : Nat) : Nat := 0\n@[implemented_by evil] def f (n : Nat) : Nat := n\n",
      [.banned "implemented_by"]),
    ("model", model "@[macro foo] def x : Nat := 1", [.attr]),
    ("model", model "@[«noncomputable»] def x : Nat := 1", [.attr]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Trace\n\ntheorem t : True := by\n  trace 1 + 1\n  trivial\n",
      [.bannedKind "Lean.Parser.Tactic.trace"]),
    ("plugin", "module\n\nimport Aesop\n\ntheorem marker : True := trivial\ntheorem t : True := by aesop (add safe marker)\n",
      [.bannedKind "Aesop.Frontend.Parser.tactic_clause(Add_)"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Inclusion.Core.Elab\n\ntheorem t : True := by inclusion [marker]\n",
      [.bannedKind "Inclusion.inclusion"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Inclusion.Core.Elab\n\ntheorem t : True := by inclusion? [marker]\n",
      [.bannedKind "Inclusion.inclusion?"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Hint\n\ntheorem t : True := by hint\n",
      [.bannedKind "Mathlib.Tactic.Hint.hintStx"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ntheorem t : True := by ∎\n", [.bannedKind "tactic∎"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ntheorem t : True := ∎\n", [.bannedKind "term∎"]),
    ("plugin", "module\n\nimport Mitos.Core\n\ntheorem t : 1 = 2 := by\n  stop\n    rfl\n",
      [.bannedKind "Lean.Parser.Tactic.tacticStop_"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic\n\ntheorem t : True := by dyadic_interval\n",
      [.bannedKind "Inclusion.dyadicInterval"]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic\n\ntheorem t : True := by\n  dyadic_interval?\n  trivial\n",
      [.bannedKind "Inclusion.dyadicInterval?"]),
    -- commands outside `TopCommand.forPlugin` (#461), the toolchain's and the libraries'
    ("plugin", "module\n\nimport Mitos.Core\nrun_cmd pure ()\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nrun_elab pure ()\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nrun_meta pure ()\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nnotation \"marker\" => 1\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nlocal notation \"marker\" => 1\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ninfixl:65 \" +++ \" => Nat.add\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nmacro \"marker\" : term => `(1)\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nsyntax \"marker\" : term\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndeclare_syntax_cat marker\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ninitialize pure ()\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nexport Nat (succ)\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\ndeclare_simp_like_tactic marker \"marker \"\n", [.command]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Ring\n\nregister_simp_attr marker\n", [.command]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Ring\n\nregister_option marker : Bool := { defValue := false }\n",
      [.command]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Hint\n\nregister_hint 1000 trivial\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\n#print axioms Nat.add\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nopen Nat in\nrun_cmd pure ()\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nset_option pp.all true in\nnotation \"marker\" => 1\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\nmutual\ndef a : Nat := 1\n#eval a\nend\n", [.command]),
    ("plugin", "module\n\nimport Mathlib.Tactic.Ring\n\ntheorem t : True := by\n  #check Nat\n  trivial\n", [.hash]) ]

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
      "module\n\nimport Mitos.Core\ndef x := 1\nimport Lean\ntheorem t : 1 = 2 := sorry\n", false⟩ ::
      stopsRejected.map (fun (n, s) => ⟨kind, s!"acme {kind}, {n}", base ++ s, false⟩)
  return ⟨"model", "examples/acme/Models/ToyRequire.lean", toy, true⟩ ::
      accepted.map (fun (n, s) => ⟨"model", n, s, true⟩) ++
      rejected.map (fun (n, s) => ⟨"model", n, s, false⟩) ++ headers "model" ++ stops "model" toy ++
      [⟨"plugin", "examples/acme/Plugins/ToyRequire.lean", plugin, true⟩,
       ⟨"plugin", "include_str",
         "module\n\nimport Mitos.Core\n\ndef s : String := include_str \"../comparator.json\"\n", false⟩] ++
      pluginAccepted.map (fun (n, s) => ⟨"plugin", n, s, true⟩) ++
      pluginRejected.map (fun (n, s) => ⟨"plugin", n, s, false⟩) ++
      headers "plugin" ++ stops "plugin" plugin ++
      [⟨"core", "core/Mitos/Core.lean", core, true⟩] ++
      coreCases.map (fun (n, s, w) => ⟨"core", n, s, w⟩) ++
      libraryAccepted.map (fun (k, n, s) => ⟨k, n, s, true⟩) ++
      libraryRejected.map (fun (k, n, s) => ⟨k, n, s, false⟩)

/-- A model is linted with the model allowlist, a core file with the spec layer's import rule, and
a plugin with the plugin rules. -/
def lintAs (lc : Lint.Context) (kind src : String) : IO (Array Lint.Violation) :=
  if kind == "model" then Lint.checkModel lc Imports.Layer.plugin.allowed src
  else if kind == "core" then ImportsCli.checkSource Imports.Layer.spec.allowed src
  else Lint.check lc Imports.Layer.plugin.allowed src

/-! ## Scoped tokens

`Lint.parseFile` turns on the scoped parsers Lean's `namespace`, `open` and `… in` turn on, and
reads an `open` both ways when the file's own declarations could change what it names, so Lean's
reading is among those it checks. Before it did, gate 1 relied on no `Init`/`Std` scoped token
starting a string or a comment, so that a scoped token it turned on differently from Lean could not
hide code in a comment or a string. The check stays as a second line, rerun on each toolchain bump:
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

/-- What the parser reads from an environment: its tokens, scoped entries by namespace, syntax
kinds, categories and namespaces. -/
def parseState (env : Lean.Environment) : List String × List String × Nat × Nat × List String :=
  let s := Lean.Parser.parserExtension.getState env
  let toks := s.tokens.values.toList.mergeSort (· < ·)
  let scopedNs := ((Lean.Parser.parserExtension.ext.getState env).scopedEntries.map.fold
    (fun acc k v => s!"{k}:{v.size}" :: acc) []).mergeSort (· < ·)
  let kinds := s.kinds.foldl (fun n _ _ => n + 1) 0
  let cats := s.categories.foldl (fun n _ _ => n + 1) 0
  let nss := (env.getNamespaces.fold (fun acc n => toString n :: acc) []).mergeSort (· < ·)
  (toks, scopedNs, kinds, cats, nss)

/-- `Lint.Context.envFor` rebuilds a file's parser state and namespaces from the loaded libraries;
this checks the result against a fresh `importModules` of the same modules. -/
def derivedEnv (ctx : Lint.Context) (mods : Array Lean.Name) : IO (List String) := do
  match ← ctx.envFor mods with
  | .error e => return [s!"cannot build the environment: {e}"]
  | .ok d =>
    let (t, sc, k, c, n) := parseState d
    let (t', sc', k', c', n') := parseState (← ctx.freshEnv mods)
    let mut errs := []
    unless t == t' do errs := errs ++ [s!"tokens differ: {t.length} derived, {t'.length} fresh"]
    unless sc == sc' do errs := errs ++ [s!"scoped entries differ: {sc.length} namespaces derived, {sc'.length} fresh"]
    unless k == k' do errs := errs ++ [s!"syntax kinds differ: {k} derived, {k'} fresh"]
    unless c == c' do errs := errs ++ [s!"categories differ: {c} derived, {c'} fresh"]
    unless n == n' do errs := errs ++ [s!"namespaces differ: {n.length} derived, {n'.length} fresh"]
    if t.isEmpty || sc.isEmpty then errs := errs ++ ["the derived environment has no tokens or no scoped entries"]
    return errs

/-- The library roots whose parser state gate 1 builds, each checked against a fresh import at
`.exported`, which is what Lean loads for a `module` that imports them. A witness is a token that a
`.private` import of the roots holds and gate 1's state must not, because their closure reaches it
only through a private import; `none` when the closure has no such token. -/
def libraryPairs : List (Array Lean.Name × Option String) :=
  [ (#[`Init, `Mathlib.Data.Nat.Factorial.Basic], none),
    (#[`Init, `Lean.Linter.Deprecated], some "datespec(") ]

def ruleIds (rs : List Lint.Rule) : String := ", ".intercalate (rs.map (·.id))

/-- A multibyte prefix, two banned components at the same position, a hash command,
a parser option and an ignored literal. Compare the actual diagnostics in order. -/
def checkTokenPositions : CheckM Unit := do
  let fm := Lean.FileMap.ofString "λ sorry.axiom\n#bad doc.verso"
  let atom (p : Nat) (s : String) : Lean.Syntax :=
    .atom (.synthetic ⟨p⟩ ⟨p + s.utf8ByteSize⟩ true) s
  let header := atom 3 "sorry.axiom"
  let cmd := Lean.Syntax.node .none `null #[atom 15 "#bad", atom 20 "doc.verso",
    .node .none Lean.strLitKind #[atom 3 "unsafe"]]
  let tokens := Lint.tokensOf fm cmd (Lint.tokensOf fm header #[])
  for opts in [#[], #[(1, 3), (2, 6)]] do
    for heads in [#[], #[(2, 1)]] do
      let spec := Lint.tokenRules tokens "plugins" [] opts heads
      let actual := Lint.checkTokensFast fm header #[cmd] "plugins" [] opts heads
      let lines := fun (vs : Array Lint.Violation) => vs.map (·.render "sample")
      expect "the token scan preserves positions, exemptions and diagnostic order"
        (lines actual == lines spec && actual.size == (if opts.isEmpty then 3 else 1) +
          (if heads.isEmpty then 1 else 0)) (toString (lines actual))

/-- `mitos-gate lint` gives a file of `Plugins/` the row that `accept` gives it, and reads it with the
syntax that its modules load. -/
def pluginFiles (ctx : Context) : CheckM Unit := IO.FS.withTempDir fun tmp => do
  let ws := tmp / "ws"
  let lint (files : List String) := do
    let out ← Workspace.runGate ctx.root (#["lint"] ++ (files.map fun f => (ws / f).toString).toArray)
      (some ctx.root)
    return (out.exitCode, out.stdout)
  for (f, text) in [("Plugins/P.lean", "module\n\npublic import Plugins.P.Run\npublic import Plugins.Shared.Syntax\n"),
      ("Plugins/P/Run.lean", "module\n\npublic import Plugins.P.Rows\npublic import Plugins.Shared.Syntax\n"),
      ("Plugins/P/Rows.lean", "module\n"),
      ("Plugins/Shared/Syntax.lean", "module\n\npublic import Mathlib.Tactic.Trace\n"),
      ("Plugins/Shared/Up.lean", "module\n\npublic import Plugins.P.Rows\n"),
      ("Plugins/Q.lean", "module\n\npublic import Plugins.P.Rows\n"),
      ("Plugins/T.lean", "module\n\npublic import Plugins.Shared.Syntax\n\ntheorem t : True := by\n  trace (toString 1)\n  trivial\n"),
      ("Plugins/P/Plugins/X.lean", "module\n\npublic import Plugins.P.Rows\n"),
      ("other/lakefile.toml", ""), ("other/Plugins/P.lean", "module\n\npublic import Plugins.P.Run\n"),
      ("lakefile.toml", ""), ("P.lean", "module\n\npublic import Plugins.P.Rows\n")] do
    Workspace.writeFile ws f text
  let own := ["Plugins/P.lean", "Plugins/P/Run.lean", "Plugins/P/Rows.lean", "Plugins/Shared/Syntax.lean",
    -- another spelling of the workspace, a folder `Plugins` of a plugin, and another workspace
    "./other/../Plugins//P.lean", "Plugins/P/Plugins/X.lean", "other/Plugins/P.lean"]
  let (code, out) ← lint own
  expect "lint takes a plugin's imports of its own and the shared modules" (code == 0) out
  for (f, rule) in [("Plugins/Shared/Up.lean", "import:root"), ("Plugins/Q.lean", "import:root"),
      ("P.lean", "import:root"), ("Plugins/T.lean", "kind:Lean.Parser.Tactic.trace")] do
    let (code, out) ← lint [f]
    expect s!"lint refuses {f} by {rule}" (code == 1 && Workspace.has out s!"[{rule}]") out

def run (ctx : Context) : CheckM Unit := do
  pluginFiles ctx
  checkTokenPositions
  let first : Lint.Rule := .banned "term"
  let second : Lint.Rule := .banned "term%"
  let words := Lint.wordLookup [.parse, first, second]
  expectEq "indexed word rules keep the first match even for percent collisions"
    (["term", "term%", "term%%", "term%%%", "parse"].map words.find?)
    [some first, some first, some second, none, none]
  let cs ← cases ctx.root
  let models := (← Accept.modelFiles (ctx.root / "examples" / "acme")).filter (Accept.isModule ·.1)
  let judged := cs.toArray.map (·.src) ++ ruleCases.toArray.map (·.2.1) ++ #["import Std\n"]
  let lc ← ctx.importing (Lint.Context.new ctx.root ((← Accept.coreFiles ctx.root) ++ models) judged)
  let env ← match ← lc.envFor #[`Init, `Std] with
    | .ok env => pure env
    | .error e => throw <| IO.userError s!"cannot load Init and Std: {e}"
  for c in cs do
    let vs ← lintAs lc c.kind c.src
    let ok := vs.isEmpty
    let verdict := if ok then "accepted" else s!"rejected: {(vs[0]?.map (·.render s!"<{c.kind}>")).getD ""}"
    expect s!"{c.kind} {c.name}" (ok == c.wantOk)
      s!"{verdict}, but the case wants it {if c.wantOk then "accepted" else "rejected"}"
  for (kind, src, want) in ruleCases do
    let got := (← lintAs lc kind src).toList.map (·.rule) |>.eraseDups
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
  for (mods, witness) in libraryPairs do
    let de ← ctx.importing (derivedEnv lc mods)
    expect s!"library state: the parser state and namespaces gate 1 builds for {mods} equal a fresh exported import's"
      de.isEmpty ("; ".intercalate de)
    if let some w := witness then
      let priv := (parseState (← ctx.importing (lc.freshEnv mods .private))).1
      let gate ← match ← lc.envFor mods with
        | .ok d => pure (parseState d).1
        | .error e => pure [s!"<envFor: {e}>"]
      expect s!"library state: {mods} reach `{w}` only through a private import, so gate 1's state lacks it"
        (priv.contains w && !gate.contains w)
        s!"a private import holds `{w}`: {priv.contains w}; gate 1's state holds it: {gate.contains w}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LintAllowlist
