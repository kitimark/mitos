module

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Trace
import Mathlib.Tactic.Conv
import Mathlib.Order.SetNotation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Eval
import Mathlib.Tactic.SuccessIfFailWithMsg
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Tactic.Widget.Calc
import Mathlib.Util.CompileInductive
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.SudoSetOption
import Mathlib.Tactic.SuppressCompilation
import Mathlib.Tactic.TacticAnalysis
import Mathlib.Tactic.GCongr.ForwardAttr
import Mathlib.Tactic.Simps.NotationClass
import Mathlib.Tactic.Inclusion.Core.Elab
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.Polynomial.Core
import Mathlib.Tactic.Hint
import Mathlib.Tactic.Spread
import Mathlib.Tactic.Variable
import Mathlib.Tactic.Continuity
import Cslib.Foundations.Relation.Attr
import Cslib.Foundations.Data.HasFresh
import Cslib.Foundations.Semantics.LTS.Notation
import Batteries.Data.List.Perm
import Aesop
import Qq
import Plausible


/-! The library modules that the lint cases of `Suite.LintAllowlist` and the cheat cases import.
Gate 1 loads their `.olean` files to parse a judged file with their syntax, so the tree that
`lake test` and CI's lanes use must hold them built. The driver `mitos-test` `needs` this library,
and Lake builds the modules through its imports. Listed one by one in `needs`, they made Lake
v4.36.0 build some shared imports twice at once, and one build deleted the other's `.olean`
(#937). No module imports this file, so neither `mitos-gate` nor the driver links it. -/
