module

public import Lean.Elab.Command
public import Mutants.Output
meta import Lean.Elab.Command
meta import Mutants.Output

@[expose] public section

/-!
Toy Challenges for `Output.obligationsOf`: it reads one obligation per constructor, in order, and
refuses a theorem that is not one `∀` over a plain list of names.
-/

namespace Mutants.ObligationProbe

inductive Two where
  | first
  | second

def Two.Holds (n : Nat) : Two → Prop
  | .first => n = n
  | .second => n + 0 = n

def Two.All (n : Nat) : Prop := ∀ o : Two, o.Holds n

def zero : Nat := 0

theorem good : Two.All zero := fun | .first => rfl | .second => rfl

theorem bare : Two.Holds zero .first := rfl

inductive Arg where
  | one
  | many (n : Nat)

theorem argument : ∀ _ : Arg, True := fun _ => trivial

inductive Indexed : Nat → Type where
  | at0 : Indexed 0

theorem indexed : ∀ _ : Indexed 0, True := fun _ => trivial

theorem noConstructor : ∀ _ : Empty, True := fun _ => trivial

theorem overNat : ∀ _ : Nat, True := fun _ => trivial

theorem hypothesis : False → Two.All zero := False.elim

theorem literal : ∀ o : Two, o.Holds 0 := fun | .first => rfl | .second => rfl

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let read (n : Name) : CommandElabM (Except String (List Obligation)) := do
    return (← Output.obligationsOf env (`Mutants.ObligationProbe ++ n)).bind Output.textsOf
  let at_ (c : String) := "((@_root_.Mutants.ObligationProbe.Two.Holds @_root_.Mutants.ObligationProbe.zero) " ++
    s!"@_root_.Mutants.ObligationProbe.Two.{c})"
  match ← read `good with
  | .ok os => unless os == [⟨"first", at_ "first"⟩, ⟨"second", at_ "second"⟩] do throwError "good: {repr os}"
  | .error e => throwError "good: {e}"
  for (n, why) in [(`bare, "does not unfold to one ∀"), (`argument, "takes an argument"),
      (`indexed, "does not unfold to one ∀"), (`noConstructor, "has no constructor"),
      (`overNat, "takes an argument"), (`hypothesis, "has no constructor"),
      (`literal, "not made of constants"), (`zero, "is not a theorem")] do
    match ← read n with
    | .ok os => throwError "{n} is read as {repr os}"
    | .error e => unless (e.splitOn why).length == 2 do throwError "{n} is refused for another reason: {e}"

end Mutants.ObligationProbe
