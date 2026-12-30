module

public import Lean.Data.Name

/-!
# What `simp` can have used without a trace

`simp` writes nothing down of a theorem that holds by `rfl`, and nothing of a `simproc`. For its command `shake`, Lean keeps the module of each
one that it used, but not for one of the same file. So this is about files and places.
-/

set_option autoImplicit false

@[expose] public section

namespace Registered
open Lean

/-- A name that leaves no trace, with its line and column if they are known. -/
structure Quiet where
  name : Name
  place : Option (Nat × Nat)

/-- Whether a declaration at `user` can use it, if both are in one file. Nothing uses what stands below it. -/
def Quiet.above (q : Quiet) (user : Option (Nat × Nat)) : Bool :=
  match q.place, user with
  | some (l, c), some (l', c') => l < l' || l == l' && c < c'
  | _, _ => true

/-- What a file can have used of others. It `can` use a file that it imports, and `took` says of which files Lean kept that something was used.
A Lean that keeps nothing of the kind says nothing. -/
def quietElsewhere (quiet : Nat → List Quiet) (files : List Nat) (can : Nat → Bool) (took : Option (Nat → Bool)) : List Quiet :=
  (files.filter fun f => can f && took.all (· f)).flatMap quiet

/-- The declarations of the same file that can have used it. -/
def Quiet.users (q : Quiet) (all : List Quiet) : List Quiet := all.filter fun u => u.name != q.name && q.above u.place

end Registered
