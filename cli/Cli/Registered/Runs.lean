module

public import Lean.Data.Name
public import Std.Data.HashMap.Iterator
public import Std.Data.HashSet

/-!
# What runs in place of a declaration, or before it

A compiled program does not run only what the terms name. A Lean function with `@[extern "f"]` runs the one with `@[export f]`, also through code in
C, and what `initialize` puts into a reference runs where the reference is read. The compiler keeps the attributes, and this puts them together.
-/

set_option autoImplicit false

@[expose] public section

namespace Registered
open Lean

/-- The values of each key. -/
def grouped {β : Type} (xs : List (String × β)) : Std.HashMap String (List β) :=
  xs.foldl (fun m (k, v) => m.insert k (v :: m.getD k [])) ∅

/-- An `extern` runs what is exported with a C name of it. It can have one for each kind of code. -/
def joined (externs : List (Name × List String)) (exports : List (String × Name)) : List (Name × Name) :=
  let byC := grouped exports
  externs.flatMap fun (f, cs) => cs.flatMap fun c => (byC.getD c []).map (f, ·)

/-- An `extern` that code in C of the project has: with all that is exported and that has its C name in such code. -/
def throughC (externs : List (Name × List String)) (exports : List (String × Name)) (words : Std.HashSet String) : List (Name × List Name) :=
  let called := (exports.filter fun (c, _) => words.contains c).map (·.2)
  if called.isEmpty then [] else (externs.filter fun (_, cs) => cs.any words.contains).map fun (f, _) => (f, called)

/-- Whether `reader` can get what `filler` put into a reference: what `initialize` runs goes there before anything reads it, and nobody knows when
another function does. So each one that does more than read counts. -/
def filled (uses : List (Name × Name × Bool)) : List (Name × Name) :=
  uses.filterMap fun (user, ref, onlyReads) => if onlyReads || user == ref then none else some (ref, user)

end Registered
