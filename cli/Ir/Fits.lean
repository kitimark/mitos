module

public import Ir.Basic
public import Std.Data.HashMap

public section

/-!
# Which method can stand behind a method of an interface, by its form

In Go a type has an interface if it has the methods, and no source says so. The interface and the type can be in two packages that know nothing of each other, so no
reader of one package sees the pair. A reader says what each type `has` and what each interface `asks` for, as references with the signature in place of a line, and
the pairs are made here. In a signature, `?` is a type parameter, which can be any type.
-/

namespace Ir.Fits
open Std

/-- Two signatures can be one. With a type parameter in one of them nobody compares further. -/
def same (a b : String) : Bool := a == b || a.contains '?' || b.contains '?'

/-- What each thing that refers with this word has: the method, by its word, with its signature. -/
def table (us : List Unit) (how : String) : HashMap Name (List (Name × String)) :=
  us.foldl (init := ∅) fun t u => u.refs.foldl (init := t) fun t r =>
    if r.how == how then t.alter r.src fun o => let ms := o.getD []; some (if ms.contains (r.dst, r.at') then ms else (r.dst, r.at') :: ms) else t

/-- The method of an interface, and the method of a type that has all that the interface asks for. -/
def pairs (us : List Unit) : List (Name × Name) := Id.run do
  let has := table us "has"
  let mut byWord : HashMap String (List Name) := ∅
  for (t, ms) in has do for (m, _) in ms do byWord := byWord.alter m.word fun o => some (t :: o.getD [])
  let mut out : HashSet (Name × Name) := ∅
  for (_, asks) in table us "asks" do
    -- Only a type with the rarest of these methods can fit.
    let few := asks.foldl (init := (none : Option (List Name))) fun o (m, _) => let ts := byWord.getD m.word []; match o with | some us => if ts.length < us.length then some ts else o | none => some ts
    for t in few.getD [] do
      let ms := has.getD t []
      let found := asks.map fun (m, s) => (ms.find? fun (n, r) => n.word == m.word && same s r).map fun (n, _) => (m, n)
      if found.all Option.isSome then out := out.insertMany (found.filterMap id)
  return out.toList.filter fun (m, n) => m != n

/-- The pairs as references, in place of what they are made of. They are in the first unit: a pair is of no single one. -/
def join (us : List Unit) : List Unit :=
  let new := (pairs us).map fun (m, n) => ({ src := m, dst := n, how := "can-be", at' := "" } : Ref)
  (us.map fun u => { u with refs := u.refs.filter fun r => r.how != "has" && r.how != "asks" }).zipIdx.map fun (u, i) => if i == 0 then { u with refs := new ++ u.refs } else u

end Ir.Fits
