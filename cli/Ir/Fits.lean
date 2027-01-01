module

public import Ir.Only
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

/-- The parts of `(a, b)(c)`: each parameter with a 0 and each result with a 1. None for a `?` that stands for all of it. -/
def pieces (s : String) : Option (List (Nat × String)) :=
  let rec go (deep list : Nat) (now : List Char) (out : List (Nat × String)) : List Char → List (Nat × String)
    | [] => out.reverse
    | c :: cs =>
      let done := if now.isEmpty then out else (list, String.ofList now.reverse) :: out
      if (c == ')' || c == ']' || c == '}') && deep == 1 then go 0 (list + 1) [] done cs
      else if c == ',' && deep == 1 then go 1 list [] done cs
      else if c == ' ' && now.isEmpty then go deep list now out cs
      else if c == '(' && deep == 0 then go 1 list [] out cs
      else go (if "([{".contains c then deep + 1 else if ")]}".contains c then deep - 1 else deep) list (if deep == 0 then now else c :: now) out cs
  if s.startsWith "(" then some (go 0 0 [] [] s.toList) else none

/-- Two signatures can be one. A part with a `?` in it can be any type, such as a type parameter. -/
def same (a b : String) : Bool := a == b || (a.contains '?' || b.contains '?') && match pieces a, pieces b with
  | some x, some y => x.length == y.length && (x.zip y).all fun ((i, a), (j, b)) => i == j && (a == b || a.contains '?' || b.contains '?')
  | _, _ => true

#guard same "(?)(bool)" "(int)(bool)" && !same "(?)()" "(context.Context, *p.T)(*p.R, error)" && !same "(?)()" "()(int)" && same "?" "(a)(b)" && same "(map[K]?, func(a, b)(c))()" "(x, func(a, b)(c))()"
#guard !same "(?)(bool)" "(int)(string)" && !same "(?, func(a, b)(c))()" "(x, func(a)(c))()" && same "(int, []?)...()" "(int, []string)...()" && pieces "(a, map[b]c)(d)" == some [(0, "a"), (0, "map[b]c"), (1, "d")]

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

/-! ### What code outside can call

Go's linker leaves out a method if nobody can call it, and this is its rule: code calls a method of a value through an interface that has one with this word and this
signature, or it finds the method with reflection, and then only one that starts with a capital letter. -/

/-- `Rules.asks`, `finds` and `shows`, from what the units say of the code outside. A reader that says nothing of it makes each method one that can be
called, and so is a method whose signature no reader says, such as one of another language. -/
def outside (us : List Unit) : (Impl → Bool) × (Name → Bool) × (Impl → Bool) :=
  let asks := us.flatMap (·.asks)
  let finds := HashSet.ofList (us.flatMap (·.finds))
  let find (f : Name) := finds.contains f.text || finds.contains f.unit
  if asks.isEmpty then (fun _ => true, find, fun _ => true) else
    let want := group (·.1) asks
    let form : HashMap Name String := us.foldl (init := ∅) fun t u => u.refs.foldl (init := t) fun t r => if r.how == "has" then t.insert r.dst r.at' else t
    (fun i => match form[i.fn]? with | some h => (want.getD i.word []).any fun (_, a) => same a h | none => true, find, fun i => i.word.toList.head?.any Char.isUpper)

/-- These rules know what code outside can call. -/
def _root_.Ir.Only.Rules.with' (L : Only.Rules) (us : List Unit) : Only.Rules := let (asks, finds, shows) := outside us; { L with asks, finds, shows, unasked := fun i => !asks i }

end Ir.Fits
