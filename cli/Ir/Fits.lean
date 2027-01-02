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

/-- A place that `gives` a type to a library, as references to those of its methods that a library asks for. -/
def given (has : HashMap Name (List (Name × String))) (want : HashMap String (List (String × String))) (r : Ref) : List Ref :=
  match if r.how == "gives" then has[r.dst]? else none with
  | none => [r]
  | some ms => (ms.filter fun (m, s) => (want.getD m.word []).any fun (_, a) => same a s).map fun (m, _) => { r with dst := m }

/-- The pairs as references, in place of what they are made of. They are in the first unit: a pair is of no single one. -/
def join (us : List Unit) : List Unit :=
  -- The two tables are made here, once. A function that made them and gave back another one would make them for each reference.
  let given := given (table us "has") (group (·.1) (us.flatMap (·.asks)))
  let new := (pairs us).map fun (m, n) => ({ src := m, dst := n, how := "can-be", at' := "" } : Ref)
  (us.map fun u => { u with refs := (u.refs.filter fun r => r.how != "has" && r.how != "asks" && r.how != "form").flatMap given }).zipIdx.map fun (u, i) => if i == 0 then { u with refs := new ++ u.refs } else u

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

/-- Whether the reader says that it has each type of this unit, with each of its methods. If a package does not compile or a module could not be loaded, it says that something
can be anywhere in the unit, and then a type that nobody saw can be there. In Go a package that imports a broken one is broken too. -/
def whole (u : Unit) : Bool := u.gaps.all (·.src.text != "")

/-- The pairs that `Rules.stands` rules out, from what each interface `asks` for: the method of an interface, and a function that is never behind it. Go lets a value
stand at an interface only if its type has each of these methods. The method of an interface has the name of the interface that declares it, `(io.Writer).Write`. If no
unit says what that one asks for, or the signature of a method is not known, nothing is ruled out. A type inside of a function is declared with its place,
`p.I@a.go:3:7`, and its methods have no place, `(p.I).Run`. So nobody knows here which `p.I` has that method, and a name that is also declared inside of a function
rules nothing out either. A method that a row calls has to be one that a library `asks` for.
And each unit has to be `whole`: a type that nobody saw can have a method of any type that it embeds, and fit. -/
def never (us : List Unit) : HashSet (Name × Name) := if !us.all whole then ∅ else
  let form : HashMap Name String := us.foldl (init := ∅) fun t u => u.refs.foldl (init := t) fun t r => if r.how == "has" then t.insert r.dst r.at' else t
  let said := table us "asks"
  let inside := said.fold (init := (∅ : HashSet String)) fun m i _ => match i.text.splitOn "@" with
    | [_] => m
    | ps => m.insertMany ((List.range ps.length).map fun n => "@".intercalate (ps.take n))
  let asks : HashMap String (List (String × String)) := said.fold (init := ∅) fun t i ms => if inside.contains i.text then t else t.insert i.text (ms.map fun (m, s) => (m.word, s))
  let impls := us.flatMap (·.impls)
  let has := group (·.type) impls
  let types := group (·.fn) impls
  let fits (want : List (String × String)) (t : String) : Bool :=
    let ms := has.getD t []
    want.all fun (w, s) => ms.any fun i => i.word == w && (form[i.fn]?.map (same s)).getD true
  -- Each pair that can be asked for, once.
  let asked := HashSet.ofList (us.flatMap fun u => u.steps.filterMap fun | .call { callee := .method _ m, .. } => some m | _ => none)
  let byWord := group (·.word) impls
  let wanted := group (·.1) (us.flatMap (·.asks))
  asked.fold (init := ∅) fun no m =>
    match asks[((m.text.dropPrefix "(").dropSuffix s!").{m.word}").copy]? with
    -- A row calls a method by its word alone, as the library does through an interface. So it has to be one that a library asks for.
    -- A word that no library asks for is one of the rows, and says nothing.
    | none => match if m.unit == "" && m.text == m.word then wanted[m.word]? else none with
      | none => no
      | some forms => (byWord.getD m.word []).foldl (init := no) fun no i => match form[i.fn]? with
        | some h => if forms.any fun (_, a) => same a h then no else no.insert (m, i.fn)
        | none => no
    | some want =>
      let (_, no) := (byWord.getD m.word []).foldl (init := ((∅ : HashMap String Bool), no)) fun (known, no) i =>
        if no.contains (m, i.fn) then (known, no) else
        let (known, yes) := (types.getD i.fn []).foldl (init := (known, false)) fun (known, yes) j =>
          if yes then (known, yes) else match known[j.type]? with
            | some b => (known, b)
            | none => let b := fits want j.type; (known.insert j.type b, b)
        (known, if yes then no else no.insert (m, i.fn))
      no

/-- These rules know what code outside can call. -/
def _root_.Ir.Only.Rules.with' (L : Only.Rules) (us : List Unit) : Only.Rules := let (asks, finds, shows) := outside us; let no := never us; { L with asks, finds, shows, unasked := fun i => !asks i, stands := fun m f => !no.contains (m, f) }

/-- **Code that was not read whole rules nothing out**: with one such unit each method can stand behind each method of an interface, as if nobody asked for the form. -/
theorem stands_open {L : Only.Rules} {us : List Unit} {u : Unit} (hu : u ∈ us) (h : whole u = false) (m f : Name) : (L.with' us).stands m f = true := by
  have : us.all whole = false := List.all_eq_false.2 ⟨u, hu, by simp [h]⟩
  simp [Only.Rules.with', never, this]

/-- info: 'Ir.Fits.stands_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stands_open

end Ir.Fits
