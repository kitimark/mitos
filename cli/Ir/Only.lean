module

public import Ir.Check
public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# The exact rule: what code outside can run is only what gets there

`Holds` says that each function that is used as a value can be called with anything. Here that is so only for what gets to code outside of the project. The whole
project has to be read, and then no promise of a reader is needed.

The meaning is one table, `react`: what follows if a value gets to a place where somebody waits for it. `Only` is all that follows. `Closed` looks at an
answer, and `only_found` says that an answer that is closed has everything. The solver uses the same table, and nobody trusts it.

Texts are left out: no text is a function.

Assumed, and not said by a row: code outside writes into an object of the project only what `react` says: what it got at the same call, or what a store of the
project puts there.
-/

set_option linter.unusedVariables false

namespace Ir.Only
open Std

/-- A value of the code outside. It can lead to all that got outside. -/
def outside : Name := ⟨"", "", "outside"⟩
@[expose] def lib : Val := .obj outside 0

/-- Objects that stand for all that a library got, at one call or for good. The word is none of a source. -/
@[expose] def boxWord : String := " box"
@[expose] def Name.isBox (o : Name) : Bool := o.word == boxWord
/-- An object that is no variable and no list: what reflection finds in a value, or any struct of a type. So no step of the project reads or writes `[*]` of it, or
itself. A reader gives it this word. With many values in one interface, all lists of a program would meet there. -/
@[expose] def viewWord : String := " view"
@[expose] def Name.closed (o : Name) (path : String) : Bool := o.word == viewWord && (path == "" || path == "[*]")
/-- What the library got at this call. -/
@[expose] def box (c : Call) : Name := ⟨c.site.unit, boxWord, s!"{c.site.word} {c.site.text} {(c.outs.head?.getD default).text} box"⟩
/-- What a function of a library got in this unit, at all calls. What it gives back can be that. With one for each call, an `error` of a large program could be
any of thousands, and each in each other one. -/
@[expose] def made (c : Call) : Name := match c.callee with
  | .known f => ⟨f.unit, boxWord, s!"{f.unit} gives box"⟩
  | .method _ m => ⟨m.unit, boxWord, s!"{m.unit} gives box"⟩
  | .value _ => box c
/-- What a package keeps under this name. -/
@[expose] def keptBy (unit what : String) : Name := ⟨unit, boxWord, s!"{unit} {what} box"⟩
@[expose] def all (b : Name) : Name := b.sub "[*]"
/-- An object of the project is a box too, once a library has it. So what is in it is looked at once, whoever has it. -/
@[expose] def asBox (o : Name) : Name := if Name.isBox o = true then o else ⟨o.unit, boxWord, o.text ++ " box"⟩
/-- And so is what a function gives to a library that runs it. -/
@[expose] def gives (f : Name) : Name := ⟨f.unit, boxWord, f.text ++ " gives box"⟩
/-- The objects and the boxes in a box. -/
@[expose] def kids (b : Name) : Name := b.sub " boxes"
/-- What in it has a method with this word, and for no word what can be called. Most of what is in a box does not fit. -/
@[expose] def fitting (b : Name) (word : String) : Name := b.sub s!" .{word}"
/-- What the project stores at this part of an object that a library gave. It can be one of its own that got outside, so each of them has this box there. -/
@[expose] def lentTo (path : String) : Name := ⟨"", boxWord, s!"stored at {path} box"⟩
/-- Each object that the project makes. -/
@[expose] def each : Name := ⟨"", "", "each object"⟩

/-- What is stored at this part of an object that nobody knows. Each object of the project can be that one. -/
@[expose] def somewhere (path : String) : Name := ⟨"", "", s!"somewhere {path}"⟩

/-- Only `lib` is here. -/
@[expose] def there : Name := ⟨"", "", "the code outside"⟩
/-- The methods with this word of what got outside. -/
@[expose] def lentBy (word : String) : Name := ⟨"", word, s!"outside.{word}"⟩

/-- Who waits at a place. -/
inductive Act where
  | load (d : Name) (path : String)
  | store (s : Name) (path : String)
  | lend (path : String)                 -- an object that is outside can have what somebody stored there
  | blind (path : String)                -- a store through something that is not known
  | call (c : Call)
  | away (c : Call)                      -- the call can go to code that nobody gave. 
  | lent (c : Call)                      -- a method that is called on a value of a library: it can be one that got outside
  | out                                  -- code outside has it
  | ran (b : Name)                       -- a library has it in this box, and can run it
  | fill (s : Name)                      -- an object of a library gets this
  | nest (word : String) (to : Name)     -- what fits in the boxes here goes there
  deriving DecidableEq, Hashable, Repr, Inhabited

inductive Clause where
  | put (p : Name) (v : Val)
  | link (a q : Name)                    -- all that is at a is at q
  | on (p : Name) (w : Act)
  | goes (src to : String) (why : String)   -- the function, or the box, leads there. `?`: to something that is not known
  deriving DecidableEq, Hashable, Repr

/-- What a person says of a language and its library. -/
structure Rules where
  /-- Functions that code outside can call by name. -/
  api : Fn → Bool := fun _ => false
  /-- These functions keep nothing. -/
  forgets : String → Bool := fun _ => false
  /-- What these give is not known: they make a value from a type. -/
  dark : String → Bool := fun _ => false
  /-- A call of this can run what these got. -/
  opens : String → List String := fun _ => []
  /-- A function of a library that has the steps of a row. -/
  inside : Name → Bool := fun _ => false
  /-- Each object of the project that a method is called on stands beside its type (`inst`), and no object of it is a function. Then the object itself says
  nothing at a call. A promise of the reader: without it a method of a library on an object of the project would be a wrong "no". -/
  typed : Bool := false

/-- The functions of the project, and the methods of its types. -/
structure Code where
  fns : Name → List Fn
  methods : String → List Impl

/-- The code of these units. `mem_group` says that nothing is lost in it. -/
@[expose] def Code.of (us : List Unit) : Code :=
  let f := group (·.name) (us.flatMap (·.fns))
  let i := group (·.type) (us.flatMap (·.impls))
  { fns := fun n => f.getD n [], methods := fun t => i.getD t [] }

variable (L : Rules) (K : Code)

/-- A library can run what is in it, and what is in the objects there. -/
@[expose] def useBox (b : Name) : List Clause := [.on (all b) (.ran b)]

/-- A call of code that nobody gave. `f`: its name, if it has one. -/
@[expose] def ext (c : Call) (f : Option Name) : List Clause :=
  let b := box c
  let as := ((match c.callee with | .value p => [p] | _ => []) ++ c.args).filter (·.text != "")
  let made := if f.any (L.dark ·.text) then Val.any else .obj (made c) 0
  let boxes := match f with
    | none => []
    | some f => (if L.forgets f.text then [] else [keptBy f.unit "kept"]) ++ (L.opens f.text).map (keptBy f.unit)
  as.flatMap (fun a => [.link a outside, .link a (all b)]) ++ (if c.outs.isEmpty then [] else .link (all b) (all (Only.made c)) :: useBox (Only.made c)) ++ c.outs.map (.put · made) ++ .goes c.site.word b.text "" :: useBox b ++
  boxes.flatMap (fun k => .put (all b) (.obj k 0) :: useBox k) ++
  match f with
  | none => []
  | some f =>
    (if f.text.startsWith "set " then as.map (.link · (all (keptBy f.unit f.text))) else []) ++
    if L.forgets f.text then [] else
    if f.text.startsWith "(" then match as with | a :: r => r.map fun x => .on a (.fill x) | [] => []
    else if c.outs.isEmpty then as.map (.link · (all (keptBy f.unit "kept"))) else []

/-- Who has no name is nobody. -/
@[expose] def pairs (as bs : List Name) : List Clause := (as.zip bs).filterMap fun (a, b) => if a.text = "" ∨ b.text = "" then none else some (.link a b)

/-- The call goes to `f`. -/
@[expose] def goTo (c : Call) (f : Name) : List Clause :=
  match K.fns f with
  | [] => ext L c (some f)
  | Fs => .goes c.site.word f.text "" :: Fs.flatMap fun F => pairs c.args F.params ++ pairs F.outs c.outs

/-- The methods of a type that code outside can run. What a library does with its own ones, which have the steps of a row, is not seen here. -/
@[expose] def seen (t : String) : List Impl := (K.methods t).filter fun i => !L.inside i.fn

/-- What fits in the box `o`, and in the boxes there, goes to `q`. -/
@[expose] def into (o : Name) (word : String) (q : Name) : List Clause :=
  [.link (fitting o word) q, .link (fitting o " any") q, .on (kids o) (.nest word (fitting o word))]
/-- The box `b` has what these places have. -/
@[expose] def holds (b : Name) (v : Val) (k : Name) (ps : List Name) : List Clause := .goes b.text k.text "" :: .put (kids b) v :: ps.map (.on · (.ran k))
/-- A library that has the function `f` in the box `b` can run it, and gets what it gives. -/
@[expose] def lends (b f : Name) : List Clause :=
  .goes b.text f.text "a library gets it" :: match ((K.fns f).flatMap (·.outs)).filter (·.text != "") with
    | [] => []
    | os => holds b (.obj (gives f) 0) (gives f) os
/-- A call of what is in a box. The callee has one more place, for what fits in all its boxes. -/
@[expose] def asked (c : Call) (o p : Name) (word : String) : List Clause := .on (fitting p word) (.call c) :: into o word (fitting p word)

/-- To read, write, ask for or delete a part of an object is no call of a method: `get size`. What runs for it has a type, or a row says it. -/
@[expose] def ofPart (c : Call) : Bool := match c.callee with | .method _ m => ["get ", "set ", "has ", "delete "].any (m.word.startsWith ·) | _ => false

/-- **The table.** -/
@[expose] def react (w : Act) (v : Val) : List Clause :=
  match w, v with
  | .load d _, .any => [.put d .any]
  | .load d f, .obj o n => if o = outside ∨ Name.isBox o = true then [.put d v] else if Name.closed o f = true then [] else (parts f n).map fun x => .link (o.sub x) d
  | .load .., _ => []
  | .store s f, .any => [.link s outside, .link s (somewhere f), .on each (.blind f)] -- the place is not known, and what gets there is
  | .store s f, .obj o _ => -- through what a library gives: into each object that got outside, as one value
    if o = outside ∨ Name.isBox o = true then
      (if o = outside then [] else [.link s (all o)]) ++ .link s outside :: .link s (all (lentTo f)) :: .on outside (.lend f) :: useBox (lentTo f)
    else if Name.closed o f = true then [] else [.link s (o.sub f)]
  | .store .., _ => []
  | .lend f, .obj o _ => if o = outside ∨ Name.isBox o = true ∨ Name.closed o f = true then [] else [.put (o.sub f) (.obj (lentTo f) 0)]
  | .lend .., _ => []
  | .blind f, .obj o _ => if Name.closed o f = true then [] else [.link (somewhere f) (o.sub f)]
  | .blind _, _ => []
  | .call c, .any => .goes c.site.word "?" s!"{c.site.text} calls something that is not known" :: .on there (.away c) :: c.outs.map (.put · .any)
  | .call c, .obj o _ => if (L.typed = true ∨ ofPart c = true) ∧ o ≠ outside ∧ Name.isBox o = false then [] else .on there (.away c) :: -- an object of the project is called by its type
      if o = outside then c.outs.map (.put · v) ++ match c.callee with
        | .value _ => [.goes c.site.word "?" s!"{c.site.text} calls a function that the library gives"]
        | .method _ m => [.on (lentBy m.word) (.lent c)]
        | .known _ => []
      else if Name.isBox o = true then match c.callee with
        | .method _ m => c.outs.map (.put · lib) ++ [.on (lentBy m.word) (.lent c)]
        | .value p => asked c o p ""
        | .known _ => [] else []
  | .call c, .func f => match c.callee with | .value _ => goTo L K c f | _ => []
  | .call c, .inst t => match c.callee with | .method _ m => ((K.methods t).filter (·.word == m.word)).flatMap fun i => goTo L K c i.fn | _ => []
  | .call _, _ => []
  | .away c, v => if v = lib then ext L c none else []
  | .lent c, .func f => [.goes c.site.word f.text "a value of a library has it"]
  | .lent _, _ => []
  | .out, .func f => (K.fns f).flatMap fun F => F.params.map (.put · lib) ++ F.outs.map (.link · outside)
  | .out, .inst t => (seen L K t).flatMap fun i => .put (lentBy i.word) (.func i.fn) :: (K.fns i.fn).flatMap fun F =>
      (F.params.take 1).map (.put · v) ++ (F.params.drop 1).map (.put · lib) ++ F.outs.map (.link · outside)
  | .out, .obj o n => if o = outside then [] else ("{*}" :: parts "[*]" n).map fun x => .link (o.sub x) outside
  | .out, _ => []
  | .ran b, .func f => .put (fitting b "") v :: lends K b f
  | .ran b, .inst t => (seen L K t).flatMap fun i => .put (fitting b i.word) v :: lends K b i.fn
  | .ran b, .obj o n => if o = outside then [] else holds b v (asBox o) (if Name.isBox o = true then [all o] else ("" :: "{*}" :: parts "[*]" n).map (o.sub ·))
  | .ran b, .any => [.put (fitting b " any") v, .goes b.text "?" "gives a library something that is not known"]
  | .ran _, _ => []
  | .fill s, .obj o _ => if o = outside then [] else [.link s (o.sub "[*]")]
  | .fill _, _ => []
  | .nest m q, .obj o _ => into (asBox o) m q
  | .nest .., _ => []

/-- What a step says. -/
@[expose] def ofStep : Step → List Clause
  | .is d v => if v.words then [] else .put d v :: match v with | .obj .. => [.put each v] | _ => []
  | .copy d s => [.link s d]
  | .load d p f => [.on p (.load d f)]
  | .store p f s => [.on p (.store s f)]
  | .dark d _ => [.put d .any]
  | .join .. => []
  | .call c => match c.callee with
    | .known f => goTo L K c f
    | .value p => [.on p (.call c)]
    | .method p m => [.goes c.site.word m.text "", .on p (.call c)]

@[expose] def start (us : List Unit) : List Clause :=
  .on outside .out :: .put outside lib :: .put there lib :: us.flatMap fun u => (u.fns.filter L.api).map (fun F => .put outside (.func F.name)) ++ u.steps.flatMap (ofStep L K)

/-- **What can happen**, if only what gets outside can be called from there. -/
inductive Only (us : List Unit) : Clause → Prop
  | start {x} : x ∈ start L K us → Only us x
  | react {p w v x} : Only us (.on p w) → Only us (.put p v) → x ∈ react L K w v → Only us x
  | link {a q v} : Only us (.link a q) → Only us (.put a v) → Only us (.put q v)

/-! ### An answer, and its check -/

/-- Numbers. The form with a table is only for many. -/
structure Bag where
  few : Array Nat := #[]
  many : HashSet Nat := ∅
  deriving Inhabited

namespace Bag
@[expose] def has (b : Bag) (k : Nat) : Bool := if b.many.isEmpty then b.few.contains k else b.many.contains k
@[expose] def list (b : Bag) : List Nat := if b.many.isEmpty then b.few.toList else b.many.toList
theorem has_list {b : Bag} {k} (h : b.has k = true) : k ∈ b.list := by
  unfold has at h; unfold list; split at h <;> rename_i e <;> simp only [e]
  · simpa using h
  · simpa using h
def size (b : Bag) : Nat := if b.many.isEmpty then b.few.size else b.many.size
def add (b : Bag) (k : Nat) : Bag :=
  let { few, many } := b
  if many.isEmpty then if few.size < 12 then { few := few.push k, many } else { few := #[], many := few.foldl (·.insert ·) (many.insert k) }
  else { few, many := many.insert k }
end Bag

/-- Each place has a number, and places that lead to each other have the same one. -/
structure Ans where
  place : HashMap Name Nat
  valId : HashMap Val Nat
  val : Array Val
  actId : HashMap Act Nat
  act : Array Act
  vals : Array Bag
  acts : Array Bag
  to : Array Bag
  goes : HashSet (String × String × String)
  deriving Inhabited

@[expose] def at' (bs : Array Bag) (i : Nat) : Bag := bs[i]?.getD {}

@[expose] def Ans.Has (S : Ans) : Clause → Bool
  | .put p v => match S.place[p]?, S.valId[v]? with | some i, some k => (at' S.vals i).has k | _, _ => false
  | .link a q => match S.place[a]?, S.place[q]? with | some i, some j => i == j || (at' S.to i).has j | _, _ => false
  | .on p w => match S.place[p]?, S.actId[w]? with | some i, some k => (at' S.acts i).has k | _, _ => false
  | .goes a b w => S.goes.contains (a, b, w)

/-- Nothing follows from this answer that is not in it. -/
@[expose] def closed (S : Ans) (us : List Unit) : Bool :=
  (start L K us).all S.Has &&
  S.valId.toList.all (fun x => S.val[x.2]? == some x.1) && S.actId.toList.all (fun x => S.act[x.2]? == some x.1) &&
  (List.range S.vals.size).all fun i =>
    let vs := (at' S.vals i).list
    (at' S.acts i).list.all (fun w => match S.act[w]? with
      | none => true
      | some w => vs.all fun v => match S.val[v]? with | none => true | some v => (react L K w v).all S.Has) &&
    (at' S.to i).list.all fun j => let to := at' S.vals j; vs.all to.has

/-- **What can happen is in an answer that is closed.** -/
theorem only_found {S : Ans} {us : List Unit} (h : closed L K S us = true) {x} (o : Only L K us x) : S.Has x = true := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h0, hv⟩, ha⟩, h⟩ := h
  have small {i k} (e : (at' S.vals i).has k = true) : i < S.vals.size := by
    apply Classical.byContradiction; intro n
    simp [at', Array.getElem?_eq_none (Nat.le_of_not_lt n), Bag.has] at e
  induction o with
  | start h => exact h0 _ h
  | @react p w v x _ _ hx i1 i2 =>
    simp only [Ans.Has] at i1 i2
    split at i1 <;> try cases i1
    split at i2 <;> try cases i2
    rename_i i k e1 e2 _ _ i' k' e3 e4
    obtain rfl : i = i' := by rw [e1] at e3; exact Option.some.inj e3
    have a := ha (w, k) (HashMap.mem_toList_iff_getElem?_eq_some.2 e2)
    have b := hv (v, k') (HashMap.mem_toList_iff_getElem?_eq_some.2 e4)
    simp only [beq_iff_eq] at a b
    have := (h i (small i2)).1 k (Bag.has_list i1)
    simp only [a, List.all_eq_true] at this
    have := this k' (Bag.has_list i2)
    simp only [b, List.all_eq_true] at this
    exact this _ hx
  | @link a q v _ _ i1 i2 =>
    simp only [Ans.Has] at i1 i2 ⊢
    split at i1 <;> try cases i1
    split at i2 <;> try cases i2
    rename_i i j e1 e2 _ _ i' k' e3 e4
    obtain rfl : i = i' := by rw [e1] at e3; exact Option.some.inj e3
    rw [e2, e4]; simp only [Bool.or_eq_true, beq_iff_eq] at i1 ⊢
    rcases i1 with rfl | i1
    · exact i2
    · exact (h i (small i2)).2 j (Bag.has_list i1) k' (Bag.has_list i2)

/-- info: 'Ir.Only.only_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms only_found

end Ir.Only
