module

public import Ir.Group
public import Ir.Text
public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
# The exact rule: what code outside can run is only what gets there

A function that is used as a value can be called with anything only if it gets to code outside. All units that were read count as the project, and what was not read is
outside. No promise of a reader is needed, but for the two of `Rules`, `typed` and `funcs`.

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
/-- What a function of a library got in this unit. Its calls there share one box. -/
@[expose] def box (c : Call) : Name :=
  ⟨c.site.unit, boxWord, s!"{c.site.unit} {match c.callee with | .known f => f.text | .method _ m => m.text | .value _ => c.site.word ++ " " ++ c.site.text} box"⟩
/-- What a package keeps under this name. -/
@[expose] def keptBy (unit what : String) : Name := ⟨unit, boxWord, s!"{unit} {what} box"⟩
/-- What is in it, and what is in the objects there. -/
@[expose] def all (b : Name) : Name := b.sub "[*]"
/-- What is at a place, as a box. So calls that give the same share it. -/
@[expose] def ref (a : Name) : Name := ⟨a.unit, boxWord, s!"{a.text} box"⟩
/-- The box itself is here if it is more than texts and things of a library: a store through it has to reach the objects too. -/
@[expose] def full (b : Name) : Name := b.sub " if full"
/-- What the project stores at this path through a value that a library gave. Each object that got outside can have it there. One place, so it is not put into each. -/
@[expose] def far (f : String) : Name := ⟨"", "", s!"outside put {f}"⟩
/-- All of that, as a box. -/
@[expose] def farBox : Name := ⟨"", boxWord, "outside put box"⟩
/-- `lib` is here if this object got outside. -/
@[expose] def gone (o : Name) : Name := o.sub " got outside"
/-- What is in some box. What it leads to is said here once, and not for each box. -/
@[expose] def given : Name := ⟨"", "", "given"⟩
/-- What is stored at this part of an object that nobody knows, `any`. Only a `dark` step gives such a value, so each object of the project can be that one, also one that never
left it, and who reads this part of an object gets it too. A value that came from outside is no such one: it is `outside`, and what is stored through it is at `far`, which
only an object that got outside reads. So a reader must not say `dark` of what it knows to come from outside. -/
@[expose] def somewhere (path : String) : Name := ⟨"", "", s!"somewhere {path}"⟩
/-- And all of it, at any part. -/
@[expose] def someBox : Name := ⟨"", boxWord, "stored somewhere box"⟩

/-- A box with nothing in it that can run. A value of it is a library's own. -/
@[expose] def own : Name := ⟨"", boxWord, "its own box"⟩
example : own = strangeText := rfl
/-- The methods with this word of what got outside. -/
@[expose] def lentBy (word : String) : Name := ⟨"", word, s!"outside.{word}"⟩

/-- What code outside can have as a value of this type, if a reader says it: the receiver of a method that it calls. -/
@[expose] def valuesOf (t : String) : Name := ⟨"", "", s!"values of {t}"⟩

/-- Those of them that the reader says no library asks for. The project can call one all the same, on a value that it gets back from a library. -/
@[expose] def backBy (word : String) : Name := ⟨"", word, s!"back.{word}"⟩

/-- Who waits at a place. -/
inductive Act where
  | load (d : Name) (path : String)
  | store (s : Name) (path : String)
  | call (c : Call)
  | away (c : Call)                      -- the call can go to code that nobody gave. 
  | lent (c : Call)                      -- a method that is called on a value of a library: it can be one that got outside
  | out                                  -- code outside has it
  | ran (b : Name)                       -- a library has it in this box, and can run it
  | first                                -- some library has it
  | look (d : Name) (path : String)      -- this reads a part of an object that got outside
  | gain (b : Name)                      -- and this box has such an object
  | fill (s : Name)                      -- an object of a library gets this
  | dig (b : Name)                       -- code that finds methods by their name has it in this box
  | into (b : Name)                      -- a library has the address of this, and can write there what it has in this box
  | inside (b : Name)                    -- the same for the fields of what reflection finds here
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
  /-- Code outside knows an interface with this method, so it can call it. Who has the value but no such interface cannot. -/
  asks : Impl → Bool := fun _ => true
  /-- The reader says that no code outside asks for this method. Then a library does not run it, but it can give the value back, and the project calls it. -/
  unasked : Impl → Bool := fun _ => false
  /-- A value whose method is this function can stand where this method of an interface is called. Otherwise only the word of the method is compared, and a value that came back
  from outside is anything that got there, where many have a word such as `Close`. -/
  stands : Name → Name → Bool := fun _ _ => true
  /-- A part with this name only says how a row made an object of this program, such as what a prototype gave it. A value from outside gives itself for each name that is read, and has
  no such part. A promise of the rows: a part that code outside can fill, such as the entries of a map, is no such one. -/
  slot : String → Bool := fun _ => false
  /-- This function of a library finds methods by their name or number, with reflection, in what it gets. -/
  finds : Name → Bool := fun _ => false
  /-- And can find this one. -/
  shows : Impl → Bool := fun _ => true
  /-- A function of the project that is an object too stands beside itself as a function (`func`), at each place where the object is. Then an own object says nothing where a
  value is called. A promise of the reader for JavaScript: without it a call of such a function would be a wrong "no". -/
  funcs : Bool := false

/-- The functions of the project, and the methods of its types. -/
structure Code where
  fns : Name → List Fn
  methods : String → List Impl
  /-- Parts of objects that a step reads by name, with the object. -/
  parts : List (Name × String) := []
  /-- The paths that a store writes. -/
  paths : HashSet String := ∅
  /-- The places that something other than a store writes. -/
  writes : HashSet Name := ∅

/-- Something can be at this part of an object. Most parts that are read are never written, such as the methods of each thing in a list. Who leaves a value out of the units
before they come here, such as a text, has to leave the step that writes it: a part that a step writes is live, whatever it writes. -/
@[expose] def Code.live (K : Code) (o : Name) (f : String) : Bool := f == "[*]" || f == "" || K.paths.contains f || K.writes.contains (o.sub f)

/-- The names that a step or the end of a function reads. -/
@[expose] def reads (u : Unit) : List Name := u.fns.flatMap (·.outs) ++ u.steps.flatMap fun
  | .copy _ s => [s]
  | .load _ p _ => [p]
  | .store p _ s => [p, s]
  | .call c => (match c.callee with | .value p | .method p _ => [p] | .known _ => []) ++ c.args
  | _ => []
/-- The names that something other than a store writes. -/
@[expose] def writesOf (u : Unit) : List Name := u.fns.flatMap (·.params) ++ u.steps.flatMap fun
  | .is d _ | .copy d _ | .load d _ _ | .join d _ _ | .dark d _ => [d]
  | .call c => c.outs
  | .store .. => []
@[expose] def stored (us : List Unit) : HashSet String := HashSet.ofList (us.flatMap fun u => u.steps.filterMap fun | .store _ f _ => some f | _ => none)
/-- Each name that is an object and then a path that something is stored at. -/
@[expose] def partsOf (us : List Unit) : List (Name × String) :=
  let steps := us.flatMap (·.steps)
  let objects := HashSet.ofList (steps.filterMap fun | .is _ (.obj o _) => some o | _ => none)
  let paths := stored us
  let firsts := HashSet.ofList (paths.toList.filterMap (·.toList.head?))
  (HashSet.ofList (us.flatMap reads)).toList.flatMap fun n =>
    (if objects.contains n && paths.contains "" then [(n, "")] else []) ++
    let rec go (before : List Char) : List Char → List (Name × String)
      | [] => []
      | c :: cs =>
        let rest := go (c :: before) cs
        if firsts.contains c then
          let f := String.ofList (c :: cs)
          let o := { n with text := String.ofList before.reverse }
          if paths.contains f && objects.contains o then (o, f) :: rest else rest
        else rest
    go [] n.text.toList

/-- The code of these units. `mem_group` says that nothing is lost in it. -/
@[expose] def Code.of (us : List Unit) : Code :=
  let f := group (·.name) (us.flatMap (·.fns))
  let i := group (·.type) (us.flatMap (·.impls))
  { fns := fun n => f.getD n [], methods := fun t => i.getD t [], parts := partsOf us, paths := stored us, writes := HashSet.ofList (us.flatMap writesOf) }

variable (L : Rules) (K : Code)

/-- A box: a library can run what is in it, and what is in the objects there. -/
@[expose] def asBox (b : Name) : List Clause := [.on (all b) (.ran b)]
/-- What these functions give, if a library runs them, is a box: many boxes have the same value. -/
@[expose] def runs (r : Name) (fs : List Name) : List Clause :=
  asBox r ++ fs.flatMap fun f => .goes r.text f.text "a library gets it" :: (K.fns f).flatMap fun F => F.outs.map (.link · (all r))
/-- This value is in the box `b`, and leads to the box `r`. -/
@[expose] def inBox (b r : Name) (v : Val) : List Clause :=
  [.put (full b) (.obj b 0), .goes b.text r.text "", .link (full r) (all b), .put given v]
/-- The methods of a type. -/
@[expose] def methodsBox (t : String) : Name := ⟨"", boxWord, s!"methods of {t} box"⟩

/-- A library gets what is at `a`. -/
@[expose] def useRef (a : Name) : List Clause :=
  let b := ref a
  [.link a outside, .link a (all b)] ++ asBox b

/-- A library finds what it can in this box. -/
@[expose] def digBox (b : Name) : List Clause := [.on (all b) (.dig b), .link (all someBox) (all b), .link (all farBox) (all b)]

/-- What code of somebody else gets if a method is called on its value, where the type says whose method runs: the other arguments. The same place can have values of the
project too, and the method of the library is not called on those. In JavaScript a function of a library can be at a part of any object, and then it gets this object. -/
@[expose] def _root_.Ir.Call.handed (c : Call) : Call := match c.callee, c.args with
  | .method p _, a :: as => if a = p then { c with args := as } else c
  | _, _ => c

/-- A call of code that nobody gave. `f`: its name, if it has one. -/
@[expose] def ext (c : Call) (f : Option Name) : List Clause :=
  let b := box c
  let as := c.args.filter (·.text != "")
  let made := if f.any (L.dark ·.text) then Val.any else .obj own 0
  let boxes := match f with
    | none => []
    | some f => (if L.forgets f.text then [] else [keptBy f.unit "kept"]) ++ (L.opens f.text).map (keptBy f.unit)
  as.flatMap (fun a => .link (full (ref a)) (all b) :: useRef a) ++ c.outs.map (.put · made) ++ c.outs.map (.link (full b) ·) ++ .goes c.site.word b.text "" :: asBox b ++
  boxes.flatMap (fun k => .put (all b) (.obj k 0) :: asBox k) ++
  (match c.callee with
    | .known m | .method _ m => if L.finds m then let k := keptBy m.unit "finds"; as.map (.link · (all k)) ++ .goes b.text k.text "" :: asBox k ++ digBox k else []
    | .value _ => []) ++
  match f with
  | none => []
  | some f =>
    (if f.text.startsWith "set " then as.map (fun a => .link (full (ref a)) (all (keptBy f.unit f.text))) else []) ++
    if L.forgets f.text then [] else as.map (fun a => .on a (.into b)) ++ as.map (fun a => .on a (.inside (keptBy f.unit "kept"))) ++
    if f.text.startsWith "(" then match as with | a :: r => r.map fun x => .on a (.fill x) | [] => []
    else if c.outs.isEmpty then as.map (fun a => .link (full (ref a)) (all (keptBy f.unit "kept"))) else []

/-- Who has no name is nobody. -/
@[expose] def pairs (as bs : List Name) : List Clause := (as.zip bs).filterMap fun (a, b) => if a.text = "" ∨ b.text = "" then none else some (.link a b)

/-- The call goes to `f`. -/
@[expose] def goTo (c : Call) (f : Name) : List Clause :=
  match K.fns f with
  | [] => ext L c (some f)
  | Fs => .goes c.site.word f.text "" :: Fs.flatMap fun F => pairs c.args F.params ++ pairs F.outs c.outs

/-- The methods of a type that code outside can run. What a library does with its own ones, which have the steps of a row, is not seen here. -/
@[expose] def seen (t : String) : List Impl := (K.methods t).filter fun i => !L.inside i.fn

/-- To read, write, ask for or delete a part of an object is no call of a method: `get size`. What runs for it has a type, or a row says it. -/
@[expose] def ofPart (c : Call) : Bool := match c.callee with | .method _ m => ["get ", "set ", "has ", "delete "].any (m.word.startsWith ·) | _ => false

/-- This function can be the one that the call means. -/
@[expose] def means (c : Call) (f : Name) : Bool := match c.callee with | .method _ m => L.stands m f | _ => true

@[expose] def ofValue (c : Call) : Bool := match c.callee with | .value _ => true | _ => false

/-- **The table.** -/
@[expose] def react (w : Act) (v : Val) : List Clause :=
  match w, v with
  | .load d _, .any => [.put d .any]
  | .load d f, .obj o n => if o = outside ∨ Name.isBox o = true then (if L.slot f = true then [] else [.put d v]) else if Name.closed o f = true then [] else ((parts f n).filter (K.live o)).flatMap fun x => .link (o.sub x) d :: if K.paths.contains x then [.link (somewhere x) d, .on (gone o) (.look d x)] else []
  | .load .., _ => []
  | .store s f, .any => [.link s outside, .link s (somewhere f), .link s (all someBox)] ++ asBox someBox -- the place is not known, and what gets there is
  | .store s f, .obj o _ =>
    if o = own then [.link s outside] else if o = outside ∨ Name.isBox o = true then
      (if o = outside then [] else [.link s (all o)]) ++ [.link s outside, .link s (far f), .link s (all farBox)] ++ asBox farBox
    else if Name.closed o f = true then [] else [.link s (o.sub f)]
  | .store .., _ => []
  | .call c, .any => .goes c.site.word "?" s!"{c.site.text} calls something that is not known" :: .on (all own) (.away c) :: c.outs.map (.put · .any)
  | .call c, .obj o _ => if (L.typed = true ∨ ofPart c = true ∨ L.funcs = true ∧ ofValue c = true) ∧ o ≠ outside ∧ Name.isBox o = false then [] else .on (all own) (.away c) :: -- an object of the project is called by its type
      if o = outside then c.outs.map (.put · v) ++ match c.callee with
        | .value _ => [.goes c.site.word "?" s!"{c.site.text} calls a function that the library gives"]
        | .method _ m => [.on (lentBy m.word) (.lent c)]
        | .known _ => []
      else if o = own then [] else if Name.isBox o = true then .put (all (box c)) v :: (match c.callee with | .method _ m => [.on (backBy m.word) (.lent c)] | _ => []) else [] -- a method is called on what the library got
  | .call c, .func f => match c.callee with | .value _ => goTo L K c f | _ => []
  | .call c, .inst t => match c.callee with | .method _ m => ((K.methods t).filter (·.word == m.word)).flatMap fun i => if means L c i.fn = true then goTo L K c i.fn else [] | _ => []
  | .call _, _ => []
  | .away c, v => if v = lib then ext L (if L.typed = true then c.handed else c) none else []
  | .lent c, .func f => if means L c f = true then .goes c.site.word f.text "a value of a library has it" :: (K.fns f).flatMap fun F => (F.params.drop 1).map (.put · lib) ++ F.outs.map (.link · outside) else []
  | .lent _, _ => []
  | .out, .func f => (K.fns f).flatMap fun F => F.params.map (.put · lib) ++ F.outs.map (.link · outside)
  | .out, .inst t => ((seen L K t).filter L.unasked).map (fun i => .put (backBy i.word) (.func i.fn)) ++ (seen L K t).flatMap fun i => .put (lentBy i.word) (.func i.fn) :: (K.fns i.fn).flatMap fun F =>
      (F.params.take 1).map (.put · v) ++ (F.params.take 1).map (.link (valuesOf t) ·) ++ if L.asks i then (F.params.drop 1).map (.put · lib) ++ F.outs.map (.link · outside) else []
  | .out, .obj o n => if o = outside then [] else if Name.isBox o = true then [.link (all o) outside] else .put (gone o) lib :: (("{*}" :: parts "[*]" n).filter (K.live o)).map fun x => .link (o.sub x) outside
  | .out, _ => []
  | .ran b, .text _ | .ran b, .mix _ => []
  | .ran b, .any => [.put (full b) (.obj b 0), .goes b.text "?" "gives a library something that is not known"]
  | .ran b, .func f => inBox b (ref f) v
  | .ran b, .inst t => inBox b (methodsBox t) v
  | .ran b, .obj o _ => if o = own then [] else .put (full b) (.obj b 0) ::
      if o = outside then [] else if Name.isBox o = true then [.goes b.text o.text ""] else [.link (full (ref o)) (all b), .put given v]
  | .first, .func f => runs K (ref f) [f]
  | .first, .inst t => runs K (methodsBox t) (((seen L K t).filter L.asks).map (·.fn))
  | .first, .obj o n => let b := ref o -- each object is a box once, so a box that leads to it does not copy what is in it
      asBox b ++ .link (full someBox) (all b) :: .on (gone o) (.gain b) :: (("" :: "{*}" :: parts "[*]" n).filter (K.live o)).map fun x => .link (o.sub x) (all b)
  | .first, _ => []
  | .look d f, .obj _ _ => [.link (far f) d]
  | .look .., _ => []
  | .gain b, .obj _ _ => [.link (full farBox) (all b)]
  | .gain _, _ => []
  | .fill s, .obj o _ => if o = outside ∨ o = own then [] else [.link s (o.sub "[*]")]
  | .fill _, _ => []
  | .dig b, .obj o n => if o = outside ∨ o = own then [] else if Name.isBox o = true then [.link (all o) (all b)] else
      (("" :: "{*}" :: parts "[*]" n).filter (K.live o)).map fun x => .link (o.sub x) (all b)
  | .dig b, .func f => (K.fns f).flatMap fun F => F.outs.map (.link · (all b))
  | .dig b, .inst t => ((seen L K t).filter L.shows).flatMap fun i => .goes b.text i.fn.text "a library finds it by its name" :: (K.fns i.fn).flatMap fun F =>
      (F.params.drop 1).map (.put · lib) ++ F.outs.flatMap fun o => [.link o outside, .link o (all b)]
  | .dig _, _ => []
  | .into b, .obj o _ => if o = outside ∨ Name.isBox o = true ∨ Name.closed o "" = true then [] else [.link (full b) (o.sub "")]
  | .into _, _ => []
  | .inside b, .obj o _ => if o.word == viewWord then [.link (full b) (o.sub " fields")] else []
  | .inside _, _ => []

/-- What a step says. -/
@[expose] def ofStep : Step → List Clause
  | .is d v => if v.words then [] else [.put d v]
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
  .on outside .out :: .put outside lib :: .put (all own) lib :: .on given .first :: K.parts.flatMap (fun (o, f) => [.link (somewhere f) (o.sub f), .on (gone o) (.look (o.sub f) f)]) ++ us.flatMap fun u => (u.fns.filter L.api).map (fun F => .put outside (.func F.name)) ++ u.steps.flatMap (ofStep L K)

/-- **What can happen**, if only what gets outside can be called from there. -/
inductive Only (us : List Unit) : Clause → Prop
  | start {x} : x ∈ start L K us → Only us x
  | react {p w v x} : Only us (.on p w) → Only us (.put p v) → x ∈ react L K w v → Only us x
  | link {a q v} : Only us (.link a q) → Only us (.put a v) → Only us (.put q v)

/-! ### An answer, and its check -/

/-- Numbers, each with one more, in a row if they are few. If they are more, it is a table: a number is at its own place or soon after it, and 0 is nobody. -/
structure Bag where
  size : Nat := 0
  at' : Array Nat := #[]
  deriving Inhabited

namespace Bag
@[expose] def small : Nat := 12
/-- Looks at `k` and at what comes after it. -/
@[expose] def look (a : Array Nat) (k : Nat) (i : Nat) : Nat → Bool
  | 0 => false
  | f + 1 => match a[i]? with
    | none => look a k 0 f
    | some x => x == k || (x != 0 && look a k (i + 1) f)
@[expose] def spot (a : Array Nat) (k : Nat) : Nat := (k * 0x9E3779B1 >>> 7) % a.size
@[expose] def has (b : Bag) (k : Nat) : Bool := if b.at'.size ≤ small then b.at'.contains (k + 1) else look b.at' (k + 1) (spot b.at' k) (b.at'.size + 1)
@[expose] def list (b : Bag) : List Nat := b.at'.toList.filterMap fun x => if x = 0 then none else some (x - 1)
theorem look_mem {a : Array Nat} {k} : ∀ f i, look a k i f = true → k ∈ a := by
  intro f; induction f with
  | zero => intro i h; simp [look] at h
  | succ f ih =>
    intro i h; simp only [look] at h
    split at h
    · exact ih _ h
    · rename_i x e
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
      rcases h with rfl | h
      · exact Array.mem_of_getElem? e
      · exact ih _ h.2
theorem has_list {b : Bag} {k} (h : b.has k = true) : k ∈ b.list := by
  have : k + 1 ∈ b.at' := by
    unfold has at h; split at h
    · simpa using h
    · exact look_mem _ _ h
  exact List.mem_filterMap.2 ⟨k + 1, by simpa using this, by simp⟩

/-- Where a number that is not there can be put. -/
partial def free (a : Array Nat) (i : Nat) : Nat := if i ≥ a.size then free a 0 else if a[i]! == 0 then i else free a (i + 1)
def place (a : Array Nat) (k : Nat) : Array Nat := a.set! (free a (spot a k)) (k + 1)
/-- For one that is not there. -/
def add (b : Bag) (k : Nat) : Bag :=
  let { size, at' } := b
  if at'.size ≤ small && size < small then { size := size + 1, at' := at'.push (k + 1) }
  else if at'.size ≤ small || size * 3 ≥ at'.size * 2 then
    { size := size + 1, at' := place (at'.foldl (fun t x => if x == 0 then t else place t (x - 1)) (Array.replicate (size * 3) 0)) k }
  else { size := size + 1, at' := place at' k }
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
    simp [at', Array.getElem?_eq_none (Nat.le_of_not_lt n), Bag.has, Bag.small] at e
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

/-! ### What the library is believed to do

`L.asks`, `L.finds` and `L.shows` are what a reader says of code outside. What that code really does is `A`, `F` and `M`, which nobody here knows. The promise is that it
does no more than the reader says, and it stands in the statement. `L.stands` is the same for the language: what really can stand behind a method of an interface is `H`. -/

/-- The same rules for a library that asks for these methods, finds methods with reflection in these functions, and finds these, and a language in which these can stand behind a method. -/
@[expose] def Rules.really (L : Rules) (A : Impl → Bool) (F : Name → Bool) (M : Impl → Bool) (H : Name → Name → Bool) : Rules := { L with asks := A, finds := F, shows := M, stands := H }

variable {L K} {A : Impl → Bool} {F : Name → Bool} {M : Impl → Bool} {H : Name → Name → Bool}

section Less
variable (ha : ∀ i, A i = true → L.asks i = true) (hf : ∀ f, F f = true → L.finds f = true) (hm : ∀ i, M i = true → L.shows i = true) (hh : ∀ m f, H m f = true → L.stands m f = true)

theorem more {p q : Prop} [Decidable p] [Decidable q] {a : List Clause} {x} (f : p → q) (h : x ∈ if p then a else []) : x ∈ if q then a else [] := by
  split at h
  · rename_i y; rw [ite_eq_left (f y)]; exact h
  · cases h

include hf in
theorem ext_less {c f x} (h : x ∈ ext (L.really A F M H) c f) : x ∈ ext L c f := by
  simp only [ext, Rules.really, List.mem_append] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (.inl h)
  · refine .inl (.inr ?_)
    split at h
    · exact more (hf _) h
    · exact more (hf _) h
    · cases h
  · exact .inr h

include hf in
theorem goTo_less {c f x} (h : x ∈ goTo (L.really A F M H) K c f) : x ∈ goTo L K c f := by
  unfold goTo at h ⊢; split at h
  · exact ext_less hf h
  · exact h

theorem real (hh : ∀ m f, H m f = true → L.stands m f = true) {c f} (y : means (L.really A F M H) c f = true) : means L c f = true := by
  simp only [means, Rules.really] at y ⊢; split at y
  · exact hh _ _ y
  · rfl

include ha hf hm hh in
theorem react_less {w v x} (h : x ∈ react (L.really A F M H) K w v) : x ∈ react L K w v := by
  have sub {p q : Impl → Bool} (l : List Impl) (h : ∀ i, p i = true → q i = true) : ∀ i ∈ l.filter p, i ∈ l.filter q := fun i hi => by
    rw [List.mem_filter] at hi ⊢; exact ⟨hi.1, h _ hi.2⟩
  cases w with
  | call c =>
    cases v with
    | func f => simp only [react] at h ⊢; split at h <;> first | exact goTo_less hf h | exact h
    | inst t =>
      simp only [react] at h ⊢; split at h
      · rw [List.mem_flatMap] at h ⊢; obtain ⟨i, hi, h⟩ := h; refine ⟨i, hi, ?_⟩; split at h
        · rename_i y; rw [ite_eq_left (real hh y)]; exact goTo_less hf h
        · cases h
      · exact h
    | _ => exact h
  | lent c =>
    cases v with
    | func f =>
      simp only [react] at h ⊢
      exact more (real hh) h
    | _ => exact h
  | away c =>
    simp only [react] at h ⊢; split at h
    · rename_i y; rw [ite_eq_left y]; exact ext_less hf h
    · cases h
  | out =>
    cases v with
    | inst t =>
      simp only [react] at h ⊢
      rw [List.mem_append] at h ⊢
      refine h.imp id fun h => ?_
      rw [List.mem_flatMap] at h ⊢
      obtain ⟨i, hi, h⟩ := h
      refine ⟨i, hi, ?_⟩
      rcases List.mem_cons.1 h with h | h
      · exact List.mem_cons.2 (.inl h)
      · refine List.mem_cons.2 (.inr ?_)
        rw [List.mem_flatMap] at h ⊢; obtain ⟨G, hG, h⟩ := h; refine ⟨G, hG, ?_⟩
        rw [List.mem_append] at h ⊢
        rcases h with h | h
        · exact .inl h
        · refine .inr ?_
          exact more (ha _) h
    | _ => exact h
  | first =>
    cases v with
    | inst t =>
      simp only [react, runs, List.mem_append, List.mem_flatMap, List.mem_map] at h ⊢
      rcases h with h | ⟨f, ⟨i, hi, e⟩, h⟩
      · exact .inl h
      · exact .inr ⟨f, ⟨i, sub _ ha i hi, e⟩, h⟩
    | _ => exact h
  | dig b =>
    cases v with
    | inst t =>
      simp only [react] at h ⊢
      rw [List.mem_flatMap] at h ⊢; obtain ⟨i, hi, h⟩ := h
      exact ⟨i, sub _ hm i hi, h⟩
    | _ => exact h
  | _ => cases v <;> exact h

include ha hf hm hh in
theorem only_less {us x} (o : Only (L.really A F M H) K us x) : Only L K us x := by
  induction o with
  | start h =>
    refine .start ?_
    simp only [start, List.mem_append, List.mem_cons, List.mem_flatMap] at h ⊢
    rcases h with h | ⟨u, hu, h⟩
    · exact .inl h
    · refine .inr ⟨u, hu, ?_⟩
      rcases h with h | ⟨s, hs, h⟩
      · exact .inl h
      · refine .inr ⟨s, hs, ?_⟩
        cases s with
        | call c => simp only [ofStep] at h ⊢; split at h <;> first | exact goTo_less hf h | exact h
        | _ => exact h
  | react _ _ h i1 i2 => exact .react i1 i2 (react_less ha hf hm hh h)
  | link _ _ i1 i2 => exact .link i1 i2
end Less

/-- **What can happen is in an answer that is closed**, if code outside asks for no other method than the reader says, and finds none with reflection where the reader
says that it does not, and if nothing else stands behind a method of an interface than `L.stands` says. -/
theorem really_found {S : Ans} {us : List Unit} (asks : ∀ i, A i = true → L.asks i = true) (finds : ∀ f, F f = true → L.finds f = true)
    (shown : ∀ i, M i = true → L.shows i = true) (stands : ∀ m f, H m f = true → L.stands m f = true) (h : closed L K S us = true) {x} (o : Only (L.really A F M H) K us x) : S.Has x = true :=
  only_found L K h (only_less asks finds shown stands o)

/-- info: 'Ir.Only.really_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms really_found

end Ir.Only
