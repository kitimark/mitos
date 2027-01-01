module

public import Ir.Found

public section

/-!
# Rows: what a function of a library does

A row is data. It says in the steps of the core what a function of a library does with what it gets and gives, so the meaning, the solver and the check cover it
as they cover the code of the project. `Unit.withRows` puts the steps of the row in place of each call, with places of its own for each call: what two calls of
`new Map()` make are two objects.

A person reads each row, and one program that runs shows it (`Ir/Rows/programs`). `Promise.withRows` says that the rows keep what a reader promises. So `found`
holds for a program with them.
-/

namespace Ir.Rows
open Ir

/-- What a library gives by a name that only a run knows. It can be each function of the program. -/
def byItsName : String := "a function by its name"

/-- A part of a text that is there only if it has a text. Any other part without one is not known. -/
def ifAny : String := " if any"

/-- What stands before a name that a comment of generated code writes with dots, as `shop.Orders.Get`. -/
def dotted : String := "rpc "

/-- A place that the row can write. -/
inductive Own where
  | out (i : Nat)                        -- result `i` of the call
  | its (s : String)                     -- a place of this call
  | par (f : String) (i : Nat)           -- parameter `i` of the function `f` that the library makes here
  | res (f : String) (i : Nat)           -- what that function gives
  deriving Repr, DecidableEq

inductive At where
  | arg (i : Nat)                        -- argument `i`. Where a language has a receiver, that is 0
  | from (i : Nat)                       -- each argument from `i` on
  | own (p : Own)
  | there (place : Name)                 -- a place that is the same for the whole program, by the name that the reader gives it
  deriving Repr, DecidableEq

/-- A part of an object. -/
inductive Part where
  | fix (path : String)
  /-- The entry with this name, in a table whose entries have `pre` in front. -/
  | named (pre name : String)
  /-- The entry of a table with this key. All entries of one table have the word `pre` in front. -/
  | key (pre : String) (k : At)
  /-- The part of an object of JavaScript with this name. -/
  | prop (k : At)
  deriving Repr, DecidableEq

inductive Do where
  | put (d : Own) (s : At)
  /-- What is at `s`, if argument `i` is not given. -/
  | without (i : Nat) (d : Own) (s : At)
  /-- And the same if it is given. -/
  | given (i : Nat) (d : Own) (s : At)
  | text (d : Own) (s : String)
  /-- A text with a part that is not known between each two pieces. -/
  | words (d : Own) (pieces : List String)
  | make (d : Own) (o : String)          -- a new object with this name
  /-- The object with this name that the whole program has once: what a library keeps in a variable of its own. -/
  | shared (d : Own) (o : String)
  | foreign (d : Own)                    -- a value of the code outside, such as a request
  | give (d : Own) (f : String)          -- the function `f` of this row
  | load (d : Own) (p : At) (at' : Part)
  | store (p : At) (at' : Part) (s : At)
  | join (d : Own) (a b : At)
  | dark (d : Own) (why : String)        -- nobody knows what is there
  | call (f : At) (args : List At) (outs : List Own)
  | method (p : At) (word : String) (args : List At) (outs : List Own)
  /-- A fact of a protocol, for the rules of `Protocol`: `sends HTTP`. No library and no language is in it. -/
  | tell (what : String) (args : List At)
  deriving Repr, DecidableEq

/-- A function that the library makes and hands out, such as `resolve` of a promise. It sees all places of its call. -/
structure Made where
  name : String
  params : Nat
  outs : Nat := 1
  body : List Do
  deriving Repr

structure Row where
  /-- As the reader writes it, with the import path: `(*sync.Once).Do`. -/
  callee : String
  /-- Who calls it has this word in the source. -/
  word : String
  /-- The versions of the library for which somebody read the code: from the first on, and before the second. Empty: all with this import path. -/
  since : String := ""
  before : String := ""
  body : List Do := []
  made : List Made := []
  /-- The row says only a part, so the call stays too. -/
  more : Bool := false
  /-- How many parameters and results it has if it is used as a value. -/
  arity : Nat := 6
  results : Nat := 1
  deriving Repr

@[expose] def Row.dos (r : Row) : List Do := r.body ++ r.made.flatMap (·.body)
@[expose] def Do.stores : Do → Bool | .store .. => true | _ => false
@[expose] def Do.tells : Do → List String | .tell w _ => [w] | _ => []
@[expose] def Do.static : Do → List String | .tell w _ => [w] | .method _ w _ _ => [w] | _ => []
/-- Words that a unit has if it has a call with this row. -/
@[expose] def Row.adds (r : Row) : List String := (if r.dos.any (·.stores) then [storeWord] else []) ++ r.dos.flatMap (·.tells)

/-- The names of what runs if a part of an object is read or written. -/
@[expose] def isPart (w : String) : Bool := ["get ", "set ", "has ", "delete "].any (w.startsWith ·)
/-- It stores nothing, tells nothing, and runs only what reads and writes parts. -/
@[expose] def Row.quiet (r : Row) : Bool := r.dos.all fun | .store .. | .tell .. => false | .method _ w _ _ => isPart w | _ => true

/-! ### The steps of a row at one call -/

structure Here where
  unit : String
  /-- The number of the step in its unit. -/
  nr : Nat
  line : String
  args : List Name
  outs : List Name
  /-- The text in a place, if it has one and only one. -/
  text : Name → Option String

/-- No reader begins a name with this sign. -/
def sign : String := "‹"
@[expose] def marked (n : Name) : Bool := n.text.toList.head? == some '‹'
@[expose] def Here.its (h : Here) (s : String) : Name := ⟨h.unit, "", "‹" ++ (h.unit ++ (" " ++ (toString h.nr ++ ("› " ++ s))))⟩

@[expose] def Here.own (h : Here) : Own → Name
  | .out i => h.outs[i]?.getD ⟨h.unit, "", ""⟩
  | .its s => h.its s
  | .par f i => h.its (f ++ ("(" ++ (toString i ++ ")")))
  | .res f i => h.its (f ++ (" result " ++ toString i))
@[expose] def Here.at' (h : Here) : At → List Name
  | .arg i => h.args[i]?.toList
  | .from i => h.args.drop i
  | .own p => [h.own p]
  | .there n => [n]
/-- A place without a text leads nowhere. -/
@[expose] def real (n : Name) : Bool := n.text != ""
@[expose] def Here.all (h : Here) (a : At) : List Name := (h.at' a).filter real
/-- The arguments of a call. `from` stands for all of them. -/
@[expose] def Here.given (h : Here) : At → List Name
  | .from i => h.args.drop i
  | a => [(h.at' a).head?.getD ⟨"", "", ""⟩]

/-- `0`, `17`: the form of a number in a list. -/
def isIndex (s : String) : Bool := s == "0" || s.length < 10 && s.toList.head?.any (fun c => '1' ≤ c && c ≤ '9') && s.all Char.isDigit

@[expose] def Here.known (h : Here) (k : At) : Option String := (h.all k).head?.bind h.text
/-- The paths that a store to this part writes. What reads a part that it does not know looks at the one for all. -/
@[expose] def Here.into (h : Here) : Part → List String
  | .fix p => [p]
  | .named pre n => [pre ++ "." ++ n, pre ++ "*"]
  | .key pre k => match h.known k with | some s => [pre ++ "." ++ s, pre ++ "*"] | none => [pre ++ "?", pre ++ "*"]
  | .prop k => match h.known k with
    | some s => if isIndex s then ["[" ++ s ++ "]", "[*]"] else ["." ++ s, "{*}"]
    | none => ["{?}", "{*}", "[?]", "[*]"]
@[expose] def Here.out (h : Here) : Part → List String
  | .fix p => [p]
  | .named pre n => [pre ++ "." ++ n, pre ++ "?"]
  | .key pre k => match h.known k with | some s => [pre ++ "." ++ s, pre ++ "?"] | none => [pre ++ "*"]
  | .prop k => match h.known k with
    | some s => if isIndex s then ["[" ++ s ++ "]", "[?]"] else ["." ++ s, "{?}"]
    | none => ["{*}", "[*]"]

/-- The function that stands for a fact of a protocol. It runs nothing. -/
@[expose] def factUnit : String := "‹facts›"
@[expose] def fact (what : String) : Name := ⟨factUnit, what, what⟩
/-- The unit with all of them. -/
def facts (rs : List Row) : Unit :=
  { name := factUnit, impls := [], steps := [], fns := (rs.flatMap fun r => r.dos.flatMap (·.tells)).eraseDups.map fun w => { name := fact w, line := "", method := false, params := [], outs := [] } }

/-- `who`: the function in which these steps run. -/
@[expose] def Here.steps (h : Here) (who : String) : Do → List Step
  | .put d s => if real (h.own d) then (h.all s).map (.copy (h.own d)) else []
  | .without i d s => if real (h.own d) && !(h.args[i]?.any real) then (h.all s).map (.copy (h.own d)) else []
  | .given i d s => if real (h.own d) && h.args[i]?.any real then (h.all s).map (.copy (h.own d)) else []
  | .text d s => if real (h.own d) then [.is (h.own d) (.text s)] else []
  | .words d s => if real (h.own d) then [.is (h.own d) (.mix s)] else []
  | .make d o => if real (h.own d) then [.is (h.own d) (.obj (h.its o) 0)] else []
  | .shared d o => if real (h.own d) then [.is (h.own d) (.obj ⟨"", "", "‹shared› " ++ o⟩ 0)] else []
  | .foreign d => if real (h.own d) then [.is (h.own d) (.obj ⟨"", "", "outside"⟩ 0)] else []
  | .give d f => if real (h.own d) then [.is (h.own d) (.func (h.its f))] else []
  | .load d p x => if real (h.own d) then (h.all p).flatMap fun a => (h.out x).map fun f => .load (h.own d) a f else []
  | .store p x s => (h.all p).flatMap fun a => (h.into x).flatMap fun f => (h.all s).map fun v => .store a f v
  | .join d a b => if real (h.own d) then (h.all a).flatMap fun x => (h.all b).map fun y => .join (h.own d) x y else []
  | .dark d w => if real (h.own d) then [.dark (h.own d) w] else []
  | .call f as os => (h.all f).map fun p => .call ⟨⟨h.unit, who, h.line⟩, .value p, as.flatMap h.given, os.map h.own⟩
  | .method p w as os => (h.all p).map fun p => .call ⟨⟨h.unit, who, h.line⟩, .method p ⟨"", w, w⟩, as.flatMap h.given, os.map h.own⟩
  | .tell w as => [.call ⟨⟨h.unit, who, h.line⟩, .known (fact w), as.flatMap h.given, []⟩]

@[expose] def Here.fn (h : Here) (m : Made) : Fn :=
  { name := h.its m.name, line := h.line, method := false
    params := (List.range m.params).map fun i => h.own (.par m.name i), outs := (List.range m.outs).map fun i => h.own (.res m.name i) }

@[expose] def Row.at' (r : Row) (h : Here) (who : String) : List Step × List Fn :=
  (r.body.flatMap (h.steps who) ++ r.made.flatMap fun m => m.body.flatMap (h.steps (h.its m.name).text), r.made.map h.fn)

/-- Where the reader puts what the type of a result says. It counts only if no row says more. -/
@[expose] def byType (o : Name) : Name := o.sub " by its type"

/-- A table that is made once. A function that gives a function would make it again for each question. So does a structure with one field that is a function, since the compiler
takes the one for the other. The second field keeps them apart. -/
structure Once (α β : Type) where
  ask : α → β
  apart : Nat

structure Env where
  find : Name → Option Row
  text : Name → Option String
  /-- Is there something by the type of this place? -/
  typed : Name → Bool

@[expose] def Callee.name : Callee → Option Name | .known f => some f | .method _ m => some m | .value _ => none

/-- The place that a step of a row writes. -/
@[expose] def Do.dest : Do → List Own
  | .put d _ | .without _ d _ | .given _ d _ | .text d _ | .words d _ | .make d _ | .shared d _ | .foreign d | .give d _ | .load d _ _ | .join d _ _ | .dark d _ => [d]
  | .call _ _ os | .method _ _ _ os => os
  | .store .. | .tell .. => []
@[expose] def Row.says (r : Row) (i : Nat) : Bool := r.dos.any fun d => d.dest.contains (.out i)
/-- A result of which the row says nothing is what its type says, or something of the library. -/
@[expose] def unsaid (E : Env) (r : Row) (c : Call) : List Step :=
  (c.outs.zipIdx.filter fun (o, i) => real o && !r.says i).map fun (o, _) => if E.typed o then .copy o (byType o) else .is o (.obj ⟨"", "", "outside"⟩ 0)

/-- A call for which no row says all. -/
@[expose] def leave (E : Env) (c : Call) : List Step :=
  if c.outs.any E.typed then
    let as := c.outs.map fun o => Step.copy o (byType o)
    -- To read a part of a library runs nothing that is known here.
    if c.callee.static.any (·.startsWith "get ") then as else .call { c with outs := [] } :: as
  else [.call c]

@[expose] def growOne (E : Env) (u : String) (s : Step) (nr : Nat) : List Step × List Fn :=
  match s with
  | .call c => match (Callee.name c.callee).bind E.find with
    | some r =>
      let x := r.at' ⟨u, nr, c.site.text, c.args, c.outs, E.text⟩ c.site.word
      ((if r.more then leave E c else unsaid E r c) ++ x.1, x.2)
    | none => (leave E c, [])
  | .is d (.func f) => match E.find f with
    | some r => -- a function of a library as a value: it gets a body here, if the row says all
      if r.more then ([s], []) else
      let h : Here := ⟨u, nr, "", [], [], E.text⟩
      let ps := (List.range r.arity).map fun i => h.own (.par "it" i)
      let os := (List.range r.results).map fun i => h.own (.res "it" i)
      let x := r.at' { h with args := ps, outs := os } (h.its "it").text
      (.is d (.func (h.its "it")) :: x.1, ⟨h.its "it", "", false, ps, os⟩ :: x.2)
    | none => ([s], [])
  | s => ([s], [])

/-- The text that a place of this unit surely has: one step writes it, also through copies. -/
def textOf (u : Unit) : Once Name (Option String) :=
  let writers := group (·.1) (u.steps.flatMap fun (s : Step) => match s with
    | .call c => c.outs.map fun o => (o, Step.dark o "")
    | .is d _ | .copy d _ | .load d _ _ | .join d _ _ | .dark d _ => [(d, s)]
    | .store .. => ([] : List (Name × Step)))
  let rec go : Nat → Name → Option String
    | 0, _ => none
    | n + 1, p => if p.unit != u.name || p.word != "" then none else match writers.getD p [] with
      | [(_, .is _ (.text s))] => some s
      | [(_, .copy _ s)] => go n s
      | _ => none
  ⟨go 8, 0⟩

def typedIn (u : Unit) : Once Name Bool :=
  let t := group Name.text ((u.steps.flatMap fun (s : Step) => match s with | .is d _ | .copy d _ => [d] | _ => []).filter (·.text.endsWith " by its type"))
  ⟨fun o => real o && !(t.getD (byType o).text []).isEmpty, 0⟩

@[expose] def grownWith (E : Env) (u : Unit) : Unit :=
  let xs := u.steps.zipIdx.map fun (s, i) => growOne E u.name s i
  { u with steps := xs.flatMap (·.1), fns := u.fns ++ xs.flatMap (·.2) }

@[expose] def _root_.Ir.Unit.withRows (find : Name → Option Row) (u : Unit) : Unit := grownWith (let (t, y) := (textOf u, typedIn u); ⟨find, t.ask, y.ask⟩) u
@[expose] def _root_.Ir.World.withRows (find : Name → Option Row) (rs : List Row) (W : World) : World :=
  { units := W.units.map (·.withRows find), words := fun u w => W.words u w ∨ ∃ r ∈ rs, w ∈ r.adds ∧ W.words u r.word }
@[expose] def _root_.Ir.Read.withRows (find : Name → Option Row) (rs : List Row) (R : Read) : Read :=
  { R with units := R.units.map (·.withRows find), having := fun w => R.having w ++ (rs.filter (·.adds.contains w)).flatMap fun r => R.having r.word }

/-- A method with this word of a type of the project only. A row asks for it if it says itself what the types of the library do (`methods` in `All.lean`). -/
def ofProject (word : String) : String := word ++ " of the project"

/-- The rows by their names, each name asked once. A function that the project itself has is never one of a library. -/
def table (rs : List Row) (canon : Name → String) (own : String → Bool) : Once Name (Option Row) :=
  let t := group (·.callee) rs
  ⟨fun n => if own n.unit then none else (t.getD (canon n) []).head?, 0⟩

theorem table_mem {rs canon own n r} (h : (table rs canon own).ask n = some r) : r ∈ rs := by
  simp only [table] at h; split at h
  · cases h
  · exact ((mem_group _ _ _ _).1 (List.mem_of_head? h)).1

/-! ### The rows keep the promise -/

section Proof
variable {h : Here}

theorem marked_its (s : String) : marked (h.its s) = true := by simp [marked, Here.its]

theorem own_at (p : Own) (hr : real (h.own p) = true) : h.own p ∈ h.outs ∨ ((h.own p).unit = h.unit ∧ (h.own p).word = "") := by
  cases p with
  | out i =>
    simp only [Here.own] at hr ⊢
    cases e : h.outs[i]? with
    | none => simp [e, real] at hr
    | some o => exact .inl (by simpa using List.mem_of_getElem? e)
  | _ => exact .inr ⟨rfl, rfl⟩

/-- What a step of a row can be. -/
structure Fine (h : Here) (r : Row) (s : Step) : Prop where
  into : ∀ x ∈ (match s with | .is d _ | .copy d _ | .load d _ _ | .join d _ _ | .dark d _ => [d] | .call c => c.outs | .store .. => []),
    x ∈ h.outs ∨ (x.unit = h.unit ∧ x.word = "")
  func : ∀ d f, s = .is d (.func f) → f.unit = h.unit ∧ f.word = ""
  inst : ∀ d t, s ≠ .is d (.inst t)
  store : ∀ p f x, s = .store p f x → storeWord ∈ r.adds
  known : ∀ c f, s = .call c → c.callee = .known f → f.word ∈ r.dos.flatMap (·.tells)
  static : ∀ c t, s = .call c → c.callee.static = some t → t ∈ r.dos.flatMap (·.static)

/-- A result that is not asked for has no text, and it is a place of this unit. -/
theorem own_any (p : Own) : h.own p ∈ h.outs ∨ ((h.own p).unit = h.unit ∧ (h.own p).word = "") := by
  cases p with
  | out i =>
    simp only [Here.own]
    cases e : h.outs[i]? with
    | none => exact .inr ⟨rfl, rfl⟩
    | some o => exact .inl (by simpa using List.mem_of_getElem? e)
  | _ => exact .inr ⟨rfl, rfl⟩

theorem fine {r : Row} {who : String} {d : Do} (hd : d ∈ r.dos) {s} (hs : s ∈ h.steps who d) : Fine h r s := by
  have st : ∀ w ∈ d.static, w ∈ r.dos.flatMap (·.static) := fun w hw => List.mem_flatMap.2 ⟨d, hd, hw⟩
  cases d <;> simp only [Here.steps] at hs
  case put d a =>
    split at hs <;> simp only [List.mem_map, List.not_mem_nil] at hs
    obtain ⟨a, -, rfl⟩ := hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case without i d a =>
    split at hs <;> simp only [List.mem_map, List.not_mem_nil] at hs
    obtain ⟨a, -, rfl⟩ := hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case given i d a =>
    split at hs <;> simp only [List.mem_map, List.not_mem_nil] at hs
    obtain ⟨a, -, rfl⟩ := hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case words d a =>
    split at hs <;> simp only [List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case text d a =>
    split at hs <;> simp only [List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case make d a =>
    split at hs <;> simp only [List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case shared d a =>
    split at hs <;> simp only [List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case foreign d =>
    split at hs <;> simp only [List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case give d a =>
    split at hs <;> simp only [List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact ⟨by simpa using own_any d, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl⟩, by simp, by simp, by simp, by simp⟩
  case load d p x =>
    split at hs <;> simp only [List.mem_flatMap, List.mem_map, List.not_mem_nil] at hs
    obtain ⟨a, -, f, -, rfl⟩ := hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case store p x v =>
    simp only [List.mem_flatMap, List.mem_map] at hs
    obtain ⟨a, -, f, -, v, -, rfl⟩ := hs
    refine ⟨by simp, by simp, by simp, fun _ _ _ _ => ?_, by simp, by simp⟩
    have : r.dos.any (·.stores) = true := List.any_eq_true.2 ⟨_, hd, rfl⟩
    simp [Row.adds, this]
  case join d a b =>
    split at hs <;> simp only [List.mem_flatMap, List.mem_map, List.not_mem_nil] at hs
    obtain ⟨a, -, f, -, rfl⟩ := hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case dark d a =>
    split at hs <;> simp only [List.mem_singleton, List.not_mem_nil] at hs
    subst hs; exact ⟨by simpa using own_any d, by simp, by simp, by simp, by simp, by simp⟩
  case call f as os =>
    simp only [List.mem_map] at hs; obtain ⟨p, -, rfl⟩ := hs
    refine ⟨?_, by simp, by simp, by simp, by rintro _ _ ⟨⟩ e; simp at e, by rintro _ _ ⟨⟩ e; simp [Callee.static] at e⟩
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨o, -, rfl⟩ := hx; exact own_any o
  case method p w as os =>
    simp only [List.mem_map] at hs; obtain ⟨p, -, rfl⟩ := hs
    refine ⟨?_, by simp, by simp, by simp, by rintro _ _ ⟨⟩ e; simp at e, ?_⟩
    · intro x hx; simp only [List.mem_map] at hx; obtain ⟨o, -, rfl⟩ := hx; exact own_any o
    · rintro _ _ ⟨⟩ e; simp only [Callee.static, Option.some.injEq] at e; subst e; exact st _ (by simp [Do.static])
  case tell w as =>
    simp only [List.mem_singleton] at hs; subst hs
    refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
    · rintro _ _ ⟨⟩ e; simp only [Callee.known.injEq] at e; subst e
      exact List.mem_flatMap.2 ⟨_, hd, by simp [Do.tells, fact]⟩
    · rintro _ _ ⟨⟩ e; simp only [Callee.static, Option.some.injEq] at e; subst e; exact st _ (by simp [Do.static, fact])

theorem Row.fine_at {r : Row} {who s} (hs : s ∈ (r.at' h who).1) : Fine h r s := by
  simp only [Row.at', List.mem_append, List.mem_flatMap] at hs
  rcases hs with ⟨d, hd, hs⟩ | ⟨m, hm, d, hd, hs⟩
  · exact fine (List.mem_append_left _ hd) hs
  · exact fine (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, hm, hd⟩)) hs

theorem quiet_adds {r : Row} (q : r.quiet = true) : r.adds = [] := by
  have q := List.all_eq_true.1 q
  have a : r.dos.any (·.stores) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
    have := q d hd; cases d <;> simp_all [Do.stores]
  have b : r.dos.flatMap (·.tells) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro d hd; have := q d hd; cases d <;> simp_all [Do.tells]
  simp [Row.adds, a, b]
theorem quiet_static {r : Row} (q : r.quiet = true) {w} (h : w ∈ r.dos.flatMap (·.static)) : isPart w = true := by
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 h
  have := List.all_eq_true.1 q d hd
  cases d <;> simp_all [Do.static]

/-- What a function of a row is. -/
structure FineFn (u : String) (F : Fn) : Prop where
  unit : F.name.unit = u
  mark : marked F.name = true
  params : ∀ q ∈ F.params, q.unit = F.name.unit ∧ q.word = F.name.word

theorem Row.fineFn_at {r : Row} {who F} (hF : F ∈ (r.at' h who).2) : FineFn h.unit F := by
  simp only [Row.at', List.mem_map] at hF
  obtain ⟨m, -, rfl⟩ := hF
  refine ⟨rfl, marked_its _, fun q hq => ?_⟩
  simp only [Here.fn, List.mem_map] at hq; obtain ⟨i, -, rfl⟩ := hq; exact ⟨rfl, rfl⟩
end Proof

/-- What the reader promises about the names of a library. -/
structure Named (find : Name → Option Row) (rs : List Row) (W : World) : Prop where
  /-- A row that is not in the list, such as one for each name of a part, adds no word. -/
  rows : ∀ n r, find n = some r → r ∈ rs ∨ r.quiet = true
  /-- Who calls a function of a library writes its word, and who uses it as a value. -/
  called : ∀ u ∈ W.units, ∀ c, .call c ∈ u.steps → ∀ n, Callee.name c.callee = some n → ∀ r, find n = some r → r ∈ rs → W.words u.name r.word
  valued : ∀ u ∈ W.units, ∀ d f, .is d (.func f) ∈ u.steps → ∀ r, find f = some r → r ∈ rs → W.words u.name r.word
  /-- No reader makes a name with the sign of a row. -/
  fresh : ∀ i, W.Meth i → marked i.fn = false

/-- The rows speak of a protocol only by its own words. -/
@[expose] def fits (T : Protocol) (rs : List Row) : Bool :=
  (rs.all fun r => (r.dos.flatMap (·.tells)).all (· != "")) && (T.words.all fun t => !isPart t.1) &&
  T.words.all fun t => rs.all fun r => (r.dos.flatMap (·.static)).all fun s => s != t.1 || (t.2 == s && r.adds.contains s)

/-- A step of a program with rows was there before, or stands in place of one that was. -/
inductive From (E : Env) (u : Unit) (s : Step) : Prop
  | old (h : s ∈ u.steps)
  | row (h : Here) (r : Row) (n : Name) (hu : h.unit = u.name) (hr : E.find n = some r) (f : Fine h r s)
      (o : h.outs = [] ∨ (∃ c, .call c ∈ u.steps ∧ c.outs = h.outs) ∨ ∀ x ∈ h.outs, x.unit = u.name)
      (w : (∃ c, .call c ∈ u.steps ∧ Callee.name c.callee = some n) ∨ ∃ d, .is d (.func n) ∈ u.steps)
  | less (c : Call) (hc : .call c ∈ u.steps) (e : s = .call { c with outs := [] })
  | typed (c : Call) (hc : .call c ∈ u.steps) (o : Name) (ho : o ∈ c.outs) (e : s = .copy o (byType o))
  | lib (c : Call) (hc : .call c ∈ u.steps) (o : Name) (ho : o ∈ c.outs) (x : Name) (e : s = .is o (.obj x 0))
  | value (d f f' : Name) (hs : .is d (.func f) ∈ u.steps) (hu : f'.unit = u.name) (e : s = .is d (.func f'))

theorem leave_from {E : Env} {u : Unit} {c : Call} (hc : .call c ∈ u.steps) {s} (hs : s ∈ leave E c) : From E u s := by
  have as (h : s ∈ c.outs.map fun o => Step.copy o (byType o)) : From E u s := by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h; exact .typed c hc o ho rfl
  unfold leave at hs
  split at hs
  · simp only at hs; split at hs
    · exact as hs
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact .less c hc rfl
      · exact as hs
  · simp at hs; exact .old (hs ▸ hc)

theorem from_of {E : Env} {u : Unit} {s} (hs : s ∈ (grownWith E u).steps) : From E u s := by
  simp only [grownWith, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨_, ⟨⟨t, i⟩, ht, rfl⟩, hs⟩ := hs
  replace ht : t ∈ u.steps := (List.mem_zipIdx ht).2.2 ▸ List.getElem_mem _
  change s ∈ (growOne E u.name t i).1 at hs
  unfold growOne at hs
  split at hs
  · rename_i c
    split at hs
    · rename_i r e
      obtain ⟨n, hn, hr⟩ := Option.bind_eq_some_iff.1 e
      have new {s} (hs : s ∈ (r.at' ⟨u.name, i, c.site.text, c.args, c.outs, E.text⟩ c.site.word).1) : From E u s :=
        .row _ r n rfl hr (Row.fine_at hs) (.inr (.inl ⟨c, ht, rfl⟩)) (.inl ⟨c, ht, hn⟩)
      simp only at hs
      rcases List.mem_append.1 hs with hs | hs
      · split at hs
        · exact leave_from ht hs
        · simp only [unsaid, List.mem_map, List.mem_filter] at hs
          obtain ⟨⟨o, i⟩, ⟨ho, -⟩, rfl⟩ := hs
          have ho : o ∈ c.outs := (List.mem_zipIdx ho).2.2 ▸ List.getElem_mem _
          split
          · exact .typed c ht o ho rfl
          · exact .lib c ht o ho _ rfl
      · exact new hs
    · exact leave_from ht hs
  · rename_i d f
    split at hs
    · rename_i r e
      split at hs
      · simp at hs; exact .old (hs ▸ ht)
      rcases List.mem_cons.1 hs with rfl | hs
      · exact .value d f _ ht rfl rfl
      · refine .row _ r f rfl e (Row.fine_at hs) (.inr (.inr ?_)) (.inr ⟨d, ht⟩)
        intro x hx; simp only [List.mem_map] at hx; obtain ⟨k, -, rfl⟩ := hx; rfl
    · simp at hs; exact .old (hs ▸ ht)
  · simp at hs; exact .old (hs ▸ ht)

theorem fn_of {E : Env} {u : Unit} {F} (hF : F ∈ (grownWith E u).fns) : F ∈ u.fns ∨ FineFn u.name F := by
  simp only [grownWith, List.mem_append, List.mem_flatMap, List.mem_map] at hF
  rcases hF with h | ⟨_, ⟨⟨t, i⟩, -, rfl⟩, hF⟩
  · exact .inl h
  right
  change F ∈ (growOne E u.name t i).2 at hF
  unfold growOne at hF
  split at hF
  · rename_i c; split at hF
    · exact Row.fineFn_at (who := c.site.word) hF
    · simp at hF
  · split at hF
    · split at hF
      · simp at hF
      rcases List.mem_cons.1 hF with rfl | hF
      · refine ⟨rfl, marked_its _, fun q hq => ?_⟩
        simp only [List.mem_map] at hq; obtain ⟨k, -, rfl⟩ := hq; exact ⟨rfl, rfl⟩
      · exact Row.fineFn_at (who := _) hF
    · simp at hF
  · simp at hF

/-- **The rows keep what a reader promises**, so `found` holds for a program with them. The last promise speaks of the values, so it is asked for again. -/
theorem _root_.Ir.Promise.withRows {T W} (find : Name → Option Row) (rs : List Row) (pr : Promise T W) (na : Named find rs W) (ft : fits T rs = true)
    (kept : ∀ c p f, (W.withRows find rs).Has (.call c) → c.callee = .value p → Holds T (W.withRows find rs) (.can p (.func f)) →
      (∀ d, (W.withRows find rs).Has (.is d (.func f)) → Ir.kept T d = true) → False) : Promise T (W.withRows find rs) := by
  rw [fits, Bool.and_eq_true, Bool.and_eq_true] at ft
  have un {u} (h : u ∈ (W.withRows find rs).units) : ∃ v ∈ W.units, u = v.withRows find := by
    simp only [World.withRows, List.mem_map] at h; obtain ⟨v, h, e⟩ := h; exact ⟨v, h, e.symm⟩
  have up {v : Unit} {x} (h : May W v x) : May (W.withRows find rs) (v.withRows find) x := h.imp id fun ⟨a, b⟩ => ⟨a, .inl b⟩
  have word {v : Unit} (hv : v ∈ W.units) {r : Row} {n} (hr : find n = some r)
      (w : (∃ c, .call c ∈ v.steps ∧ Callee.name c.callee = some n) ∨ ∃ d, .is d (.func n) ∈ v.steps) {t} (ht : t ∈ r.adds) :
      (W.withRows find rs).words (v.withRows find).name t := by
    have hm := (na.rows _ _ hr).resolve_right fun q => by rw [quiet_adds q] at ht; cases ht
    refine .inr ⟨r, hm, ht, ?_⟩
    rcases w with ⟨c, hc, e⟩ | ⟨d, hd⟩
    · exact na.called v hv c hc n e r hr hm
    · exact na.valued v hv d n hd r hr hm
  -- each place that a step writes can be written by this unit
  have may {v : Unit} (hv : v ∈ W.units) {s} (hs : s ∈ (v.withRows find).steps) :
      ∀ x ∈ (match s with | .is d _ | .copy d _ | .load d _ _ | .join d _ _ | .dark d _ => [d] | .call c => c.outs | .store .. => []), May (W.withRows find rs) (v.withRows find) x := by
    rcases from_of hs with h | ⟨h, r, n, hu, hr, f, o, w⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, o, ho, rfl⟩ | ⟨c, hc, o, ho, _, rfl⟩ | ⟨d, f, f', hd, hu, rfl⟩
    · intro x hx; apply up
      cases s <;> simp only [List.mem_singleton, List.not_mem_nil] at hx
      · subst hx; exact pr.is v hv _ _ h
      · subst hx; exact pr.copy v hv _ _ h
      · exact pr.outs v hv _ h x hx
      · subst hx; exact pr.load v hv _ _ _ h
      · subst hx; exact pr.join v hv _ _ _ h
      · subst hx; exact pr.dark v hv _ _ h
    · intro x hx
      rcases f.into x hx with hx | ⟨hx, -⟩
      · rcases o with o | ⟨c, hc, e⟩ | o
        · simp [o] at hx
        · exact up (pr.outs v hv c hc x (e ▸ hx))
        · exact .inl (o x hx).symm
      · exact .inl (hx.trans hu).symm
    · simp
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact up (pr.outs v hv c hc x ho)
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact up (pr.outs v hv c hc x ho)
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact up (pr.is v hv _ _ hd)
  have fns {F} (h : (W.withRows find rs).Fun F) : W.Fun F ∨ ∃ u, FineFn u F := by
    obtain ⟨u, hu, h⟩ := h; obtain ⟨v, hv, rfl⟩ := un hu
    exact (fn_of h).imp (fun h => ⟨v, hv, h⟩) fun h => ⟨_, h⟩
  have meth {i} (h : (W.withRows find rs).Meth i) : W.Meth i := by
    obtain ⟨u, hu, h⟩ := h; obtain ⟨v, hv, rfl⟩ := un hu; exact ⟨v, hv, h⟩
  have rule {v : Unit} (hv : v ∈ W.units) {c : Call} (hc : .call c ∈ v.steps) {t} (ht : t ∈ T.words) (e : c.callee.static = some t.1) :
      (W.withRows find rs).words (v.withRows find).name t.2 := .inl (pr.rule v hv c hc t ht e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kept⟩
  · intro u hu d x h; obtain ⟨v, hv, rfl⟩ := un hu; exact may hv h d (by simp)
  · intro u hu d x h; obtain ⟨v, hv, rfl⟩ := un hu; exact may hv h d (by simp)
  · intro u hu d x f h; obtain ⟨v, hv, rfl⟩ := un hu; exact may hv h d (by simp)
  · intro u hu d x f h; obtain ⟨v, hv, rfl⟩ := un hu; exact may hv h d (by simp)
  · intro u hu d w h; obtain ⟨v, hv, rfl⟩ := un hu; exact may hv h d (by simp)
  · intro u hu p f x h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases from_of h with h | ⟨_, r, n, hu, hr, f, o, w⟩ | ⟨c, hc, e⟩ | ⟨c, hc, o, ho, e⟩ | ⟨c, hc, o, ho, _, e⟩ | ⟨d, f, f', hd, hu, e⟩
    · exact .inl (pr.store v hv p f x h)
    · exact word hv hr w (f.store _ _ _ rfl)
    all_goals cases e
  · intro u hu c h o ho; obtain ⟨v, hv, rfl⟩ := un hu; exact may hv h o (by simpa using ho)
  · intro u hu c f h e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases from_of h with h | ⟨_, r, n, hu, hr, g, o, w⟩ | ⟨c', hc, e'⟩ | ⟨c, hc, o, ho, e'⟩ | ⟨c, hc, o, ho, _, e'⟩ | ⟨d, f, f', hd, hu, e'⟩
    · exact up (pr.known v hv c f h e)
    · have b := g.known _ _ rfl e
      have hm := (na.rows _ _ hr).resolve_right fun q => by
        have := List.mem_append_right (if r.dos.any (·.stores) then [storeWord] else []) b
        have e : r.adds = [] := quiet_adds q
        rw [Row.adds] at e; rw [e] at this; cases this
      have hw := List.all_eq_true.1 (List.all_eq_true.1 ft.1.1 r hm) _ b
      exact .inr ⟨by simpa using hw, word hv hr w (List.mem_append_right _ b)⟩
    · cases e'; exact up (pr.known v hv c' f hc e)
    all_goals cases e'
  · intro u hu d f h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases from_of h with h | ⟨_, r, n, hu, hr, g, o, w⟩ | ⟨c, hc, e⟩ | ⟨c, hc, o, ho, e⟩ | ⟨c, hc, o, ho, _, e⟩ | ⟨d, f, f', hd, hu, e⟩
    · exact up (pr.taken v hv d f h)
    · exact .inl ((g.func _ _ rfl).1.trans hu).symm
    · cases e
    · cases e
    · cases e
    · cases e; exact .inl hu.symm
  · intro u hu d t h i hi e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases from_of h with h | ⟨_, r, n, hu, hr, g, o, w⟩ | ⟨c, hc, e⟩ | ⟨c, hc, o, ho, e⟩ | ⟨c, hc, o, ho, _, e⟩ | ⟨d, f, f', hd, hu, e⟩
    · exact pr.impls v hv d t h i (meth hi) e
    · exact absurd rfl (g.inst _ _)
    all_goals cases e
  · intro u hu F h; obtain ⟨v, hv, rfl⟩ := un hu
    rcases fn_of h with h | h
    · exact pr.fn v hv F h
    · exact h.unit.symm
  · intro F h
    rcases fns h with h | ⟨_, h⟩
    · exact pr.params F h
    · exact h.params
  · intro i hi F h e
    rcases fns h with h | ⟨_, h⟩
    · exact pr.method i (meth hi) F h e
    · have := na.fresh i (meth hi); rw [← e, h.mark] at this; cases this
  · intro u hu c h t ht e; obtain ⟨v, hv, rfl⟩ := un hu
    rcases from_of h with h | ⟨_, r, n, hu, hr, g, o, w⟩ | ⟨c', hc, e'⟩ | ⟨c, hc, o, ho, e'⟩ | ⟨c, hc, o, ho, _, e'⟩ | ⟨d, f, f', hd, hu, e'⟩
    · exact rule hv h ht e
    · have hs := g.static _ _ rfl e
      have hm := (na.rows _ _ hr).resolve_right fun q => by
        have a := List.all_eq_true.1 ft.1.2 t ht; rw [quiet_static q hs] at a; cases a
      have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ft.2 t ht) r hm) _ hs
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
      exact word hv hr w (this.1 ▸ this.2)
    · cases e'; exact rule hv hc ht e
    all_goals cases e'

theorem _root_.Ir.Fits.withRows {R W} (find : Name → Option Row) (rs : List Row) (f : Fits R W) : Fits (R.withRows find rs) (W.withRows find rs) := by
  have un {u} (h : u ∈ (W.withRows find rs).units) : ∃ v ∈ W.units, u = v.withRows find := by
    simp only [World.withRows, List.mem_map] at h; obtain ⟨v, h, e⟩ := h; exact ⟨v, h, e.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu; simp only [Read.withRows, List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
    exact List.mem_map.2 ⟨v, f.sub v hv, rfl⟩
  · intro u hu v hv e; obtain ⟨a, ha, rfl⟩ := un hu; obtain ⟨b, hb, rfl⟩ := un hv
    rw [f.once a ha b hb e]
  · intro u hu; obtain ⟨v, hv, rfl⟩ := un hu; exact f.names v hv
  · intro u hu w hw; obtain ⟨v, hv, rfl⟩ := un hu
    rcases hw with h | ⟨r, hr, ha, h⟩
    · exact List.mem_append_left _ (f.having v hv w h)
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, List.contains_iff_mem.2 ha⟩, f.having v hv _ h⟩)

/-- info: 'Ir.Promise.withRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Promise.withRows

end Ir.Rows
