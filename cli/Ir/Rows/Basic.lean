module

public import Ir.Group
public import Ir.Text

public section

/-!
# Rows: what a function of a library does

A row is data. It says in the steps of the core what a function of a library does with what it gets and gives, so the exact rule (`Ir/Only.lean`) covers it
as it covers the code of the project. `Unit.withRows` puts the steps of the row in place of each call, with places of its own for each call: what two calls of
`new Map()` make are two objects.

A person reads each row, and one program that runs shows it (`Ir/Rows/programs`).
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
@[expose] def Do.tells : Do → List String | .tell w _ => [w] | _ => []
/-- The names of what runs if a part of an object is read or written. -/
@[expose] def isPart (w : String) : Bool := ["get ", "set ", "has ", "delete "].any (w.startsWith ·)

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

end Ir.Rows
