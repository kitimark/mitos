module

public import Ir.Basic

public section

/-!
# What the steps of a program mean, and the check of an answer

`Holds W x`: `x` can happen in the whole program `W`. Nothing here knows gRPC or HTTP: a protocol is a list of rules.
`check` looks only at the units that were read. `found` says that this is enough.
-/

namespace Ir

/-- A call of this function sends the operation in argument `op`. -/
structure Sends where
  callee : String
  word : String
  op : Nat
  around : List String := []              -- fields of the object in argument 0

/-- A call of this function serves each row of a table. The handler gets what is in argument `on`. -/
structure Serves where
  callee : String
  word : String
  table : Nat
  service : String
  list : String
  op : String
  handler : String
  on : Nat
  /-- Fields of the object in argument `on - 2` with what runs around each operation. The model of the library fills them. -/
  around : List String := []

/-- A call of this function serves the operation in argument `op` with the function in `handler`. -/
structure ServesOne where
  callee : String
  word : String
  op : Nat
  handler : Nat

structure Protocol where
  name : String
  packages : List String
  sends : List Sends := []
  serves : List Serves := []
  ones : List ServesOne := []
  /-- Fields that only the library reads. A person checks this row. -/
  only : List String := []

@[expose] def Protocol.words (T : Protocol) : List (String × String) :=
  T.sends.map (fun r => (r.callee, r.word)) ++ T.serves.map (fun r => (r.callee, r.word)) ++ T.ones.map (fun r => (r.callee, r.word))

/-- All units. `words u`: the words in the source of `u`. -/
structure World where
  units : List Unit
  words : String → String → Prop

namespace World
variable (W : World)
@[expose] def Has (s : Step) : Prop := ∃ u, u ∈ W.units ∧ s ∈ u.steps
@[expose] def Fun (F : Fn) : Prop := ∃ u, u ∈ W.units ∧ F ∈ u.fns
@[expose] def Meth (i : Impl) : Prop := ∃ u, u ∈ W.units ∧ i ∈ u.impls
end World

@[expose] def Name.sub (o : Name) (path : String) : Name := { o with text := o.text ++ path }
@[expose] def elem (i : Nat) (field : String) : String := s!"[{i}].{field}"

/-- The parts of an object of this size that a step reads. What is added to a list has no number and is at `[*]`. -/
@[expose] def parts (path : String) (n : Nat) : List String := if path = "[*]" then "[*]" :: (List.range n).map fun i => s!"[{i}]" else [path]

@[expose] def Callee.static : Callee → Option String
  | .known f => some f.text
  | .method _ m => some m.text
  | .value _ => none

inductive Fact where
  | can (p : Name) (v : Val)                 -- at p there can be v
  | goes (c : Call) (f : Name)               -- this call can go to f
  | sends (c : Call) (op : String)
  | serves (r : Serves) (c : Call) (op : String) (h : Name)   -- by this row of the rules
  | takes (c : Call) (op : String) (h : Name)

@[expose] def kept (T : Protocol) (d : Name) : Bool := T.only.any (d.text.endsWith ·)

inductive Holds (T : Protocol) (W : World) : Fact → Prop
  | is {d v} : W.Has (.is d v) → Holds T W (.can d v)
  | copy {d s v} : W.Has (.copy d s) → Holds T W (.can s v) → Holds T W (.can d v)
  | load {d p f o n x v} : W.Has (.load d p f) → Holds T W (.can p (.obj o n)) → x ∈ parts f n → Holds T W (.can (o.sub x) v) → Holds T W (.can d v)
  | dark {d p f} : W.Has (.load d p f) → Holds T W (.can p .any) → Holds T W (.can d .any)
  | known {c f} : W.Has (.call c) → c.callee = .known f → Holds T W (.goes c f)
  | value {c p f} : W.Has (.call c) → c.callee = .value p → Holds T W (.can p (.func f)) → Holds T W (.goes c f)
  | method {c p m t i} : W.Has (.call c) → c.callee = .method p m → Holds T W (.can p (.inst t)) → W.Meth i → i.type = t → i.word = m.word →
      Holds T W (.goes c i.fn)
  | arg {c f F a q v} : Holds T W (.goes c f) → W.Fun F → F.name = f → (a, q) ∈ c.args.zip F.params → Holds T W (.can a v) → Holds T W (.can q v)
  | ret {c f F o r v} : Holds T W (.goes c f) → W.Fun F → F.name = f → (o, r) ∈ c.outs.zip F.outs → Holds T W (.can r v) → Holds T W (.can o v)
  /-- A function whose code nobody gave. -/
  | ext {c f o} : Holds T W (.goes c f) → (∀ F, W.Fun F → F.name ≠ f) → o ∈ c.outs → Holds T W (.can o .any)
  /-- Calls of something that is not known, or of a method of an interface: the value can be a library's. -/
  | lost {c p o} : W.Has (.call c) → (c.callee = .value p ∨ ∃ m, c.callee = .method p m) → Holds T W (.can p .any) → o ∈ c.outs → Holds T W (.can o .any)
  /-- A function that is used as a value can be called by a library, with anything. -/
  | taken {d f F q} : W.Has (.is d (.func f)) → kept T d = false → W.Fun F → F.name = f → q ∈ F.params → Holds T W (.can q .any)
  | anyone {F q} : W.Fun F → F.method = true → q ∈ F.params → Holds T W (.can q .any)
  | sends {c r a op} : W.Has (.call c) → r ∈ T.sends → c.callee.static = some r.callee → c.args[r.op]? = some a → Holds T W (.can a (.text op)) →
      Holds T W (.sends c op)
  | serves {c r a o n s l k i m h} : W.Has (.call c) → r ∈ T.serves → c.callee.static = some r.callee → c.args[r.table]? = some a →
      Holds T W (.can a (.obj o n)) → Holds T W (.can (o.sub r.service) (.text s)) → Holds T W (.can (o.sub r.list) (.obj l k)) → i < k →
      Holds T W (.can (l.sub (elem i r.op)) (.text m)) → Holds T W (.can (l.sub (elem i r.handler)) (.func h)) →
      Holds T W (.serves r c s!"/{s}/{m}" h)
  | one {c r a b op h} : W.Has (.call c) → r ∈ T.ones → c.callee.static = some r.callee → c.args[r.op]? = some a → c.args[r.handler]? = some b →
      Holds T W (.can a (.text op)) → Holds T W (.can b (.func h)) → Holds T W (.takes c op h)
  /-- The library hands the server to the first parameter of the handler, and anything to the others. -/
  | pass {c r a op h F q v} : Holds T W (.serves r c op h) → c.args[r.on]? = some a → W.Fun F → F.name = h →
      F.params[0]? = some q → Holds T W (.can a v) → Holds T W (.can q v)
  | rest {r c op h F q} : Holds T W (.serves r c op h) → W.Fun F → F.name = h → q ∈ F.params.drop 1 → Holds T W (.can q .any)

/-! ### What a reader promises -/

/-- `p` can be written only in its own unit, and in those that have its word. -/
@[expose] def May (W : World) (u : Unit) (p : Name) : Prop := u.name = p.unit ∨ (p.word ≠ "" ∧ W.words u.name p.word)

structure Promise (T : Protocol) (W : World) : Prop where
  is : ∀ u ∈ W.units, ∀ d v, .is d v ∈ u.steps → May W u d
  copy : ∀ u ∈ W.units, ∀ d s, .copy d s ∈ u.steps → May W u d
  load : ∀ u ∈ W.units, ∀ d p f, .load d p f ∈ u.steps → May W u d
  outs : ∀ u ∈ W.units, ∀ c, .call c ∈ u.steps → ∀ o ∈ c.outs, May W u o
  /-- Who calls a function by its name, or uses it as a value, writes its word. -/
  known : ∀ u ∈ W.units, ∀ c f, .call c ∈ u.steps → c.callee = .known f → May W u f
  taken : ∀ u ∈ W.units, ∀ d f, .is d (.func f) ∈ u.steps → May W u f
  /-- Where a value of a type gets into an interface, all methods of the type are listed. -/
  impls : ∀ u ∈ W.units, ∀ d t, .is d (.inst t) ∈ u.steps → ∀ i, W.Meth i → i.type = t → i ∈ u.impls
  fn : ∀ u ∈ W.units, ∀ F ∈ u.fns, u.name = F.name.unit
  params : ∀ F, W.Fun F → ∀ q ∈ F.params, q.unit = F.name.unit ∧ q.word = F.name.word
  method : ∀ i, W.Meth i → ∀ F, W.Fun F → F.name = i.fn → F.method = true
  /-- Who calls a function of a rule writes its word. -/
  rule : ∀ u ∈ W.units, ∀ c, .call c ∈ u.steps → ∀ r ∈ T.words, c.callee.static = some r.1 → W.words u.name r.2
  /-- Nobody but the library calls what stands in a given field. -/
  kept : ∀ c p f, W.Has (.call c) → c.callee = .value p → Holds T W (.can p (.func f)) → (∀ d, W.Has (.is d (.func f)) → Ir.kept T d = true) → False

end Ir
