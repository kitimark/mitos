module

public import Cli.Codec

public section

/-!
# The contract between mitos and a reader (experiment)

One schema. It gives the Lean codec, with its proof, and the Go types (`Ir/Go.lean`). There is nothing in it of a language, and nothing of a protocol.
-/

namespace Ir
open Cli Cli.Codec

/-- Names a place, a function or a site. It is written in `unit`, and if `word` is not empty also in each unit that has this word in its source. -/
structure Name where
  unit : String
  word : String
  text : String
  deriving DecidableEq, Hashable, Repr, Inhabited

inductive Val where
  | any                                  -- the reader does not know it
  | text (s : String)
  | func (f : Name)
  | obj (o : Name) (size : Nat)          -- an object, by the place in the code that makes it
  | inst (type : String)                 -- a value of this type in an interface
  | mix (pieces : List String)           -- a text with a part that is not known between each two pieces
  deriving DecidableEq, Hashable, Repr, Inhabited

inductive Callee where
  | known (f : Name)
  | value (p : Name)
  | method (p m : Name)                  -- the method m of an interface, on what is in p
  deriving DecidableEq, Repr, Inhabited

structure Call where
  site : Name
  callee : Callee
  args : List Name
  outs : List Name
  deriving DecidableEq, Repr, Inhabited

inductive Step where
  | is (d : Name) (v : Val)
  | copy (d s : Name)
  | call (c : Call)
  | load (d p : Name) (path : String)    -- d gets what is at this part of the objects in p. `[*]` is each element
  | join (d a b : Name)                  -- d gets the text in a, and then the text in b
  deriving DecidableEq, Repr, Inhabited

structure Fn where
  name : Name
  line : String
  /-- Anyone can call it with anything. -/
  method : Bool
  params : List Name
  outs : List Name
  deriving DecidableEq, Repr, Inhabited

structure Impl where
  type : String
  word : String
  fn : Name
  deriving DecidableEq, Repr, Inhabited

structure Unit where
  name : String
  fns : List Fn
  impls : List Impl
  steps : List Step
  deriving Repr, Inhabited

inductive Ask where
  | index (packages : List String)       -- the units, with those outside that import one of these
  | having (words : List String)         -- which units have such a word in their source?
  | read (units : List String)
  | stop
  deriving Repr

inductive Say where
  | units (us : List String)
  | having (rows : List (String × List String))
  | read (us : List Unit)
  | failed (why : String)
  deriving Repr

/-! ### The schema -/

inductive Sch where
  | text | nat | bool | unit
  | list (s : Sch)
  | pair (a b : Sch)
  | either (a b : Sch)
  | label (name : String) (s : Sch)      -- of a field or of a case
  | named (name : String) (s : Sch)      -- a type with its own name

abbrev Sch.T : Sch → Type
  | .text => String | .nat => Nat | .bool => Bool | .unit => _root_.Unit
  | .list s => List s.T
  | .pair a b => a.T × b.T
  | .either a b => a.T ⊕ b.T
  | .label _ s => s.T
  | .named _ s => s.T

@[expose] def Sch.codec : (s : Sch) → Codec s.T
  | .text => Codec.text | .nat => Codec.nat | .bool => Codec.bool | .unit => Codec.unit
  | .list s => Codec.list s.codec
  | .pair a b => Codec.pair a.codec b.codec
  | .either a b => Codec.either a.codec b.codec
  | .label _ s => s.codec
  | .named _ s => s.codec

infixr:60 " ** " => Sch.pair
infixr:55 " <|> " => Sch.either

namespace Sch
@[expose] def name := named "Name" (label "Unit" text ** label "Word" text ** label "Text" text)
@[expose] def val := named "Val" (either (label "Any" unit) (either (label "Text" text) (either (label "Func" name)
  (either (label "Obj" (named "Obj" (label "At" name ** label "Size" nat))) (either (label "Inst" text) (label "Mix" (list text)))))))
@[expose] def callee := named "Callee" (either (label "Known" name) (either (label "Value" name) (label "Method" (named "Method" (label "On" name ** label "M" name)))))
@[expose] def call := named "Call" (label "Site" name ** label "Callee" callee ** label "Args" (list name) ** label "Outs" (list name))
@[expose] def step := named "Step" (either (label "Copy" (named "Copy" (label "D" name ** label "S" name))) (either (label "Is" (named "Is" (label "D" name ** label "V" val))) (either (label "Call" call) (either (label "Load" (named "Load" (label "D" name ** label "P" name ** label "Path" text))) (label "Join" (named "Join" (label "D" name ** label "A" name ** label "B" name)))))))
@[expose] def fn := named "Fn" (label "Name" name ** label "Line" text ** label "Method" bool ** label "Params" (list name) ** label "Outs" (list name))
@[expose] def impl := named "Impl" (label "Type" text ** label "Word" text ** label "Fn" name)
@[expose] def unit' := named "Unit" (label "Name" text ** label "Fns" (list fn) ** label "Impls" (list impl) ** label "Steps" (list step))
@[expose] def row := named "Row" (label "Unit" text ** label "Words" (list text))
@[expose] def ask := named "Ask" (either (label "Index" (list text)) (either (label "Having" (list text)) (either (label "Read" (list text)) (label "Stop" unit))))
@[expose] def say := named "Say" (either (label "Units" (list text)) (either (label "Having" (list row)) (either (label "Read" (list unit')) (label "Failed" text))))
end Sch

/-! ### The Lean types have the form of the schema. Each `rfl` is a proof that nothing is lost. -/

@[expose] def name : Codec Name := (Sch.codec .name).of (fun n => (n.unit, n.word, n.text)) (fun (u, w, t) => ⟨u, w, t⟩) fun _ => rfl
@[expose] def val : Codec Val := (either unit (either text (either name (either (pair name nat) (either text (list text)))))).of
  (fun | .any => .inl () | .text s => .inr (.inl s) | .func f => .inr (.inr (.inl f)) | .obj o n => .inr (.inr (.inr (.inl (o, n)))) | .inst t => .inr (.inr (.inr (.inr (.inl t)))) | .mix p => .inr (.inr (.inr (.inr (.inr p)))))
  (fun | .inl _ => .any | .inr (.inl s) => .text s | .inr (.inr (.inl f)) => .func f | .inr (.inr (.inr (.inl (o, n)))) => .obj o n | .inr (.inr (.inr (.inr (.inl t)))) => .inst t | .inr (.inr (.inr (.inr (.inr p)))) => .mix p)
  (by intro v; cases v <;> rfl)
@[expose] def callee : Codec Callee := (either name (either name (pair name name))).of
  (fun | .known f => .inl f | .value p => .inr (.inl p) | .method p m => .inr (.inr (p, m)))
  (fun | .inl f => .known f | .inr (.inl p) => .value p | .inr (.inr (p, m)) => .method p m) (by intro v; cases v <;> rfl)
@[expose] def call : Codec Call := (pair name (pair callee (pair (list name) (list name)))).of
  (fun c => (c.site, c.callee, c.args, c.outs)) (fun (s, c, a, o) => ⟨s, c, a, o⟩) fun _ => rfl
@[expose] def step : Codec Step := (either (pair name name) (either (pair name val) (either call (either (pair name (pair name text)) (pair name (pair name name)))))).of
  (fun | .copy d s => .inl (d, s) | .is d v => .inr (.inl (d, v)) | .call c => .inr (.inr (.inl c)) | .load d p f => .inr (.inr (.inr (.inl (d, p, f)))) | .join d a b => .inr (.inr (.inr (.inr (d, a, b)))))
  (fun | .inl (d, s) => .copy d s | .inr (.inl (d, v)) => .is d v | .inr (.inr (.inl c)) => .call c | .inr (.inr (.inr (.inl (d, p, f)))) => .load d p f | .inr (.inr (.inr (.inr (d, a, b)))) => .join d a b) (by intro v; cases v <;> rfl)
@[expose] def fn : Codec Fn := (pair name (pair text (pair bool (pair (list name) (list name))))).of
  (fun f => (f.name, f.line, f.method, f.params, f.outs)) (fun (n, l, m, p, o) => ⟨n, l, m, p, o⟩) fun _ => rfl
@[expose] def impl : Codec Impl := (pair text (pair text name)).of (fun i => (i.type, i.word, i.fn)) (fun (t, w, f) => ⟨t, w, f⟩) fun _ => rfl
@[expose] def unitc : Codec Unit := (pair text (pair (list fn) (pair (list impl) (list step)))).of
  (fun u => (u.name, u.fns, u.impls, u.steps)) (fun (n, f, i, s) => ⟨n, f, i, s⟩) fun _ => rfl
@[expose] def ask : Codec Ask := (either (list text) (either (list text) (either (list text) unit))).of
  (fun | .index p => .inl p | .having w => .inr (.inl w) | .read u => .inr (.inr (.inl u)) | .stop => .inr (.inr (.inr ())))
  (fun | .inl p => .index p | .inr (.inl w) => .having w | .inr (.inr (.inl u)) => .read u | .inr (.inr (.inr _)) => .stop) (by intro v; cases v <;> rfl)
@[expose] def say : Codec Say := (either (list text) (either (list (pair text (list text))) (either (list unitc) text))).of
  (fun | .units u => .inl u | .having r => .inr (.inl r) | .read u => .inr (.inr (.inl u)) | .failed w => .inr (.inr (.inr w)))
  (fun | .inl u => .units u | .inr (.inl r) => .having r | .inr (.inr (.inl u)) => .read u | .inr (.inr (.inr w)) => .failed w) (by intro v; cases v <;> rfl)

/-- The bytes of the contract lose nothing: what a Lean writer sends, a Lean reader gets. -/
theorem say_back (x : Say) : decode say (encode say x) = some x := decode_encode _ x
theorem ask_back (x : Ask) : decode ask (encode ask x) = some x := decode_encode _ x

/-- info: 'Ir.say_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms say_back

end Ir
