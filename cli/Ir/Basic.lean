module

public import Cli.Codec
public import Cli.Asked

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
  deriving DecidableEq, Repr, Inhabited
/-- The text says almost all, and a hash is taken often. -/
instance : Hashable Name := ⟨fun n => hash n.text⟩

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
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Call where
  site : Name
  callee : Callee
  args : List Name
  outs : List Name
  deriving DecidableEq, Repr, Inhabited
instance : Hashable Call := ⟨fun c => mixHash (hash c.site.word) (mixHash (hash c.site.text) (hash c.outs))⟩

inductive Step where
  | is (d : Name) (v : Val)
  | copy (d s : Name)
  | call (c : Call)
  | load (d p : Name) (path : String)    -- d gets what is at this part of the objects in p. `[*]` is each element
  | join (d a b : Name)                  -- d gets the text in a, and then the text in b
  | store (p : Name) (path : String) (s : Name)   -- this part of the objects in p gets what is in s. Only this part: `[*]` is not `[0]`
  | dark (d : Name) (why : String)       -- the reader does not know what d gets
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

/-- Something that the source declares. -/
structure Decl where
  name : Name
  shown : String                         -- what a person types: `server/app.Server.Get`
  file : String
  first : Nat
  last : Nat
  kind : String                          -- func, method, type, field, const, theorem
  test : Bool
  registered : Bool
  note : String
  /-- Code outside of the project can name it, such as what a library exports. -/
  outside : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- One declaration names another. It is no step of a run. -/
structure Ref where
  src : Name
  dst : Name
  how : String                           -- uses, states, computes, proves, runs, type
  at' : String                           -- file:line
  deriving DecidableEq, Repr, Inhabited

/-- What the reader could not say. With no text in `src` it can be anywhere in this unit. -/
structure Gap where
  src : Name
  /-- What it can lead to. None: anything. A name with no text: anything in its unit, or, with only a word, anything with this word. -/
  dst : List Name := []
  why : String
  at' : String
  deriving DecidableEq, Repr, Inhabited

/-- A method that somebody can ask for: its word, and its signature as in the references `has` and `asks`. With a `?` in it the signature can be any. -/
structure Want where
  word : String
  form : String
  deriving DecidableEq, Repr, Inhabited

/-- **What the code of a library can ask the values that it gets for.** One for each package that is in the build and not of the project. -/
structure Lib where
  name : String
  /-- The libraries that it imports. What the language itself asks for stands in `runtime`, which nobody writes as an import. -/
  imports : List String
  /-- The methods of each interface that stands in its source, also of one that is local or has no name. -/
  asks : List Want
  /-- It finds methods by reflection, so it can call each one that is exported. -/
  finds : Bool
  deriving DecidableEq, Repr, Inhabited

structure Unit where
  name : String
  fns : List Fn
  impls : List Impl
  steps : List Step
  decls : List Decl := []
  refs : List Ref := []
  gaps : List Gap := []
  /-- What the reader asked the disk for this unit. -/
  asked : List Question := []
  /-- What a linker calls a function of this unit. -/
  symbols : List (String × Name) := []
  /-- The symbols that this unit calls and that nobody may give. Then their code is not known. -/
  needs : List String := []
  /-- Words of the whole project that this unit rests on. It is valid only while `having` says the same of each one. -/
  rests : List String := []
  /-- The units that this one imports. -/
  imports : List String := []
  /-- It has the code of a test. -/
  test : Bool := false
  /-- A unit of its own has these. If no unit has one, nothing is known of what libraries ask for. -/
  libs : List Lib := []
  deriving Repr, Inhabited

inductive Ask where
  | index (packages : List String)       -- the units, with those outside that import one of these
  | having (words : List String)         -- which units have such a word in their source?
  | read (units : List String)
  | stop
  deriving Repr

inductive Say where
  | units (us : List String) (asked : List Question)   -- and what the list itself rests on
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
@[expose] def step := named "Step" (either (label "Copy" (named "Copy" (label "D" name ** label "S" name))) (either (label "Is" (named "Is" (label "D" name ** label "V" val))) (either (label "Call" call) (either (label "Load" (named "Load" (label "D" name ** label "P" name ** label "Path" text))) (either (label "Join" (named "Join" (label "D" name ** label "A" name ** label "B" name))) (either (label "Store" (named "Store" (label "P" name ** label "Path" text ** label "S" name))) (label "Dark" (named "Dark" (label "D" name ** label "Why" text)))))))))
@[expose] def fn := named "Fn" (label "Name" name ** label "Line" text ** label "Method" bool ** label "Params" (list name) ** label "Outs" (list name))
@[expose] def impl := named "Impl" (label "Type" text ** label "Word" text ** label "Fn" name)
@[expose] def decl := named "Decl" (label "Name" name ** label "Shown" text ** label "File" text ** label "First" nat ** label "Last" nat ** label "Kind" text ** label "Test" bool ** label "Registered" bool ** label "Note" text ** label "Outside" bool)
@[expose] def ref := named "Ref" (label "Src" name ** label "Dst" name ** label "How" text ** label "At" text)
@[expose] def gap := named "Gap" (label "Src" name ** label "Dst" (list name) ** label "Why" text ** label "At" text)
@[expose] def question := named "Question" (either (label "File" text) (either (label "There" text) (either (label "Folder" (named "Folder" (label "Path" text ** label "Ends" (list text)))) (either (label "Beside" text) (either (label "Real" text) (either (label "Variable" text) (label "Command" (named "Command" (label "Run" (list text) ** label "Dir" text)))))))))
@[expose] def symbol := named "Symbol" (label "Is" text ** label "Fn" name)
@[expose] def want := named "Want" (label "Word" text ** label "Form" text)
@[expose] def lib := named "Lib" (label "Name" text ** label "Imports" (list text) ** label "Asks" (list want) ** label "Finds" bool)
@[expose] def unit' := named "Unit" (label "Name" text ** label "Fns" (list fn) ** label "Impls" (list impl) ** label "Steps" (list step) ** label "Decls" (list decl) ** label "Refs" (list ref) ** label "Gaps" (list gap) ** label "Asked" (list question) ** label "Symbols" (list symbol) ** label "Needs" (list text) ** label "Rests" (list text) ** label "Imports" (list text) ** label "Test" bool ** label "Libs" (list lib))
@[expose] def row := named "Row" (label "Unit" text ** label "Words" (list text))
@[expose] def ask := named "Ask" (either (label "Index" (list text)) (either (label "Having" (list text)) (either (label "Read" (list text)) (label "Stop" unit))))
@[expose] def say := named "Say" (either (label "Units" (named "Index" (label "Names" (list text) ** label "Asked" (list question)))) (either (label "Having" (list row)) (either (label "Read" (list unit')) (label "Failed" text))))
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
@[expose] def step : Codec Step := (either (pair name name) (either (pair name val) (either call (either (pair name (pair name text)) (either (pair name (pair name name)) (either (pair name (pair text name)) (pair name text))))))).of
  (fun | .copy d s => .inl (d, s) | .is d v => .inr (.inl (d, v)) | .call c => .inr (.inr (.inl (c))) | .load d p f => .inr (.inr (.inr (.inl (d, p, f)))) | .join d a b => .inr (.inr (.inr (.inr (.inl (d, a, b))))) | .store p f s => .inr (.inr (.inr (.inr (.inr (.inl (p, f, s)))))) | .dark d w => .inr (.inr (.inr (.inr (.inr (.inr ((d, w))))))))
  (fun | .inl (d, s) => .copy d s | .inr (.inl (d, v)) => .is d v | .inr (.inr (.inl (c))) => .call c | .inr (.inr (.inr (.inl (d, p, f)))) => .load d p f | .inr (.inr (.inr (.inr (.inl (d, a, b))))) => .join d a b | .inr (.inr (.inr (.inr (.inr (.inl (p, f, s)))))) => .store p f s | .inr (.inr (.inr (.inr (.inr (.inr ((d, w))))))) => .dark d w) (by intro v; cases v <;> rfl)
@[expose] def fn : Codec Fn := (pair name (pair text (pair bool (pair (list name) (list name))))).of
  (fun f => (f.name, f.line, f.method, f.params, f.outs)) (fun (n, l, m, p, o) => ⟨n, l, m, p, o⟩) fun _ => rfl
@[expose] def impl : Codec Impl := (pair text (pair text name)).of (fun i => (i.type, i.word, i.fn)) (fun (t, w, f) => ⟨t, w, f⟩) fun _ => rfl
@[expose] def decl : Codec Decl := (pair name (pair text (pair text (pair nat (pair nat (pair text (pair bool (pair bool (pair text bool))))))))).of
  (fun d => (d.name, d.shown, d.file, d.first, d.last, d.kind, d.test, d.registered, d.note, d.outside)) (fun (n, s, f, a, b, k, t, r, o, x) => ⟨n, s, f, a, b, k, t, r, o, x⟩) fun _ => rfl
@[expose] def ref : Codec Ref := (pair name (pair name (pair text text))).of (fun r => (r.src, r.dst, r.how, r.at')) (fun (s, d, h, a) => ⟨s, d, h, a⟩) fun _ => rfl
@[expose] def gap : Codec Gap := (pair name (pair (list name) (pair text text))).of (fun g => (g.src, g.dst, g.why, g.at')) (fun (s, d, w, a) => ⟨s, d, w, a⟩) fun _ => rfl
@[expose] def question : Codec Question := (either text (either text (either (pair text (list text)) (either text (either text (either text (pair (list text) text))))))).of
  (fun | .file p => .inl (p) | .there p => .inr (.inl (p)) | .folder p e => .inr (.inr (.inl (p, e))) | .beside p => .inr (.inr (.inr (.inl (p)))) | .real p => .inr (.inr (.inr (.inr (.inl (p))))) | .variable p => .inr (.inr (.inr (.inr (.inr (.inl (p)))))) | .command r d => .inr (.inr (.inr (.inr (.inr (.inr ((r, d))))))))
  (fun | .inl (p) => .file p | .inr (.inl (p)) => .there p | .inr (.inr (.inl (p, e))) => .folder p e | .inr (.inr (.inr (.inl (p)))) => .beside p | .inr (.inr (.inr (.inr (.inl (p))))) => .real p | .inr (.inr (.inr (.inr (.inr (.inl (p)))))) => .variable p | .inr (.inr (.inr (.inr (.inr (.inr ((r, d))))))) => .command r d) (by intro v; cases v <;> rfl)
@[expose] def want' : Codec Want := (pair text text).of (fun w => (w.word, w.form)) (fun (w, f) => ⟨w, f⟩) fun _ => rfl
@[expose] def lib' : Codec Lib := (pair text (pair (list text) (pair (list want') bool))).of (fun l => (l.name, l.imports, l.asks, l.finds)) (fun (n, i, a, f) => ⟨n, i, a, f⟩) fun _ => rfl
@[expose] def unitc : Codec Unit := (pair text (pair (list fn) (pair (list impl) (pair (list step) (pair (list decl) (pair (list ref) (pair (list gap) (pair (list question) (pair (list (pair text name)) (pair (list text) (pair (list text) (pair (list text) (pair bool (list lib')))))))))))))).of
  (fun u => (u.name, u.fns, u.impls, u.steps, u.decls, u.refs, u.gaps, u.asked, u.symbols, u.needs, u.rests, u.imports, u.test, u.libs)) (fun (n, f, i, s, d, r, g, a, y, e, w, m, t, l) => ⟨n, f, i, s, d, r, g, a, y, e, w, m, t, l⟩) fun _ => rfl
@[expose] def ask : Codec Ask := (either (list text) (either (list text) (either (list text) unit))).of
  (fun | .index p => .inl p | .having w => .inr (.inl w) | .read u => .inr (.inr (.inl u)) | .stop => .inr (.inr (.inr ())))
  (fun | .inl p => .index p | .inr (.inl w) => .having w | .inr (.inr (.inl u)) => .read u | .inr (.inr (.inr _)) => .stop) (by intro v; cases v <;> rfl)
@[expose] def say : Codec Say := (either (pair (list text) (list question)) (either (list (pair text (list text))) (either (list unitc) text))).of
  (fun | .units u a => .inl (u, a) | .having r => .inr (.inl r) | .read u => .inr (.inr (.inl u)) | .failed w => .inr (.inr (.inr w)))
  (fun | .inl (u, a) => .units u a | .inr (.inl r) => .having r | .inr (.inr (.inl u)) => .read u | .inr (.inr (.inr w)) => .failed w) (by intro v; cases v <;> rfl)

/-- The bytes of the contract lose nothing: what a Lean writer sends, a Lean reader gets. -/
theorem say_back (x : Say) : decode say (encode say x) = some x := decode_encode _ x
theorem ask_back (x : Ask) : decode ask (encode ask x) = some x := decode_encode _ x

/-- info: 'Ir.say_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms say_back

end Ir
