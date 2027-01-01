import Lean

/-! # What this reader says: the types of the contract (`cli/Ir/Basic.lean`), and their bytes

The Lean of the project builds this reader, and that can be an older one than `mitos` has. So this has its own copy of the types and no proof. -/

set_option autoImplicit false

namespace Ir

structure Name where
  unit : String
  word : String
  text : String
  deriving BEq, Hashable, Inhabited

inductive Val where
  | any | text (s : String) | func (f : Name) | obj (o : Name) (size : Nat) | inst (type : String) | mix (pieces : List String)

inductive Callee where
  | known (f : Name) | value (p : Name) | method (p m : Name)

structure Call where
  site : Name
  callee : Callee
  args : List Name
  outs : List Name

inductive Step where
  | is (d : Name) (v : Val) | copy (d s : Name) | call (c : Call) | load (d p : Name) (path : String) | join (d a b : Name)
  | store (p : Name) (path : String) (s : Name) | dark (d : Name) (why : String)

structure Fn where
  name : Name
  line : String
  method : Bool := false
  params : List Name
  outs : List Name

structure Decl where
  name : Name
  file : String
  first : Nat
  last : Nat
  kind : String
  registered : Bool
  note : String

structure Ref where
  src : Name
  dst : Name
  how : String
  at' : String

/-- With no name in `dst` it can lead to anything, and with no text in `src` it can start anywhere in the unit. -/
structure Gap where
  src : Name
  dst : List Name := []
  why : String
  at' : String := ""

inductive Question where
  | file (path : String) | there (path : String) | folder (path : String) (ends : List String) | real (path : String) | command (run : List String)
  deriving BEq, Hashable

structure Unit where
  /-- The hash of the text that the lines are from. It is only for the lines of JSON. -/
  of : String := ""
  name : String
  fns : Array Fn := #[]
  steps : Array Step := #[]
  decls : Array Decl := #[]
  refs : Array Ref := #[]
  gaps : Array Gap := #[]
  symbols : List (String × Name) := []
  needs : List String := []
  deriving Inhabited

/-! ## The bytes, in the order of the schema: numbers with seven bits in a byte, and each text once -/

structure Pen where
  out : ByteArray := .empty
  texts : Array String := #[]
  ids : Std.HashMap String Nat := {}

abbrev W := StateM Pen _root_.Unit

partial def nat (n : Nat) : W := do
  modify fun p => { p with out := p.out.push (if n < 128 then n else n % 128 + 128).toUInt8 }
  if n ≥ 128 then nat (n / 128)

def text (s : String) : W := do
  match (← get).ids[s]? with
  | some i => nat i
  | none =>
    let i := (← get).texts.size
    modify fun p => { p with texts := p.texts.push s, ids := p.ids.insert s i }
    nat i

def each {α : Type} (f : α → W) (xs : List α) : W := do nat xs.length; xs.forM f
def bool (b : Bool) : W := nat (if b then 1 else 0)
/-- Case `i` of `n`. -/
def which (i n : Nat) : W := do
  for _ in [0:i] do nat 1
  if i + 1 < n then nat 0

def name (x : Name) : W := do text x.unit; text x.word; text x.text

def val : Val → W
  | .any => which 0 6
  | .text s => do which 1 6; text s
  | .func f => do which 2 6; name f
  | .obj o n => do which 3 6; name o; nat n
  | .inst t => do which 4 6; text t
  | .mix ps => do which 5 6; each text ps

def step : Step → W
  | .copy d s => do which 0 7; name d; name s
  | .is d v => do which 1 7; name d; val v
  | .call c => do
    which 2 7; name c.site
    match c.callee with
    | .known f => do which 0 3; name f
    | .value p => do which 1 3; name p
    | .method p m => do which 2 3; name p; name m
    each name c.args; each name c.outs
  | .load d p f => do which 3 7; name d; name p; text f
  | .join d a b => do which 4 7; name d; name a; name b
  | .store p f s => do which 5 7; name p; text f; name s
  | .dark d w => do which 6 7; name d; text w

def question : Question → W
  | .file p => do which 0 7; text p
  | .there p => do which 1 7; text p
  | .folder p es => do which 2 7; text p; each text es
  | .real p => do which 4 7; text p
  | .command r => do which 6 7; each text r; text ""

def unit (asked : List Question) (u : Unit) : W := do
  text u.name
  each (fun f => do name f.name; text f.line; bool f.method; each name f.params; each name f.outs) u.fns.toList
  nat 0
  each step u.steps.toList
  each (fun d => do name d.name; text d.name.text; text d.file; nat d.first; nat d.last; text d.kind; bool false; bool d.registered; text d.note) u.decls.toList
  each (fun r => do name r.src; name r.dst; text r.how; text r.at') u.refs.toList
  each (fun g => do name g.src; text g.why; text g.at'; each name g.dst) u.gaps.toList
  each question asked
  each (fun (s, f) => do text s; name f) u.symbols
  each text u.needs

/-- A message: its texts, and then what it says. -/
def message (w : W) : ByteArray :=
  let p := (w.run {}).2
  let count (n : Nat) (b : ByteArray) : ByteArray := b ++ ((nat n).run {}).2.out
  p.texts.foldl (fun b s => count s.toUTF8.size b ++ s.toUTF8) (count p.texts.size .empty) ++ p.out

end Ir
