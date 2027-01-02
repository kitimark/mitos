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
  /-- It begins with the name of what it is about. -/
  why : String
  /-- The same said of the whole file, for a file that has so many of these that nobody reads them one by one. -/
  inAll : String := ""
  /-- In place of `src`, until they are a set. -/
  sources : List Name := []
  deriving Inhabited

/-- The set `s` of the same unit, as a side of a gap. -/
def Name.ofSet (s : String) : Name := ⟨"", " set", s⟩

inductive Question where
  | file (path : String) | there (path : String) | folder (path : String) (ends : List String) | real (path : String) | command (run : List String)
  deriving BEq, Hashable

structure Unit where
  name : String
  fns : Array Fn := #[]
  steps : Array Step := #[]
  decls : Array Decl := #[]
  refs : Array Ref := #[]
  gaps : Array Gap := #[]
  symbols : List (String × Name) := []
  needs : List String := []
  /-- The units that this one imports. -/
  imports : List String := []
  /-- Names that many gaps have on one side. -/
  sets : Array (String × List Name) := #[]
  deriving Inhabited

/-- So many gaps of a file are said one by one. -/
def few : Nat := 200

/-- The same gaps with sets in place of long lists. A simp theorem can have acted in each proof below it, so a large file has a gap for each pair of them, and most proofs have the
same theorems. Nothing gets lost: each pair of before is a pair of one gap. -/
def Unit.packed (u : Unit) : Unit := Id.run do
  let mut sets : Array (String × List Name) := #[]
  let mut known : Std.HashMap (Array String) Name := {}
  let mut gaps := #[]
  let mut pairs : Std.HashMap String Nat := {}
  for g in u.gaps do unless g.inAll == "" do pairs := pairs.alter g.inAll fun n => some (n.getD 0 + g.dst.length)
  -- By the reason and the source, the ends. Then by the reason and the ends, the sources.
  let mut ends : Std.HashMap (String × String) (Name × Array Name) := {}
  let mut order := #[]
  for g in u.gaps do
    if g.src.text == "" || g.dst.isEmpty || pairs.getD g.inAll 0 ≤ few then gaps := gaps.push g else
      let k := (g.inAll, g.src.text)
      unless ends.contains k do order := order.push k
      ends := ends.alter k fun o => some (g.src, ((o.map (·.2)).getD #[]) ++ g.dst)
  let sorted (ns : Array Name) : Array Name := (ns.qsort fun a b => a.text < b.text).toList.eraseReps.toArray
  let mut sources : Std.HashMap (String × Array String) (Array Name × Array Name) := {}
  let mut order' := #[]
  for k in order do
    let some (src, dst) := ends[k]? | continue
    let dst := sorted dst
    let k := (k.1, dst.map (·.text))
    unless sources.contains k do order' := order'.push k
    sources := sources.alter k fun o => some (((o.map (·.1)).getD #[]).push src, dst)
  for k in order' do
    let some (srcs, dst) := sources[k]? | continue
    gaps := gaps.push { src := default, dst := dst.toList, why := k.1, sources := srcs.toList }
  let mut out := #[]
  for g in gaps do
    let mut g := g
    for isSource in [true, false] do
      let ns := if isSource then g.sources else g.dst
      let mut side : Option Name := match ns with | [x] => some x | _ => none
      -- A name without a text stands for many, so it is in no set.
      if side.isNone && !ns.isEmpty && (isSource || ns.length > few) && ns.all (fun x => x.text != "") then
        let k := (ns.map (·.text)).toArray
        side := known[k]?
        if side.isNone then
          let s := toString (sets.size + 1)
          sets := sets.push (s, ns)
          known := known.insert k (.ofSet s)
          side := some (.ofSet s)
      if let some x := side then g := if isSource then { g with src := x } else { g with dst := [x] }
    out := out.push g
  return { u with gaps := out, sets }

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
  each (fun d => do name d.name; text d.name.text; text d.file; nat d.first; nat d.last; text d.kind; bool false; bool d.registered; text d.note; bool false) u.decls.toList
  each (fun r => do name r.src; name r.dst; text r.how; text r.at') u.refs.toList
  -- The place is the first word of the reason.
  each (fun g => do
    let at_ := (g.why.splitOn " ").headD ""
    name g.src; each name g.dst; text ((g.why.drop (at_.length + 1)).copy); text at_) u.gaps.toList
  each question asked
  each (fun (s, f) => do text s; name f) u.symbols
  each text u.needs
  nat 0
  each text u.imports
  bool false
  bool false
  each (fun (s, ns) => do text s; each name ns) u.sets.toList
  nat 0
  nat 0

/-! ## The messages -/

inductive Ask where
  | index | having (words : List String) | read (units : List String) | stop

inductive Say where
  | units (names : List String) (asked : List Question)
  | having (rows : List (String × List String))
  | read (units : List (Unit × List Question))
  | failed (why : String)

def say : Say → W
  | .units us qs => do which 0 4; each text us; each question qs
  | .having rows => do which 1 4; each (fun (u, ws) => do text u; each text ws) rows
  | .read us => do which 2 4; each (fun (u, qs) => unit qs u) us
  | .failed why => do which 3 4; text why

def number (n : Nat) : ByteArray := ((nat n).run {}).2.out

/-- The bytes of a message: how many follow, its texts, and then what it says. -/
def message (x : Say) : ByteArray :=
  let p := ((say x).run {}).2
  let b := p.texts.foldl (fun b s => b ++ number s.toUTF8.size ++ s.toUTF8) (number p.texts.size) ++ p.out
  number b.size ++ b

/-- A number, and where it ends. -/
partial def natAt (b : ByteArray) (i : Nat) : Nat × Nat :=
  let x := (b.get! i).toNat
  if x < 128 then (x, i + 1) else let (n, j) := natAt b (i + 1); (x - 128 + 128 * n, j)

def asked (b : ByteArray) : Ask := Id.run do
  let (n, start) := natAt b 0
  let mut (i, texts) := (start, #[])
  for _ in [0:n] do
    let (k, j) := natAt b i
    (i, texts) := (j + k, texts.push ((String.fromUTF8? (b.extract j (j + k))).getD ""))
  let mut which := 0
  while which < 3 && b.get! i == 1 do (which, i) := (which + 1, i + 1)
  if which == 3 then return .stop
  let (count, first) := natAt b (i + 1)
  i := first
  let mut out := []
  for _ in [0:count] do
    let (k, j) := natAt b i
    (i, out) := (j, texts.getD k "" :: out)
  return match which with | 0 => .index | 1 => .having out.reverse | _ => .read out.reverse

/-- The next message of `mitos`, or nothing if it has gone. -/
partial def receive (h : IO.FS.Stream) : IO (Option Ask) := do
  let rec size (n k : Nat) : IO (Option Nat) := do
    let b ← h.read 1
    if b.size == 0 then return none
    let x := (b.get! 0).toNat
    if x < 128 then return some (n + x * k) else size (n + (x - 128) * k) (k * 128)
  let some n ← size 0 1 | return none
  let mut b := ByteArray.empty
  while b.size < n do
    let c ← h.read (n - b.size).toUSize
    if c.size == 0 then return none
    b := b ++ c
  return some (asked b)

end Ir
