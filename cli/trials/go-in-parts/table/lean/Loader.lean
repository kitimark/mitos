import Fmt.Table
import Cli.Found
import Cli.Assemble
import Lean.CompactedRegion
open Fmt Cli Mitos

/-! ### rows to facts -/
def Fmt.Side.region (r : String) : Fmt.Side → Region | .any => .any | .name n => .name n | .group g => .group s!"{r}: {g}"
def setOf (l : List String) : Std.HashSet String := .ofList l
def Fmt.Row.fact (r : String) (rels : List String) : Row → Except String Fact
  | .link u rel a b f n => if rels.contains rel then .ok (.link u ⟨rel, a, b, if n == 0 then f else f ++ ":" ++ toString n⟩) else .error "relation"
  | .hole u rel a b w => if rels.contains rel then .ok (.hole u ⟨rel, a.region r, b.region r, w⟩) else .error "relation"
  | .read u rel w => .ok (.read u rel (if w == "" then r else w))
  | .name u rel n f o g s => .ok (.name u rel n f o g (s.map fun (a, i, j, h) => ⟨n, a, i, j, h⟩))
  | .group n o u f ns w rg l =>
    let own : Cli.Group := { under := if u.isEmpty then [] else [u], files := f.map setOf, registered := rg, loosely := l, names := ns.map setOf, words := w.map (fun ws => setOf (if l then ws.map spelling else ws)) }
    .ok (.group { name := s!"{r}: {n}", own, of := o.map (fun o => s!"{r}: {o}") })
  | .apart w ns => .ok (.apart w ns)
  | .call j => .call <$> Lean.Json.parse j
  | .lostCall a w => .ok (.lostCall a w)

def factsOf (r : String) (rels : List String) (rows : Array Row) : Except String (List Fact) := do return (← rows.mapM (Row.fact r rels)).toList

/-! ### the other loaders -/
def u32 (b : ByteArray) (p : Nat) : Nat := if h : p + 4 ≤ b.size then getLe4 b p h else 0
def oddRow (name : String) (rels : List String) (s : String) : Except String Fact := do Fact.ofJson name rels (← Lean.Json.parse s)
def fromIds (name : String) (rels : List String) (t : Array String) (x : Nat → Nat) (rowPos : Nat) (one : Nat := 0) : Except String Fact :=
  let s (i : Nat) := t.getD (x (rowPos + i) - one) ""
  let side (i : Nat) : Region := let n := x (rowPos + i); match n % 4 with | 0 => .any | 1 => .name (t.getD (n / 4 - one) "") | _ => .group s!"{name}: {t.getD (n / 4 - one) ""}"
  match x rowPos with
  | 1 => let n := x (rowPos + 6); .ok (.link (s 1) ⟨s 2, s 3, s 4, if n == 0 then s 5 else s 5 ++ ":" ++ toString n⟩)
  | 2 => .ok (.hole (s 1) ⟨s 2, side 3, side 4, s 5⟩)
  | 3 => .ok (.read (s 1) (s 2) (s 3))
  | 4 => .ok (.name (s 1) (s 2) (s 3) (if x (rowPos + 4) == 0 then none else some (t.getD (x (rowPos + 4) - 1) "")) none false none)
  | 5 => oddRow name rels (s 1)
  | _ => .error "row"

def loadFix (name : String) (rels : List String) (b : ByteArray) : Except String (List Fact) := do
  if b.size < 20 || b[0]! != 77 || b[1]! != 70 || b[3]! != 1 || u32 b 4 != b.size || u32 b 8 != (sumFrom b 12 2166136261).toNat then throw "not whole"
  let ns := u32 b 12; let nr := u32 b 16; let ro := 20 + 4 * (ns + 1); let so := ro + 28 * nr
  let mut t := Array.mkEmpty ns
  for i in [0:ns] do
    let some s := String.fromUTF8? (b.extract (so + u32 b (20 + 4 * i)) (so + u32 b (24 + 4 * i))) | throw "text"
    t := t.push s
  let mut out := Array.mkEmpty nr
  for i in [0:nr] do
    out := out.push (← fromIds name rels t (fun k => u32 b (ro + 28 * i + 4 * k)) 0)
  return out.toList

@[extern "mitos_lite"] opaque lite (f : @& String) : IO (Array String × Array Nat)
def loadLite (name : String) (rels : List String) (f : String) : IO (List Fact) := do
  let (t, r) ← lite f
  let mut out := Array.mkEmpty (r.size / 7)
  for i in [0:r.size / 7] do out := out.push (← IO.ofExcept (fromIds name rels t (fun k => r.getD (7 * i + k) 0) 0 1))
  return out.toList

/-- MessagePack: only what the writer uses: arrays, small numbers and texts. -/
def be (b : ByteArray) (p n : Nat) : Nat := (List.range n).foldl (fun a i => a * 256 + (b.get! (p + i)).toNat) 0
def packLen (b : ByteArray) (p : Nat) : Option (Nat × Nat) :=
  if p ≥ b.size then none else
  let c := (b.get! p).toNat
  if c / 16 == 9 then some (c % 16, p + 1) else if c == 0xdc && p + 3 ≤ b.size then some (be b (p + 1) 2, p + 3) else if c == 0xdd && p + 5 ≤ b.size then some (be b (p + 1) 4, p + 5) else none
def packText (b : ByteArray) (p : Nat) : Option (String × Nat) :=
  if p ≥ b.size then none else
  let c := (b.get! p).toNat
  let go (n p : Nat) := if p + n ≤ b.size then (String.fromUTF8? (b.extract p (p + n))).map (·, p + n) else none
  if c / 32 == 5 then go (c % 32) (p + 1) else if c == 0xd9 && p + 2 ≤ b.size then go (be b (p + 1) 1) (p + 2) else if c == 0xda && p + 3 ≤ b.size then go (be b (p + 1) 2) (p + 3)
  else if c == 0xdb && p + 5 ≤ b.size then go (be b (p + 1) 4) (p + 5) else none
def loadPack (name : String) (rels : List String) (b : ByteArray) : Except String (List Fact) := do
  let get {α : Type} : Option α → Except String α | some a => .ok a | none => .error "not whole"
  let (n, p) ← get (packLen b 0)
  let mut p := p
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    let (m, q) ← get (packLen b p)
    if q ≥ b.size then throw "not whole"
    let k := (b.get! q).toNat
    p := q + 1
    let mut xs : Array String := Array.mkEmpty m
    for _ in [1:m] do
      let (s, q) ← get (packText b p)
      xs := xs.push s; p := q
    let s (i : Nat) := xs.getD i ""
    let side (a g : String) : Region := if a != "" then .name a else if g != "" then .group s!"{name}: {g}" else .any
    out := out.push (← match k with
      | 1 => .ok (.link (s 0) ⟨s 1, s 2, s 3, s 4⟩)
      | 2 => .ok (.hole (s 0) ⟨s 1, side (s 2) (s 3), side (s 4) (s 5), s 6⟩)
      | 3 => .ok (.read (s 0) (s 1) (s 2))
      | 4 => .ok (.name (s 0) (s 1) (s 2) (if s 3 == "" then none else some (s 3)) none false none)
      | 5 => oddRow name rels (s 0)
      | _ => .error "row")
  if p != b.size then throw "more"
  return out.toList

/-! ### parts -/
def loadParts (r : String) (rels : List String) (dir : String) : IO (List Fact) := do
  let mut out := #[]
  for e in ← System.FilePath.readDir dir do
    let some rows := decode (← IO.FS.readBinFile e.path) | throw (.userError s!"{e.fileName} is not whole")
    for x in rows do out := out.push (← IO.ofExcept (x.fact r rels))
  return out.toList
def loadShared (r : String) (rels : List String) (dir : String) : IO (List Fact) := do
  let b ← IO.FS.readBinFile (dir ++ "/!names")
  let some (n, p) := getVar b 12 | throw (.userError "names")
  let some (t, _) := getMany (getText b) n #[] p | throw (.userError "names")
  let mut out := #[]
  for e in ← System.FilePath.readDir dir do
    if e.fileName == "!names" then continue
    let b ← IO.FS.readBinFile e.path
    let some (m, p) := getVar b 12 | throw (.userError "n")
    let some (rows, _) := getMany (getRow b t) m #[] p | throw (.userError "rows")
    for x in rows do out := out.push (← IO.ofExcept (x.fact r rels))
  return out.toList

/-! ### timing -/
def digest (f : Found) : String :=
  let l := f.links.foldl (fun h x => h + hash x) 0
  let h := f.holes.foldl (fun h x => h + hash x) 0
  let n := f.names.foldl (fun h x => h + hash x) 0
  let g := f.groups.fold (fun h k g => h + hash (k, g.under) + hash (g.words.map (·.size))) 0
  s!"{f.links.length} links {f.holes.length} holes {f.names.length} names {hash (l, h, n, g, f.homes.size, f.apart.size)}"
@[noinline] def sizes (I : Index) : Nat := I.size
unsafe def main (as : List String) : IO Unit := do
  let [base, name, kind] := as | throw (.userError "loader <base> <go|ts> <kind>")
  let rels := ["uses", "can-be", "takes", "sends", "serves"]
  let t0 ← IO.monoNanosNow
  let mut size := 0
  let sec (a b : Nat) := let x := (b - a) / 100000; s!"{x / 10}.{x % 10}ms"
  if kind == "region" then
    let (f, r) ← CompactedRegionRead (base ++ ".region")
    let t1 ← IO.monoNanosNow
    let some l := f.1.links[0]? | throw (.userError "no link")
    let some look := (f.2.look (l.rel, .src, l.src)).head? | throw (.userError "no look")
    let t2 ← IO.monoNanosNow
    IO.println s!"{kind}\tload {sec t0 t1}\tone look {sec t1 t2}\tmmap {r}\t{look.src}\t{digest f.1}"
    return
  let bytes (e : String) := IO.FS.readBinFile (base ++ e)
  let facts ← match kind with
    | "jsonl" | "gz" =>
      let text ← if kind == "gz" then do pure (← IO.Process.run { cmd := "gzip", args := #["-dc", base ++ ".jsonl.gz"] }) else IO.FS.readFile (base ++ ".jsonl")
      let ls := lines text
      IO.ofExcept (ls.mapM fun l => do Fact.ofJson name rels (← Lean.Json.parse l))
    | "mtf" => do
      let b ← bytes ".mtf"
      size := b.size
      let some rows := decode b | throw (.userError "refused")
      let t ← IO.monoNanosNow
      IO.eprintln s!"  rows alone {sec t0 t}"
      IO.ofExcept (factsOf name rels rows)
    | "fix" => do IO.ofExcept (loadFix name rels (← bytes ".fix"))
    | "msgpack" => do IO.ofExcept (loadPack name rels (← bytes ".msgpack"))
    | "sqlite" => loadLite name rels (base ++ ".sqlite")
    | "own" => loadParts name rels (base ++ ".parts-own")
    | "shared" => loadShared name rels (base ++ ".parts-shared")
    | _ => throw (.userError "kind")
  let t1 ← IO.monoNanosNow
  let f ← IO.ofExcept (Found.ofFacts facts)
  let t2 ← IO.monoNanosNow
  let I := index f.links
  let n := sizes I
  let t3 ← IO.monoNanosNow
  IO.println s!"{kind}\tto facts {sec t0 t1}\tto Found {sec t1 t2}\tto Index {sec t2 t3}\ttotal {sec t0 t3}\t{n} keys\t{digest f}"
  if (← IO.getEnv "SAVE").isSome then
    let t4 ← IO.monoNanosNow
    discard <| Lean.CompactedRegion.save (base ++ ".region") `x (f, I) #[] none
    IO.println s!"region saved in {sec t4 (← IO.monoNanosNow)}"
where
  CompactedRegionRead (p : String) : IO ((Found × Index) × Bool) := do
    let (f, r) ← Lean.CompactedRegion.read (α := Found × Index) p #[]
    return (f, r.isMemoryMapped)
