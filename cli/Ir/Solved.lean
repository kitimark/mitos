module

public import Ir.Only
meta import Ir.Only

public section

/-!
# The answer for the exact rule

A list of what is new. Places that lead to each other become one, so their values are there once. Nothing here is trusted: `closed` looks at the result.
-/

namespace Ir.Only
open Std

structure Net (σ : Type) where
  place : ST.Ref σ (HashMap Name Nat)
  valId : ST.Ref σ (HashMap Val Nat)
  val : ST.Ref σ (Array Val)
  actId : ST.Ref σ (HashMap Act Nat)
  act : ST.Ref σ (Array Act)
  /-- A place that is one with another one leads to it. -/
  up : ST.Ref σ (Array Nat)
  vals : ST.Ref σ (Array Bag)
  /-- Values that nobody was told of yet. -/
  new : ST.Ref σ (Array (Array Nat))
  acts : ST.Ref σ (Array Bag)
  to : ST.Ref σ (Array Bag)
  goes : ST.Ref σ (HashSet (String × String × String))
  work : ST.Ref σ (Array Nat)
  todo : ST.Ref σ (Array Clause)
  /-- Edges that were looked at for a ring. -/
  tried : ST.Ref σ (HashSet (Nat × Nat))
  rings : ST.Ref σ (Array (Nat × Nat))
  facts : ST.Ref σ Nat
  /-- Names that only one load writes, and the one that reads this part of this place. -/
  alone : ST.Ref σ (HashSet Name)
  part : ST.Ref σ (HashMap (Nat × String) Name)
  /-- Of two places that became one: who waited at the second one, where it led, and what these did not hear yet. -/
  late : ST.Ref σ (Array (Nat × List Nat × List Nat × List Nat))
  /-- Places and acts there that can be a load which another one does already. -/
  pend : ST.Ref σ (Array (Nat × Nat))


variable {σ : Type}

def Net.find (N : Net σ) (i : Nat) : ST σ Nat := do
  let mut r := i
  let up ← N.up.get
  for _ in [0:1000000] do
    let u := up[r]!
    if u == r then break
    r := u
  return r
def Net.root (N : Net σ) (i : Nat) : ST σ Nat := do
  let r ← N.find i
  if r != i then N.up.modify (·.set! i r)
  return r

def Net.idOf (N : Net σ) (p : Name) : ST σ Nat := do
  match (← N.place.get)[p]? with
  | some i => N.root i
  | none =>
    let i := (← N.up.get).size
    N.place.modify (·.insert p i); N.up.modify (·.push i); N.vals.modify (·.push {}); N.new.modify (·.push #[]); N.acts.modify (·.push {}); N.to.modify (·.push {})
    return i
def Net.valOf (N : Net σ) (v : Val) : ST σ Nat := do
  match (← N.valId.get)[v]? with
  | some i => return i
  | none => let i := (← N.val.get).size; N.valId.modify (·.insert v i); N.val.modify (·.push v); return i
def Net.actOf (N : Net σ) (w : Act) : ST σ Nat := do
  match (← N.actId.get)[w]? with
  | some i => return i
  | none => let i := (← N.act.get).size; N.actId.modify (·.insert w i); N.act.modify (·.push w); return i

def Net.put (N : Net σ) (p v : Nat) : ST σ _root_.Unit := do
  if (← N.vals.get)[p]!.has v then return
  N.vals.modify (·.modify p (·.add v))
  let first := (← N.new.get)[p]!.isEmpty
  N.new.modify (·.modify p (·.push v))
  N.facts.modify (· + 1)
  if first then N.work.modify (·.push p)

/-- Puts all that is at `a` at `q`. If both then have as many, they can be in a ring. -/
def Net.pour (N : Net σ) (a q : Nat) (vs : List Nat) : ST σ _root_.Unit := do
  for v in vs do N.put q v
  let sets ← N.vals.get
  if sets[q]!.size > 1 && sets[a]!.size == sets[q]!.size then
    unless (← N.tried.get).contains (a, q) do N.tried.modify (·.insert (a, q)); N.rings.modify (·.push (q, a))

/-- Makes one place of two. What was told on one side is told there no more: each side hears of what only the other one had. -/
def Net.one (N : Net σ) (a b : Nat) : ST σ _root_.Unit := do
  let a ← N.root a
  let b ← N.root b
  if a == b then return
  let size (i : Nat) : ST σ Nat := return (← N.vals.get)[i]!.size + (← N.to.get)[i]!.size
  let (a, b) := if (← size a) < (← size b) then (b, a) else (a, b)
  let take (r : ST.Ref σ (Array Bag)) : ST σ Bag := do let l := (← r.get)[b]!; r.modify (·.set! b {}); return l
  N.up.modify (·.set! b a)
  let vb ← take N.vals
  let wb := (← take N.acts).list
  let tb := (← take N.to).list
  let nb := HashSet.ofArray (← N.new.get)[b]!
  N.new.modify (·.set! b #[])
  let na := HashSet.ofArray (← N.new.get)[a]!
  -- What `a` has and waits with, and what comes now, all hear. The rest of `a` only who was at `b`.
  let less := (← N.vals.get)[a]!.list.filter fun v => !na.contains v && (!vb.has v || nb.contains v)
  for v in vb.list do N.put a v
  for w in wb do
    N.acts.modify (·.modify a fun s => if s.has w then s else s.add w)
    N.pend.modify (·.push (a, w))
  for t in tb do N.to.modify (·.modify a fun s => if s.has t then s else s.add t)
  unless less.isEmpty || wb.isEmpty && tb.isEmpty do N.late.modify (·.push (a, wb, tb, less))
  unless na.isEmpty do N.work.modify (·.push a)

/-- Is there a way from `a` to `b`? Then all on it are one. -/
partial def Net.ring (N : Net σ) (a b : Nat) : ST σ _root_.Unit := do
  let a ← N.root a
  let b ← N.root b
  if a == b then return
  let want := (← N.vals.get)[b]!.size
  let rec go (x : Nat) (seen : HashSet Nat) : ST σ (Bool × HashSet Nat) := do
    if x == b then return (true, seen)
    if seen.size > 3000 then return (false, seen)
    let mut seen := seen.insert x
    for y in (← N.to.get)[x]!.list do
      let y ← N.root y
      if seen.contains y then continue
      if (← N.vals.get)[y]!.size != want then continue -- in a ring that is done all have the same
      let (yes, s) ← go y seen
      seen := s
      if yes then
        N.one y b
        return (true, seen)
    return (false, seen)
  let (yes, _) ← go a ∅
  if yes then N.one a b

/-- All places that lead to each other become one (Tarjan). `ring` finds only those that one new way closes. -/
def Net.rounds (N : Net σ) : ST σ _root_.Unit := do
  let n := (← N.up.get).size
  let mut root := Array.replicate n 0
  for i in [0:n] do root := root.set! i (← N.find i)
  let to ← N.to.get
  let mut num := Array.replicate n 0   -- 0: not seen
  let mut low := Array.replicate n 0
  let mut on := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut k := 0
  let mut pairs : Array (Nat × Nat) := #[]
  for s in [0:n] do
    if root[s]! != s || num[s]! != 0 then continue
    k := k + 1
    num := num.set! s k; low := low.set! s k; on := on.set! s true; stack := stack.push s
    let mut path : Array (Nat × List Nat) := #[(s, to[s]!.list)]
    repeat
      let some (x, ys) := path.back? | break
      path := path.pop
      match ys with
      | y :: ys =>
        path := path.push (x, ys)
        let y := root[y]!
        if num[y]! == 0 then
          k := k + 1
          num := num.set! y k; low := low.set! y k; on := on.set! y true; stack := stack.push y
          path := path.push (y, to[y]!.list)
        else if on[y]! then low := low.set! x (min low[x]! num[y]!)
      | [] =>
        if let some (p, _) := path.back? then low := low.set! p (min low[p]! low[x]!)
        if low[x]! == num[x]! then
          repeat
            let y := stack.back!
            stack := stack.pop
            on := on.set! y false
            if y == x then break
            pairs := pairs.push (x, y)
  for (a, b) in pairs do N.one a b

/-- Two loads of one part of one place give the same. A name that nothing else writes is then one with the other. -/
def Net.loads (N : Net σ) : ST σ _root_.Unit := do
  repeat
    let some (p, w) := (← N.pend.get).back? | break
    N.pend.modify (·.pop)
    let .load d f := (← N.act.get)[w]! | continue
    if !(← N.alone.get).contains d then continue
    let p ← N.root p
    match (← N.part.get)[(p, f)]? with
    | none => N.part.modify (·.insert (p, f) d)
    | some e => if d != e then
      let a ← N.idOf d
      let b ← N.idOf e
      if a != b then
        N.one a b
/-- The clauses that wait, until each is true of the net. -/
def Net.take (N : Net σ) (L : Rules) (K : Code) : ST σ _root_.Unit := do
  repeat
    let some x := (← N.todo.get).back? | break
    N.todo.modify (·.pop)
    match x with
    | .put p v => N.put (← N.idOf p) (← N.valOf v)
    | .goes a b w => N.goes.modify (·.insert (a, b, w))
    | .link a q =>
      let a ← N.idOf a
      let q ← N.idOf q
      if a != q && !(← N.to.get)[a]!.has q then
        N.to.modify (·.modify a (·.add q))
        N.pour a q (← N.vals.get)[a]!.list
    | .on p w =>
      let p ← N.idOf p
      let k ← N.actOf w
      unless (← N.acts.get)[p]!.has k do
        N.acts.modify (·.modify p (·.add k))
        N.pend.modify (·.push (p, k))
        for v in (← N.vals.get)[p]!.list do
          for c in react L K w (← N.val.get)[v]! do N.todo.modify (·.push c)

/-- Who waits tells what is new, and who stood at a place that is now one with another one. -/
def Net.tell (N : Net σ) (L : Rules) (K : Code) (p : Nat) (acts to vs : List Nat) : ST σ _root_.Unit := do
  for q in to do
    let q ← N.root q
    if q != p then N.pour p q vs
  for w in acts do
    let w := (← N.act.get)[w]!
    for v in vs do
      for c in react L K w (← N.val.get)[v]! do N.todo.modify (·.push c)
      N.take L K
/-- Joins what has to be one, and tells each side what the other one had. -/
def Net.join (N : Net σ) (L : Rules) (K : Code) : ST σ _root_.Unit := do
  repeat
    N.loads
    let some (a, acts, to, vs) := (← N.late.get).back? | break
    N.late.modify (·.pop)
    N.tell L K (← N.root a) acts to vs

/-- A place that only one copy writes has what the place has that it is copied from. -/
def copies (us : List Unit) : HashMap Name Name := Id.run do
  let mut wrote : HashMap Name (Option Name) := ∅
  let once (t : HashMap Name (Option Name)) (d : Name) (s : Option Name) := t.insert d (if t.contains d then none else s)
  for u in us do
    for F in u.fns do for p in F.params ++ F.outs do wrote := wrote.insert p none
    for s in u.steps do match s with
      | .copy d x => wrote := once wrote d x
      | .is d _ | .load d _ _ | .join d _ _ | .dark d _ => wrote := once wrote d none
      | .call c => for o in c.outs do wrote := wrote.insert o none
      | .store .. => pure ()
  let mut one : HashMap Name Name := ∅
  for (d, x) in wrote do if let some x := x then if d.word == "" && !(d.text.endsWith "]" || d.text.endsWith "}") then one := one.insert d x
  return one
/-- The names that one load writes, and nothing else of the code. -/
def loads (us : List Unit) : HashSet Name := Id.run do
  let mut wrote : HashMap Name Bool := ∅
  let once (t : HashMap Name Bool) (d : Name) (l : Bool) := t.insert d (l && !t.contains d)
  for u in us do
    for F in u.fns do for p in F.params ++ F.outs do wrote := wrote.insert p false
    for s in u.steps do match s with
      | .load d _ _ => wrote := once wrote d true
      | .copy d _ | .is d _ | .join d _ _ | .dark d _ => wrote := once wrote d false
      | .call c => for o in c.outs do wrote := wrote.insert o false
      | .store .. => pure ()
  return wrote.fold (fun s d l => if l && d.word == "" && !(d.text.endsWith "]" || d.text.endsWith "}") then s.insert d else s) ∅
def solved (L : Rules) (K : Code) (us : List Unit) (stop : Nat) : Ans × Nat := runST fun σ => do
  let N : Net σ := { place := ← ST.mkRef ∅, valId := ← ST.mkRef ∅, val := ← ST.mkRef #[], actId := ← ST.mkRef ∅, act := ← ST.mkRef #[], up := ← ST.mkRef #[],
                     vals := ← ST.mkRef #[], new := ← ST.mkRef #[], acts := ← ST.mkRef #[], to := ← ST.mkRef #[], goes := ← ST.mkRef ∅, work := ← ST.mkRef #[],
                     todo := ← ST.mkRef #[], tried := ← ST.mkRef ∅, rings := ← ST.mkRef #[], facts := ← ST.mkRef 0,
                     alone := ← ST.mkRef (loads us), part := ← ST.mkRef ∅, pend := ← ST.mkRef #[], late := ← ST.mkRef #[] }
  for (d, x) in copies us do N.one (← N.idOf x) (← N.idOf d)
  for c in start L K us do
    N.todo.modify (·.push c)
    N.take L K
  N.join L K
  -- First in, first out: a place that waits collects what comes to it, and tells it once.
  let mut now : Array Nat := #[]
  let mut at' := 0
  -- A search of all places costs as much as some 100,000 facts.
  let mut next := 500000
  repeat
    if (← N.facts.get) > next then
      next := next + next / 3
      N.rounds
      N.join L K
    if at' ≥ now.size then
      now ← N.work.get
      at' := 0
      N.work.set #[]
    let some p := now[at']? | break
    if (← N.facts.get) > stop then break
    at' := at' + 1
    if (← N.find p) != p then continue
    let vs := (← N.new.get)[p]!.toList
    N.new.modify (·.set! p #[])
    if vs.isEmpty then continue
    N.tell L K p (← N.acts.get)[p]!.list (← N.to.get)[p]!.list vs
    let rs ← N.rings.get
    N.rings.set #[]
    for (a, b) in rs do N.ring a b
    N.join L K
  -- All numbers become those of the place that they are one with. Each part is taken out, so that it is not there twice.
  let take {α : Type} (x : ST.Ref σ α) (e : α) : ST σ α := x.modifyGet fun a => (a, e)
  take N.tried ∅ |> discard
  let n := (← N.up.get).size
  let mut root := Array.replicate n 0
  for i in [0:n] do root := root.set! i (← N.find i)
  let to := (← take N.to #[]).mapIdx fun i b => (b.list.map (root[·]!)).foldl (fun (s : Bag) j => if j == i || s.has j then s else s.add j) {}
  return ({ place := (← take N.place ∅).map fun _ i => root[i]!, valId := ← take N.valId ∅, val := ← take N.val #[], actId := ← take N.actId ∅, act := ← take N.act #[],
            vals := ← take N.vals #[], acts := ← take N.acts #[], to, goes := ← take N.goes ∅ }, ← N.facts.get)

/-! ### Two kinds of a store through a value that is not known

An object never leaves the project. A store through a value that a `dark` step gave can write it, and one through a value that came from outside cannot. -/

private def stores (x : Step) : List Unit :=
  let n (t : String) : Name := ⟨"u", t, t⟩
  [{ name := "u", impls := []
     fns := [{ name := n "start", line := "", method := false, params := [], outs := [] }, { name := n "target", line := "", method := false, params := [], outs := [] }]
     steps := [.is (n "o") (.obj (n "object") 0), x, .is (n "t") (.func (n "target")), .store (n "x") ".f" (n "t"), .load (n "f") (n "o") ".f",
       .call { site := ⟨"u", "start", "1"⟩, callee := .value (n "f"), args := [], outs := [] }] }]
private def ways (x : Step) : Bool := let us := stores x; let (S, _) := solved {} (Code.of us) us 100000; closed {} (Code.of us) S us && S.goes.contains ("start", "target", "")

#guard ways (.dark ⟨"u", "x", "x"⟩ "nobody knows")
#guard !ways (.is ⟨"u", "x", "x"⟩ (.obj outside 0))

end Ir.Only
