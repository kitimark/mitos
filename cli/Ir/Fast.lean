module

public import Ir.Solve

public section

/-! # The same values, for a whole program, with a list of what is new. Nothing here is trusted either. -/

namespace Ir
open Std

/-- A value of the code outside of the project. It can lead to all that got outside. -/
def outside : Name := ⟨"", "", "outside"⟩
def lib : Val := .obj outside 0

inductive When where
  | load (d : Nat) (path : String)
  | store (s : Nat) (path : String)
  | join (d other : Nat) (first : Bool)
  | call (c : Call)
  /-- What gets outside. -/
  | out
  /-- What a library can run at one call. What comes back from there is in the library's hands too. -/
  | ran (box : Nat)
  /-- The first argument of a library gets the others. -/
  | fill (others : List Nat)

structure Net where
  ids : HashMap Name Nat := ∅
  names : Array Name := #[]
  valIds : HashMap Val Nat := ∅
  valOf : Array Val := #[]
  has : Array (HashSet Nat) := #[]
  to : Array (Array Nat) := #[]
  edge : HashSet (Nat × Nat) := ∅
  when : Array (Array When) := #[]
  work : Array (Nat × Nat) := #[]
  facts : Nat := 0
  opened : HashSet Nat := ∅
  did : HashSet (String × String × String × String) := ∅

abbrev N := StateM Net

def idOf (p : Name) : N Nat := do
  match (← get).ids[p]? with
  | some i => return i
  | none => modifyGet fun s => (s.names.size, { s with ids := s.ids.insert p s.names.size, names := s.names.push p, has := s.has.push ∅, to := s.to.push #[], when := s.when.push #[] })
def valId (v : Val) : N Nat := do
  match (← get).valIds[v]? with
  | some i => return i
  | none => modifyGet fun s => (s.valOf.size, { s with valIds := s.valIds.insert v s.valOf.size, valOf := s.valOf.push v })
def put (p v : Nat) : N _root_.Unit := modify fun s =>
  if s.has[p]!.contains v then s else
    let { ids, names, valIds, valOf, has, to, edge, when, work, facts, did, opened } := s
    { ids, names, valIds, valOf, did, opened, has := has.modify p (·.insert v), to, edge, when, work := work.push (p, v), facts := facts + 1 }
def link (a q : Nat) : N _root_.Unit := do
  if a == q || (← get).edge.contains (a, q) then return
  modify fun s => { s with edge := s.edge.insert (a, q), to := s.to.modify a (·.push q) }
  for v in (← get).has[a]!.toList do put q v

/-- What the library got at this call. Its results can lead there. -/
def box (c : Call) : Name := ⟨c.site.unit, "", s!"{c.site.word} {c.site.text} {(c.outs.head?.getD default).text} box"⟩
/-- What a package keeps, from calls that give nothing back. -/
def keptBy (u : String) : Name := ⟨u, "", "kept"⟩

structure Rules where
  /-- Functions that code outside of the project can call by name. -/
  api : Fn → Bool := fun _ => false
  /-- These functions keep nothing. A person checks each row. -/
  forgets : List String := []
  stop : Nat := 1000000000
  /-- What these give is not known: they make a value from a type. -/
  dark : List String := []
  /-- A call of the first can run what the second got. -/
  opens : String → List String := fun _ => []

/-- All values at all places of these units. `exact`: only what gets outside can be called from there. Else each method, and each function that is used as a value. -/
def whole (rules : Rules) (exact : Bool) (units : Array Unit) : Sol × Nat × Net :=
  let fns := group (·.name) (units.toList.flatMap (·.fns))
  let impls := group (fun i : Impl => (i.type, i.word)) (units.toList.flatMap (·.impls))
  let byType := group (·.type) (units.toList.flatMap (·.impls))
  let on (p : Nat) (w : When) (act : When → Nat → Nat → N _root_.Unit) (any : Nat) : N _root_.Unit := do
    modify fun s => { s with when := s.when.modify p (·.push w) }
    for v in (← get).has[p]!.toList do act w v any
  /- A call of code that nobody gave. -/
  let ext (act : When → Nat → Nat → N _root_.Unit) (c : Call) (f : Option Name) (any : Nat) : N _root_.Unit := do
    let key := (c.site.word, c.site.text ++ String.join (c.args.map (·.text)), (c.outs.head?.getD default).text, (f.getD default).text)
    if !exact then for o in c.outs do put (← idOf o) any
    else if (← get).did.contains key then return
    else
      modify fun s => { s with did := s.did.insert key }
      let as ← ((match c.callee with | .value p => [p] | _ => []) ++ c.args |>.filter (·.text != "")).mapM idOf
      for a in as do link a (← idOf outside)
      let b ← idOf ((box c).sub "[*]")
      for a in as do link a b
      on b (.ran b) act any
      let unclear := match f with | some f => rules.dark.contains f.text | none => false
      let made ← valId (.obj (box c) 0)
      for o in c.outs do put (← idOf o) (if unclear then any else made)
      if let some f := f then
        unless rules.forgets.any (f.text.startsWith ·) do
          if f.text.startsWith "(" then if let a :: r := as then on a (.fill r) act any
          else if c.outs.isEmpty then for a in as do link a (← idOf ((keptBy f.unit).sub "[*]"))
        link (← idOf ((keptBy f.unit).sub "[*]")) b
        for k in rules.opens f.text do link (← idOf ⟨f.unit, "", k⟩) b
        if f.text.startsWith "set " then for a in as do link a (← idOf f)
  let back (act : When → Nat → Nat → N _root_.Unit) (c : Call) (f : Name) (any : Nat) : N _root_.Unit := do
    match fns.getD f [] with
    | [] => ext act c (some f) any
    | Fs => for F in Fs do
      if exact then for (a, q) in c.args.zip F.params do link (← idOf a) (← idOf q)
      for (o, r) in c.outs.zip F.outs do link (← idOf r) (← idOf o)
  let rec act (k : Nat) (w : When) (v any : Nat) : N _root_.Unit := do
    let k + 1 := k | return
    let act := act k
    let x := (← get).valOf[v]!
    match w, x with
    | .out, .func f => for F in fns.getD f [] do
      for q in F.params do put (← idOf q) (← valId lib)
      for o in F.outs do link (← idOf o) (← idOf outside)
    | .out, .inst t => for i in byType.getD t [] do for F in fns.getD i.fn [] do
      for q in F.params.take 1 do put (← idOf q) v
      for q in F.params.drop 1 do put (← idOf q) (← valId lib)
      for o in F.outs do link (← idOf o) (← idOf outside)
    | .out, .obj o n => if o != outside then
      unless o.text.endsWith " box" do put (← idOf o) (← valId lib) -- the library can write a variable whose address it has
      for x in parts "[*]" n do link (← idOf (o.sub x)) (← idOf outside)
    | .out, _ => pure ()
    | .ran b, .func f => for F in fns.getD f [] do for o in F.outs do link (← idOf o) b
    | .ran _, _ => pure ()
    | .fill r, .obj o _ => if o != outside then for a in r do link a (← idOf (o.sub "[*]"))
    | .fill _, _ => pure ()
    | .store s f, .obj o _ => link s (← idOf (if exact && o == outside then o else o.sub f))
    | .store s _, .any => if exact then link s (← idOf outside)
    | .store .., _ => pure ()
    | .load d _, .any => put d any
    | .load d f, .obj o n =>
      if exact && o == outside then put d v else
        for x in parts f n do link (← idOf (o.sub x)) d
        if exact && o.text.endsWith " box" then -- it can be a part of what the library got
          let b ← idOf (o.sub "[*]")
          let e ← idOf (o.sub "[*] in it")
          link b d
          link e d
          unless (← get).opened.contains b do
            modify fun s => { s with opened := s.opened.insert b }
            for x in [b, e] do -- and a part of a part
              on x (.load e "") act any
              on x (.load e "[*]") act any
    | .load .., _ => pure ()
    | .join d b first, x =>
      unless (← get).has[d]!.contains any do
        for w in (← get).has[b]!.toList do
          let y := (← get).valOf[w]!
          let z := if first then x.join y else y.join x
          if (← get).has[d]!.size > 40 || z.pieces.length > 12 || z.pieces.any (·.length > 2000) then put d any else put d (← valId z)
    | .call c, .any => if exact then ext act c none any
                       for o in c.outs do put (← idOf o) any
    | .call c, .obj o _ => if exact && (o == outside || o.text.endsWith " box") then
        ext act c none any
        if o == outside then for o in c.outs do put (← idOf o) v
    | .call c, .func f => if c.callee matches .value _ then back act c f any
    | .call c, .inst t => if let .method _ m := c.callee then for i in impls.getD (t, m.word) [] do back act c i.fn any
    | _, _ => pure ()
  let act := act 20
  let run : N _root_.Unit := do
    let any ← valId .any
    if exact then on (← idOf outside) .out act any
    for u in units do
      if exact then for F in u.fns do if rules.api F then put (← idOf outside) (← valId (.func F.name))
      for F in u.fns do if F.method && !exact then for q in F.params do put (← idOf q) any
      for s in u.steps do match s with
        | .is d v =>
          put (← idOf d) (← valId v)
          if let .func f := v then if !exact then for F in fns.getD f [] do for q in F.params do put (← idOf q) any
        | .copy d s => link (← idOf s) (← idOf d)
        | .dark d _ => put (← idOf d) any
        | .store p f s => on (← idOf p) (.store (← idOf s) f) act any
        | .load d p f => on (← idOf p) (.load (← idOf d) f) act any
        | .join d a b => on (← idOf a) (.join (← idOf d) (← idOf b) true) act any; on (← idOf b) (.join (← idOf d) (← idOf a) false) act any
        | .call c => match c.callee with
          | .known f =>
            if !exact then for F in fns.getD f [] do for (a, q) in c.args.zip F.params do link (← idOf a) (← idOf q)
            back act c f any
          | .value p | .method p _ => on (← idOf p) (.call c) act any
    repeat
      let some (p, v) := (← get).work.back? | break
      if (← get).facts > rules.stop then break
      modify fun s => { s with work := s.work.pop }
      for q in (← get).to[p]! do put q v
      for w in (← get).when[p]! do act w v any
  let (_, s) := run.run {}
  ({ vals := fun p => match s.ids[p]? with | some i => s.has[i]!.toList.map (s.valOf[·]!) | none => [], need := fun _ => true, loose := false }, s.facts, s)

end Ir
