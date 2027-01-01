module

public import Ir.Check
public import Std.Data.HashSet

public section

/-! # Values for the places that a question needs. Nothing here is trusted: `check` looks at the result. -/

namespace Ir
open Std

structure State where
  units : Array Unit := #[]
  names : List String := []
  seen : HashSet String := ∅
  having : HashMap String (List String) := ∅
  need : HashSet Name := ∅
  vals : HashMap Name (List Val) := ∅
  /-- Places that stay open, since too many units can write them. -/
  given : HashSet Name := ∅
  loose : Bool := false
  /-- Units that have a function whose results are needed. -/
  wanted : HashSet String := ∅
  project : HashSet String := ∅
  rounds : Nat := 0
  asked : Nat := 0
  changed : Bool := false

abbrev M := StateT State IO

def want (p : Name) : M _root_.Unit := do
  unless (← get).need.contains p do modify fun s => { s with need := s.need.insert p, changed := true }
def add (p : Name) (v : Val) : M _root_.Unit := do
  let old := (← get).vals.getD p []
  unless old.contains v do modify fun s => { s with vals := s.vals.insert p (v :: old), changed := true }
def has (p : Name) : M (List Val) := return (← get).vals.getD p []
def needed (p : Name) : M Bool := return (← get).need.contains p
def flow (a q : Name) : M _root_.Unit := do want a; for v in ← has a do add q v

def State.sol (s : State) : Sol := { vals := fun p => s.vals.getD p [], need := s.need.contains, loose := s.loose }
def State.read (s : State) : Read := { units := s.units.toList, names := s.names, having := fun w => s.having.getD w [] }

/-- One pass over what was read. -/
def pass (T : Protocol) (units : Array Unit) (fns : HashMap Name (List Fn)) (impls : HashMap (String × String) (List Impl)) : M _root_.Unit := do
  for u in units do
    for F in u.fns do
      if F.method then for q in F.params do if ← needed q then add q .any
    for s in u.steps do
      match s with
      | .is d v =>
        if ← needed d then add d v
        if let .func f := v then
          let k := if kept T d && !(← get).loose then 1 else 0
          for F in fns.getD f [] do for q in F.params.drop k do if ← needed q then add q .any
      | .copy d s => if ← needed d then flow s d
      | .dark d _ => if ← needed d then add d .any
      | .store p f x =>
        want p
        for v in ← has p do match v with
          | .any => for q in (← get).need.toList do if Hit f q then add q .any
          | .obj o _ => if ← needed (o.sub f) then flow x (o.sub f)
          | _ => pure ()
      | .load d p f => if ← needed d then
        want p
        for v in ← has p do match v with
          | .any => add d .any
          | .obj o n => for x in parts f n do flow (o.sub x) d
          | _ => pure ()
      | .join d a b => if ← needed d then
        want a; want b
        let old ← has d
        unless old.contains .any do
          let xs ← has a
          let ys ← has b
          let new := (xs.flatMap fun v => ys.map fun w => v.join w).eraseDups
          -- A loop can make longer and longer texts. Then the place is not known.
          if new.length > 40 || new.any (·.pieces.length > 12) || new.any (·.pieces.any (·.length > 2000)) then add d .any else for v in new do add d v
      | .call c =>
        let mut out := false
        for o in c.outs do if ← needed o then out := true
        if let .known f := c.callee then
          for F in fns.getD f [] do for (a, q) in c.args.zip F.params do if ← needed q then flow a q
        if out then
          let mut open' := false
          let mut to : List Name := []
          match c.callee with
          | .known f => to := [f]
          | .value p =>
            want p
            for v in ← has p do match v with | .any => open' := true | .func f => to := f :: to | _ => pure ()
          | .method p m =>
            want p
            for v in ← has p do match v with
              | .any => open' := true
              | .inst t => to := (impls.getD (t, m.word) []).map (·.fn) ++ to
              | _ => pure ()
          for f in to do
            let Fs := fns.getD f []
            if Fs.isEmpty then
              let st ← get
              if st.project.contains f.unit && !st.seen.contains f.unit then modify fun s => { s with wanted := s.wanted.insert f.unit }
              else open' := true
            for F in Fs do for (o, r) in c.outs.zip F.outs do if ← needed o then flow r o
          if open' then for o in c.outs do if ← needed o then add o .any
        for r in T.sends do if c.callee.static == some r.callee then
          for a in c.args[r.op]?.toList do want a
        for r in T.ones do if c.callee.static == some r.callee then
          for a in c.args[r.op]?.toList ++ c.args[r.handler]?.toList do want a
        for r in T.serves do if c.callee.static == some r.callee then
          for a in c.args[r.table]?.toList do
            want a
            for v in ← has a do if let .obj o _ := v then
              want (o.sub r.service); want (o.sub r.list)
              for v in ← has (o.sub r.list) do if let .obj l k := v then
                for i in [0:k] do want (l.sub (elem i r.op)); want (l.sub (elem i r.handler))
          let S := (← get).sol
          for (_, h) in rows S r c do for F in fns.getD h [] do for q in F.params[0]?.toList do if ← needed q then for a in c.args[r.on]?.toList do flow a q

/-- Is a table of a server open? -/
def isLoose (T : Protocol) : M Bool := do
  let S := (← get).sol
  return (← get).units.any fun u => u.steps.any fun | .call c => T.serves.any fun r => c.callee.static == some r.callee && !decide (Whole S r c) | _ => false

structure Ends where
  having : List String → IO (List (String × List String))
  read : List String → IO (List Unit)
  /-- From so many units on a place stays open. -/
  limit : Nat := 60

def askWords (E : Ends) (ws : List String) : M _root_.Unit := do
  let ws := ws.filter fun w => w != "" && !(ws.isEmpty)
  let have' := (← get).having
  let new := (ws.filter fun w => !have'.contains w).eraseDups
  if new.isEmpty then return
  let rows ← E.having new
  modify fun s => { s with asked := s.asked + 1 }
  for w in new do modify fun s => { s with having := s.having.insert w (rows.filterMap fun (u, ws) => if ws.contains w then some u else none) }

def readUnits (E : Ends) (us : List String) : M Bool := do
  let seen := (← get).seen
  let new := (us.filter fun u => !seen.contains u).eraseDups
  if new.isEmpty then return false
  let got ← E.read new
  modify fun s => { s with units := s.units ++ got.toArray, seen := s.seen.insertMany new, asked := s.asked + 1 }
  return true

/-- Reads until nothing that is needed can come from a unit that was not read. `more` names the places that a question needs, from what is known so far. -/
partial def solve (T : Protocol) (E : Ends) (more : M _root_.Unit) : M _root_.Unit := do
  askWords E [storeWord]
  discard <| readUnits E ((← get).having.getD storeWord [])
  let s ← get
  let fns := group (·.name) (s.units.toList.flatMap (·.fns))
  let impls := group (fun i : Impl => (i.type, i.word)) (s.units.toList.flatMap (·.impls))
  let rec still : M _root_.Unit := do
    modify fun s => { s with changed := false, rounds := s.rounds + 1 }
    pass T s.units fns impls
    more
    if (← get).changed then still
  still
  -- What else can write a place that is needed?
  let st ← get
  let names := st.project
  askWords E (st.need.toList.map (·.word)).eraseDups
  let st ← get
  let mut us : List String := st.wanted.toList
  for p in st.need.toList do
    let w := if p.word == "" then [] else st.having.getD p.word []
    if w.length > E.limit && w.any (!st.seen.contains ·) then
      modify fun s => { s with given := s.given.insert p }
      add p .any
    else us := (if names.contains p.unit then [p.unit] else []) ++ w ++ us
  let changed := (← get).changed
  if ← readUnits E us then solve T E more
  else if changed then solve T E more
  else if !(← get).loose then
    if ← isLoose T then
      modify fun s => { s with loose := true }
      solve T E more

end Ir
