module

public import Ir.Rows.Texts

public section

/-!
# One request or one route at a time

The values of a place are those of all callers together. So a helper `add(path, handler)` that two functions call would serve each path with each handler. Here the places that
belong together are followed back as one: to the arguments of each call of the helper, and to each row of a table. What comes out is a part of the values that the rule found, never more.

It leaves something out only where all of it is accounted for: a parameter is followed to its callers only if each way that leads to it in the answer begins at an argument of one of these calls,
and a table only if each of its rows is written out as one. In any other case the place keeps all its values.

This is about a run: a parameter has in one call what this call gave. The exact rule has no such statement, so there is no theorem for it.
-/

namespace Ir.Rows
open Ir Std

inductive Def where
  | val (v : Val) | copy (s : Name) | load (b : Name) (f : String) | join (a b : Name) | out (c : Call) | dark

structure Ways where
  words : Words
  defs : HashMap Name (List Def)
  /-- The function of a parameter, and its number. -/
  params : HashMap Name (String × Nat)
  callers : HashMap String (List Call)
  back : Array (List Nat)
  /-- The structs of a type that are written out: `shop.row` has `shop.t3`. -/
  rows : HashMap String (List String)
  /-- Each place by its name alone. -/
  named : HashMap String Name
  /-- `any shop.row.p` and `far shop.row.p` for each type. -/
  fields : HashMap String (List Name)

/-- `shop.row` and `.p` of `any shop.row.p`, a field of each struct of this type. -/
def fieldOf (p : Name) : Option (String × String) :=
  if p.text.startsWith "any " || p.text.startsWith "far " then
    match (((p.text.drop 4).copy.splitOn ".").reverse) with
    | f :: t => some (".".intercalate t.reverse, "." ++ f)
    | [] => none
  else none

/-- `shop.t3` of `shop.t3.shop.row.p`, if it is this field of this type. -/
def structOf (t f : String) (a : Name) : Option String := (a.text.dropSuffix? ("." ++ t ++ f)).map (·.copy)

def Ways.of (units : List Unit) (W : Words) : Ways := Id.run do
  let X := W.ans
  let mut defs : HashMap Name (List Def) := ∅
  let mut params : HashMap Name (String × Nat) := ∅
  let mut callers : HashMap String (List Call) := ∅
  let impls := group (·.type) (units.flatMap (·.impls))
  let mut types : HashSet String := ∅
  for u in units do
    for F in u.fns do for (p, i) in F.params.zipIdx do if p.text != "" then params := params.insert p (F.name.text, i)
    for s in u.steps do
      match s with
      | .is d v => defs := defs.insert d (.val v :: defs.getD d [])
      | .copy d a => defs := defs.insert d (.copy a :: defs.getD d []); if let some (t, _) := fieldOf a then types := types.insert t
      | .load d b f => defs := defs.insert d (.load b f :: defs.getD d [])
      | .join d a b => defs := defs.insert d (.join a b :: defs.getD d [])
      | .dark d _ => defs := defs.insert d (.dark :: defs.getD d [])
      | .store .. => pure ()
      | .call c =>
        for d in c.outs do if d.text != "" then defs := defs.insert d (.out c :: defs.getD d [])
        let fs := match c.callee with
          | .known f => [f.text]
          | .value p => (W.others p).filterMap fun (v : Val) => match v with | .func f => some f.text | _ => none
          | .method p m => (W.others p).flatMap fun (v : Val) => match v with | .inst t => ((impls.getD t []).filter fun (i : Impl) => i.word == m.word).map fun (i : Impl) => i.fn.text | _ => []
        for f in fs.eraseDups do callers := callers.insert f (c :: callers.getD f [])
  let mut back := Array.replicate X.vals.size []
  for i in [0:X.to.size] do for j in X.to[i]!.list do back := back.modify j (i :: ·)
  -- A struct is written out if a field of it gets something else than what is in all of them.
  let mut rows : HashMap String (List String) := ∅
  for (d, ds) in defs.toList do
    if d.text.startsWith "any " || d.text.startsWith "far " then continue
    unless ds.any (fun (x : Def) => match x with | .copy a => (fieldOf a).isNone | _ => true) do continue
    match (d.text.splitOn ".").reverse with
    | _ :: rest =>
      let front := ".".intercalate rest.reverse
      for t in types do if front.endsWith ("." ++ t) then
        let x := (front.dropEnd (t.length + 1)).copy
        unless (rows.getD t []).contains x do rows := rows.insert t (x :: rows.getD t [])
    | [] => pure ()
  let named := HashMap.ofList (defs.toList.map fun (d, _) => (d.text, d))
  let fields := group (fun d => ((fieldOf d).map (·.1)).getD "") (defs.toList.filterMap fun (d, _) => if (fieldOf d).isSome then some d else none)
  return { words := W, defs, params, callers, back, rows, named, fields }

/-- One way to a call: the calls that lead there, from the inside, and which row of a table is meant. -/
structure Way where
  frames : List Call := []
  rows : List (String × String) := []
  objects : List (Name × Val) := []

def Way.fn (w : Way) (site : String) (level : Nat) : String := if level == 0 then site else ((w.frames[level - 1]?).map (·.site.word)).getD ""

/-- Does all that comes to this place come through these? The answer has short ways too, so what leads here has to be one of them or lead to one of them. -/
def Ways.whole (D : Ways) (p : Name) (sources : List Name) : Bool := match D.words.ans.place[p]? with
  | none => true
  | some i => Id.run do
    let mut left := ((D.back[i]?.getD []).filter (· != i)).eraseDups
    let mut todo := sources.filterMap (D.words.ans.place[·]?)
    let mut seen : HashSet Nat := ∅
    for _ in [0:5000] do
      left := left.filter fun j => !todo.contains j
      if left.isEmpty then return true
      let j :: more := todo | return false
      todo := more
      if seen.contains j then continue
      seen := seen.insert j
      todo := (D.back[j]?.getD []) ++ todo
    return false

/-- What a place has on this way. `level`: in which of the calls it is. -/
def Ways.eval (D : Ways) (w : Way) (site : String) : Nat → List Name → Nat → Name → List Val
  | 0, _, _, p => D.words.vals p
  | n + 1, on, level, p =>
    if p.text == "" then [] else if on.contains p then [unknown] else
    let all := D.words.vals p
    match D.params[p]? with
    | some (f, i) => if f != w.fn site level then all else match w.frames[level]? with
      | some c => match c.args[i]? with | some a => D.eval w site n (p :: on) (level + 1) a | none => []
      | none => all
    | none =>
      let row := (fieldOf p).bind fun (t, f) => (w.rows.lookup t).map fun x => (⟨p.unit, p.word, x ++ "." ++ t ++ f⟩ : Name)
      match row with
      | some q => -- only what this one struct was given
        let name := D.named.getD q.text q
        let own := (D.defs.getD name []).filter fun | .copy a => (fieldOf a).isNone | _ => true
        -- This struct got another field here, and this one from wherever the whole came from.
        if own.isEmpty then D.words.vals name else own.flatMap fun
          -- A copy of another struct, so that one is the row.
          | .copy a => match (fieldOf p).bind fun (t, f) => (structOf t f a).map (t, ·) with
            | some r => D.eval { w with rows := r :: w.rows } site n on level p
            | none => D.eval w site n (p :: on) level a
          | .val v => [v]
          | _ => D.words.vals name
      | none =>
        let ds := D.defs.getD p []
        if ds.isEmpty || ds.any (fun | .out _ | .dark => true | _ => false) then all else
        let objects (b : Name) : List Val := match w.objects.lookup b with | some v => [v] | none => D.eval w site n (p :: on) level b
        let sources := ds.flatMap fun
          | .copy a => [a]
          | .load b f => (D.words.others b).flatMap fun | .obj o k => (parts f k).map (o.sub ·) | _ => []
          | _ => []
        if !D.whole p sources then all else (ds.flatMap fun
          | .val v => [v]
          | .copy a => D.eval w site n (p :: on) level a
          | .load b f => (objects b).flatMap fun
            | .obj o k => if o == Only.outside || Only.Name.isBox o then [.obj o k] else ((parts f k).flatMap fun x => D.words.vals (o.sub x))
            | .any => [.any]
            | _ => []
          | .join a b =>
            let part (x : Name) := match (D.eval w site n (p :: on) level x).filter (·.words) with | [] => [unknown] | vs => vs
            (part a).flatMap fun v => (part b).map (v.join ·)
          | _ => []).eraseDups

/-- The values for the arguments of this call on this way. Any other place has all its values. -/
def Ways.valsOn (D : Ways) (w : Way) (c : Call) : Name → List Val :=
  let t := HashMap.ofList (c.args.map fun a => (a, D.eval w c.site.word 24 [] 0 a))
  fun p => (t[p]?).getD (D.words.vals p)

/-- What a place rests on, on this way: parameters that no call is known for yet, types whose rows are not chosen, objects that are loaded from, and the functions that gave it. -/
structure Rests where
  params : List (Name × Nat) := []
  types : List String := []
  loads : List Name := []
  makers : List String := []

def Ways.rests (D : Ways) (w : Way) (site : String) : Nat → List Name → Nat → Name → Rests → Rests
  | 0, _, _, _, r => r
  | n + 1, on, level, p, r =>
    if p.text == "" || on.contains p then r else
    match D.params[p]? with
    | some (f, i) => if f != w.fn site level then r else match w.frames[level]? with
      | some c => match c.args[i]? with | some a => D.rests w site n (p :: on) (level + 1) a r | none => r
      | none => { r with params := (p, i) :: r.params }
    | none => match fieldOf p with
      | some (t, _) => match w.rows.lookup t with
        | some x => (((D.named[x ++ "." ++ (p.text.drop 4).copy]?).bind (D.defs[·]?)).getD []).foldl (fun r (d : Def) => match d with
          | .copy a => if (fieldOf a).isSome then r else match (fieldOf p).bind fun (t, f) => (structOf t f a).map (t, ·) with
            | some x => D.rests { w with rows := x :: w.rows } site n on level p r
            | none => D.rests w site n (p :: on) level a r
          | .out c => match c.callee.static with | some f => { r with makers := f :: r.makers } | none => r
          | _ => r) r
        | none => { r with types := t :: r.types }
      | none => (D.defs.getD p []).foldl (fun r d => match d with
        | .copy a => D.rests w site n (p :: on) level a r
        | .load b _ => D.rests w site n (p :: on) level b { r with loads := b :: r.loads }
        | .join a b => D.rests w site n (p :: on) level b (D.rests w site n (p :: on) level a r)
        | .out c => match c.callee.static with | some f => { r with makers := f :: r.makers } | none => r
        | _ => r) r

/-- More ways than this to one call are not told apart. -/
def waysAtMost : Nat := 400

/-- All ways to this call, for places that belong together. -/
def Ways.to (D : Ways) (c : Call) (ps : List Name) : List Way := Id.run do
  let site := c.site.word
  let mut done : List Way := []
  let mut todo : List Way := [{}]
  for _ in [0:waysAtMost] do
    let w :: more := todo | break
    todo := more
    if done.length + todo.length > waysAtMost then return [{}]
    let level := w.frames.length
    let rs := ps.map fun p => D.rests w site 24 [] 0 p {}
    let open' := (rs.flatMap (·.params)).eraseDups
    let calls := (D.callers.getD (w.fn site level) []).filter fun k => k.site.word != w.fn site level
    if !open'.isEmpty && level < 4 && !calls.isEmpty && calls.length == (D.callers.getD (w.fn site level) []).length &&
        open'.all (fun (p, i) => D.whole p (calls.filterMap (·.args[i]?))) then
      todo := calls.map (fun k => { w with frames := w.frames ++ [k] }) ++ todo
      continue
    -- Two places that have a table in common: each row on its own.
    let both (f : Rests → List String) : Option String := (rs.flatMap fun r => (f r).eraseDups) |> fun ts => ts.eraseDups.find? fun t => ts.count t > 1
    if let some t := both (·.types) then
      let xs := D.rows.getD t []
      -- Each way into such a field comes from a field of a struct of this type.
      let sure := (D.fields.getD t []).all fun d =>
        let from' := (D.defs.getD d []).map fun (x : Def) => match x with | .copy a => if (fieldOf a).isSome || (a.text.splitOn ("." ++ t ++ ".")).length > 1 then some a else none | _ => none
        from'.all (·.isSome) && D.whole d (from'.filterMap id)
      if sure && !xs.isEmpty then
        todo := xs.map (fun x => { w with rows := (t, x) :: w.rows }) ++ todo
        continue
    let loads := rs.flatMap fun r => r.loads.eraseDups
    if let some b := loads.eraseDups.find? fun b => loads.count b > 1 && (w.objects.lookup b).isNone && ((D.words.others b).filter fun | .obj .. => true | _ => false).length > 1 then
      if (D.words.others b).all (fun | .obj .. => true | _ => false) then
        todo := (D.words.others b).map (fun v => { w with objects := (b, v) :: w.objects }) ++ todo
        continue
    done := w :: done
  return if todo.isEmpty then done.reverse else [{}]

end Ir.Rows
