module

public import Ir.Rows.Texts

public section

/-!
# One request or one route at a time

The values of a place are those of all callers together. So a helper `add(path, handler)` that two functions call would serve each path with each handler. Here the places that
belong together are followed back as one: to the arguments of each call of the helper, and to each row of a table. What comes out is a part of the values that the rule found, never more.

It leaves something out only where all of it is accounted for: a parameter is followed to its callers only if each way that leads to it in the answer begins at an argument of one of these calls,
and a table only if each of its rows is written out as one. In any other case the place keeps all its values.

Nobody trusts the search. `covers` looks at the ways of a call together: each place that leads to an argument was looked at on one of them, and if not, the call keeps all
values. `covers_all` says so. What it does not say is which values belong together: that a parameter has in one call what this call gave is about a run, and the exact rule has no
such statement. So a path, a method or a handler cannot get lost here, and a pair of them could.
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
  /-- The methods of a type. -/
  impls : HashMap String (List Impl)
  back : Array (List Nat)
  /-- The texts that a text is made of. -/
  pieces : Array (List Nat)
  /-- A place that only gets what is at others, and has nothing of its own. -/
  plain : Array Bool
  /-- The structs of a type that are written out: `shop.row` has `shop.t3`. -/
  rows : HashMap String (List String)
  /-- What is stored into a part of an object that a row made for its call, such as the handler of a route. -/
  later : HashMap Name (List Name)
  /-- Each place by its name alone. -/
  named : HashMap String Name
  /-- `any shop.row.p` and `far shop.row.p` for each type. -/
  fields : HashMap String (List Name)

/-- `shop.row` and `.p` of `any shop.row.p`, a field of each struct of this type. -/
def fieldOf (p : Name) : Option (String × String) :=
  if (p.text.startsWith "any " || p.text.startsWith "far ") && !p.text.contains '=' then
    match (((p.text.drop 4).copy.splitOn ".").reverse) with
    | f :: t => some (".".intercalate t.reverse, "." ++ f)
    | [] => none
  else none

/-- `shop.t3` of `shop.t3.shop.row.p`, if it is this field of this type. -/
def structOf (t f : String) (a : Name) : Option String := (a.text.dropSuffix? ("." ++ t ++ f)).map (·.copy)

/-- `b.c` and `c` of `a`, `b`, `c`. -/
def ends : List String → List String
  | [] | [_] => []
  | _ :: t => ".".intercalate t :: ends t

/-- The options that a row makes in a call. Each call makes new ones, so what one puts there no other one finds. -/
def eachCall (o : Name) : Bool := o.text.startsWith "‹" && o.text.endsWith "› config"

/-- A route that gets its handler later: `r.Path("/a").Handler(h)`. -/
def laterMade (o : Name) : Bool := o.text.startsWith "‹" && o.text.endsWith "› route"

def Ways.of (units : List Unit) (W : Words) : Ways := Id.run do
  let X := W.ans
  let mut defs : HashMap Name (List Def) := ∅
  let mut params : HashMap Name (String × Nat) := ∅
  let mut callers : HashMap String (List Call) := ∅
  let mut later : HashMap Name (List Name) := ∅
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
      | .store p f a => for v in W.others p do if let .obj o _ := v then if laterMade o then later := later.insert (o.sub f) (a :: later.getD (o.sub f) [])
                        for v in W.others p do if let .obj o _ := v then if eachCall o then defs := defs.insert (o.sub f) (.copy a :: defs.getD (o.sub f) [])
      | .call c =>
        for d in c.outs do if d.text != "" then defs := defs.insert d (.out c :: defs.getD d [])
        let fs := match c.callee with
          | .known f => [f.text]
          | .value p => (W.others p).filterMap fun (v : Val) => match v with | .func f => some f.text | _ => none
          | .method p m => (W.others p).flatMap fun (v : Val) => match v with | .inst t => ((impls.getD t []).filter fun (i : Impl) => i.word == m.word).map fun (i : Impl) => i.fn.text | _ => []
        for f in fs.eraseDups do callers := callers.insert f (c :: callers.getD f [])
  -- A place where nothing is brings nothing to where it leads.
  let empty (i : Nat) : Bool := (Only.at' X.vals i).list.isEmpty && (W.table[Spot.nr i]?).any (·.isEmpty)
  let mut back := Array.replicate X.vals.size []
  for i in [0:X.to.size] do if !empty i then for j in X.to[i]!.list do back := back.modify j (i :: ·)
  let mut pieces := Array.replicate X.vals.size []
  for (d, ds) in defs.toList do if let some i := X.place[d]? then
    for x in ds do if let .join a b := x then pieces := pieces.modify i (([a, b].filterMap (X.place[·]?)) ++ ·)
  let mut plain := Array.replicate X.vals.size true
  for (d, i) in X.place.toList do
    let ds := defs.getD d []
    if ds.isEmpty || ds.any fun (x : Def) => match x with | .copy _ => false | _ => true then plain := plain.set! i false
  -- A struct is written out if a field of it gets something else than what is in all of them.
  let mut rows : HashMap String (List String) := ∅
  for (d, ds) in defs.toList do
    if d.text.startsWith "any " || d.text.startsWith "far " then continue
    unless ds.any (fun (x : Def) => match x with | .copy a => (fieldOf a).isNone | _ => true) do continue
    match (d.text.splitOn ".").reverse with
    | _ :: rest =>
      let front := ".".intercalate rest.reverse
      -- Each end of the name that is a type.
      for t in ends rest.reverse do if types.contains t then
        let x := (front.dropEnd (t.length + 1)).copy
        unless (rows.getD t []).contains x do rows := rows.insert t (x :: rows.getD t [])
    | [] => pure ()
  let named := HashMap.ofList (defs.toList.map fun (d, _) => (d.text, d))
  let fields := group (fun d => ((fieldOf d).map (·.1)).getD "") (defs.toList.filterMap fun (d, _) => if (fieldOf d).isSome then some d else none)
  return { words := W, defs, params, callers, impls, back, pieces, plain, rows, later, named, fields }

/-- The methods with this name of a type of the project. -/
def Ways.methods (D : Ways) (t word : String) : List String := (D.impls.getD t []).filterMap fun i => if i.word == word then some i.fn.text else none
/-- The functions that a call surely or perhaps runs, if it says which ones. -/
def Ways.made (D : Ways) (c : Call) : List String := match c.callee with
  | .known f => [f.text]
  | .method q m => ((D.words.others q).flatMap fun | .inst t => D.methods t m.word | _ => []).eraseDups
  | .value _ => []

/-- One way to a call: the calls that lead there, from the inside, and which row of a table is meant. -/
structure Way where
  frames : List Call := []
  rows : List (String × String) := []
  objects : List (Name × Val) := []

def Way.fn (w : Way) (site : String) (level : Nat) : String := if level == 0 then site else ((w.frames[level - 1]?).map (·.site.word)).getD ""

/-- Where a call is. A method that is a value, `reg := m.HandleFunc`, has no line, and the calls of it have one. -/
def Ways.line (D : Ways) (c : Call) (w : Way) : String :=
  let texts := ((c :: w.frames ++ D.callers.getD c.site.word []).map (·.site.text)).filter (· != "")
  -- A function that somebody made of a method has words for a line.
  ((texts.find? fun t => !t.contains ' ') <|> texts.head?).getD ""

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

/-- What a place has. It holds wherever these circles are open, and elsewhere it is looked up again. If the search was too deep for it, it holds for no one who may look deeper. -/
structure Kept where
  vals : List Val
  circles : List Name
  deep : Option Nat

/-- Each one once, where it is first. -/
def once {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (init := ((∅ : HashSet α), #[])) fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, out.push x)).2.toList

/-- The places that were looked at, and those among them that keep all their values, so that it does not matter what leads there. -/
structure Trail where
  /-- How many places were looked at. -/
  steps : Nat := 0
  at' : List Name := []
  all : List Name := []
  /-- What was found, by the place, the call and the rows of tables. -/
  kept : HashMap (Name × Nat × List (String × String)) Kept := ∅
  /-- The places that were met again below themselves, and not left yet. What is found below one of them holds `unknown` for it. -/
  circles : List Name := []
  /-- The search stopped somewhere because it was too deep. -/
  deep : Bool := false

def Ways.all (D : Ways) (p : Name) : StateM Trail (List Val) := do
  modify fun t => { t with all := p :: t.all }
  return D.words.vals p

/-- What leads to this field of each struct and brings nothing of its own: a place where nothing is, as what code outside puts into a struct that it never gets, and
`any a.row.h =func()`, the same field for who knows only its type. -/
def Ways.idle (D : Ways) (p : Name) : List Name :=
  let nothing (a : Name) : Bool := (D.words.ans.place[a]?).isNone || (D.words.others a).isEmpty && (D.words.table[spot D.words.ans a]?).all (·.isEmpty)
  (D.defs.getD p []).flatMap fun
    | .copy a => if nothing a then [a] else
      if a.text.startsWith (p.text ++ " =") && (D.defs.getD a []).all fun | .copy b => b == p || nothing b | _ => false then
        a :: (D.defs.getD a []).filterMap fun | .copy b => if b == p then none else some b | _ => none else []
    | _ => []

/-- A last stop: after so many places, each of them looked up once, the search keeps all values, which is right too. A way in a program that somebody wrote by hand needs a few dozen. -/
def lookedAtMost : Nat := 20000

/-- Looks a place up once. `on`: what is being looked up already, from the inside. -/
def Ways.keep (p : Name) (key : Name × Nat × List (String × String)) (n : Nat) (on : List Name) (look : StateM Trail (List Val)) : StateM Trail (List Val) := do
  let t ← get
  if let some k := t.kept[key]? then
    if k.circles.all on.contains && k.deep.all (n ≤ ·) then
      modify fun t => { t with circles := k.circles ++ t.circles, deep := t.deep || k.deep.isSome }
      return k.vals
  set { t with circles := [], deep := false }
  let vals ← look
  modify fun now =>
    let circles := (once now.circles).filter (· != p)
    { now with kept := now.kept.insert key { vals, circles, deep := if now.deep then some n else none }, circles := circles ++ t.circles, deep := now.deep || t.deep }
  return vals

/-- What a place has on this way. `level`: in which of the calls it is. -/
def Ways.eval (D : Ways) (w : Way) (site : String) : Nat → List Name → Nat → Name → StateM Trail (List Val)
  | 0, _, _, p => do modify fun t => { t with deep := true }; D.all p
  | n + 1, on, level, p => do
    if p.text == "" then return [] else if on.contains p then modify fun t => { t with circles := p :: t.circles }; return [unknown] else
    if (← get).steps > lookedAtMost then D.all p else
    Ways.keep p (p, level, w.rows) n on do
    modify fun t => { t with at' := p :: t.at', steps := t.steps + 1 }
    match D.params[p]? with
    | some (f, i) => if f != w.fn site level then D.all p else match w.frames[level]? with
      | some c => match c.args[i]? with | some a => D.eval w site n (p :: on) (level + 1) a | none => return []
      | none => D.all p
    | none =>
      let row := (fieldOf p).bind fun (t, f) => (w.rows.lookup t).map fun x => (⟨p.unit, p.word, x ++ "." ++ t ++ f⟩ : Name)
      match row with
      | some q => -- only what this one struct was given
        let name := D.named.getD q.text q
        -- All of them can have what somebody puts there by the address of one. Each struct has its own way, so that one says it, if this place has nothing of its own.
        let shared := (D.defs.getD name []).filterMap fun | .copy a => if (fieldOf a).isSome then some a else none | _ => none
        if shared.any fun a => (D.defs.getD a []).any fun | .copy _ => false | _ => true then D.all name else
        modify fun t => { t with at' := name :: shared ++ D.idle p ++ t.at' }
        let own := (D.defs.getD name []).filter fun | .copy a => (fieldOf a).isNone | _ => true
        -- This struct got another field here, and this one from wherever the whole came from.
        if own.isEmpty then D.all name else return (← own.mapM fun
          -- A copy of another struct, so that one is the row.
          | .copy a => match (fieldOf p).bind fun (t, f) => (structOf t f a).map (t, ·) with
            | some r => D.eval { w with rows := r :: w.rows } site n on level p
            | none => D.eval w site n (p :: on) level a
          | .val v => return [v]
          | _ => D.all name).flatten
      | none =>
        let ds := D.defs.getD p []
        if ds.isEmpty || ds.any (fun | .out _ | .dark => true | _ => false) then D.all p else
        let sources := ds.flatMap fun
          | .copy a => [a]
          | .load b f => (D.words.others b).flatMap fun | .obj o k => (parts f k).map (o.sub ·) | _ => []
          | _ => []
        if !D.whole p sources then D.all p else return once (← ds.mapM fun
          | .val v => return [v]
          | .copy a => D.eval w site n (p :: on) level a
          | .load b f => do
            let objects ← match w.objects.lookup b with | some v => pure [v] | none => D.eval w site n (p :: on) level b
            return (← objects.mapM fun
              | .obj o k => if o == Only.outside || Only.Name.isBox o then return [.obj o k] else
                -- A part that nobody writes is no place, and nothing is there.
                return (← ((parts f k).filter fun x => D.words.ans.place.contains (o.sub x)).mapM fun x => if eachCall o then D.eval w site n (p :: on) level (o.sub x) else D.all (o.sub x)).flatten
              | .any => return [.any]
              | _ => return []).flatten
          | .join a b => do
            let part (x : Name) := return match (← D.eval w site n (p :: on) level x).filter (·.words) with | [] => if x.text.endsWith ifAny then [] else [unknown] | vs => vs
            let (xs, ys) := (← part a, ← part b)
            return xs.flatMap fun v => ys.map (v.join ·)
          | _ => return []).flatten

/-- What a place rests on, on this way: parameters that no call is known for yet, types whose rows are not chosen, objects that are loaded from, and the functions that gave it. -/
structure Rests where
  steps : Nat := 0
  /-- The places that were looked at, each with how deep the search could still go from there. To look again finds the same. -/
  seen : HashMap (Name × Nat × List (String × String)) Nat := ∅
  params : List (Name × Nat) := []
  types : List String := []
  loads : List Name := []
  makers : List String := []

def Ways.rests (D : Ways) (w : Way) (site : String) : Nat → List Name → Nat → Name → Rests → Rests
  | 0, _, _, _, r => r
  | n + 1, on, level, p, r =>
    if p.text == "" || on.contains p || (r.seen[(p, level, w.rows)]?).any (n ≤ ·) || r.steps > lookedAtMost then r else
    let r := { r with steps := r.steps + 1, seen := r.seen.insert (p, level, w.rows) n }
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
          | .out c => { r with makers := D.made c ++ r.makers }
          | _ => r) r
        | none => { r with types := t :: r.types }
      | none => (D.defs.getD p []).foldl (fun r d => match d with
        | .copy a => D.rests w site n (p :: on) level a r
        | .load b _ => D.rests w site n (p :: on) level b { r with loads := b :: r.loads }
        | .join a b => D.rests w site n (p :: on) level b (D.rests w site n (p :: on) level a r)
        | .out c => { r with makers := D.made c ++ r.makers }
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
        let idle := D.idle d
        let from' := (D.defs.getD d []).map fun (x : Def) => match x with | .copy a => if idle.contains a || (fieldOf a).isSome || (a.text.splitOn ("." ++ t ++ ".")).length > 1 then some a else none | _ => none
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

/-! ### Nothing is left out -/

/-- The places that lead to this one in one step, also as a part of its text. -/
def Ways.before (D : Ways) (i : Nat) : List Nat := (D.back[i]?.getD []) ++ (D.pieces[i]?.getD [])

/-- `j` leads to `i`. -/
inductive Ways.Leads (D : Ways) (j : Nat) : Nat → Prop where
  | here : Leads D j j
  | step {k i} : k ∈ D.before i → Leads D j k → Leads D j i

/-- All that leads to these, and is not in `skip`. -/
def Ways.upstream (D : Ways) (skip : HashSet Nat) : Nat → List Nat → HashSet Nat → HashSet Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, i :: todo, seen => if seen.contains i || skip.contains i then D.upstream skip n todo seen else D.upstream skip n (D.before i ++ todo) (seen.insert i)

/-- All ways together have looked at each place that leads to these, or have all values of a place behind it. -/
def Ways.covers (D : Ways) (ts : List Trail) (ps : List Name) : Bool :=
  let at_ (f : Trail → List Name) := (ts.flatMap f).filterMap (D.words.ans.place[·]?)
  let all := D.upstream ∅ 10000000 (at_ (·.all)) ∅
  let seen := HashSet.ofList (at_ (·.at'))
  let from' := ps.filterMap (D.words.ans.place[·]?)
  let to' := D.upstream all 10000000 from' ∅
  from'.all (fun i => to'.contains i || all.contains i) && to'.toList.all fun i => (seen.contains i || D.plain[i]?.getD false) && (D.before i).all fun j => to'.contains j || all.contains j

/-- The ways to this call, each with the values of a place on it. If one of them could miss something there is only one, with all values. -/
def Ways.split (D : Ways) (c : Call) (ps : List Name) : List (Way × (Name → List Val)) :=
  let ws := (D.to c ps).map fun w =>
    let (t, trail) := (c.args.mapM fun a => return (a, ← D.eval w c.site.word 24 [] 0 a) : StateM Trail _).run {}
    let t := HashMap.ofList t
    (w, trail, fun p => (t[p]?).getD (D.words.vals p))
  if D.covers (ws.map (·.2.1)) (c.args.filter (·.text != "")) then ws.map fun (w, _, V) => (w, V) else [({}, D.words.vals)]

theorem Ways.upstream_leads (D : Ways) (skip : HashSet Nat) {P : Nat → Prop} (step : ∀ i, P i → ∀ j ∈ D.before i, P j) :
    ∀ n todo seen, (∀ i ∈ todo, P i) → (∀ i ∈ seen, P i) → ∀ i ∈ D.upstream skip n todo seen, P i
  | 0, _, _, _, h => by simpa [upstream] using h
  | _ + 1, [], _, _, h => by simpa [upstream] using h
  | n + 1, i :: todo, seen, h, hs => by
    have ht : ∀ j ∈ todo, P j := fun j m => h j (by simp [m])
    have hi : P i := h i (by simp)
    unfold upstream
    split
    · exact upstream_leads D skip step n todo seen ht hs
    · refine upstream_leads D skip step n _ _ (fun j m => ?_) (fun j m => ?_)
      · rcases List.mem_append.1 m with m | m
        · exact step i hi j m
        · exact ht j m
      · rcases HashSet.mem_insert.1 m with e | m
        · exact (by simpa using e : i = j) ▸ hi
        · exact hs j m

/-- **No place is left out.** What leads to an argument of the call, and has something of its own, was looked at on one of the ways, or it leads to a place that has all its
values on one of them.
So a path, a method or a handler that the whole answer has is on some way. Only which of them belong together comes from the ways, and for that there is no theorem. -/
theorem Ways.covers_all {D : Ways} {ts : List Trail} {ps : List Name} (ok : D.covers ts ps = true) {p : Name} (hp : p ∈ ps) {i j : Nat}
    (hi : D.words.ans.place[p]? = some i) (l : D.Leads j i) (own : D.plain[j]?.getD false = false) :
    (∃ t ∈ ts, ∃ q ∈ t.at', D.words.ans.place[q]? = some j) ∨ ∃ t ∈ ts, ∃ q ∈ t.all, ∃ k, D.words.ans.place[q]? = some k ∧ D.Leads j k := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, List.mem_filterMap, Bool.or_eq_true] at ok
  obtain ⟨h0, h1⟩ := ok
  generalize ha : D.upstream ∅ 10000000 _ ∅ = all at h0 h1
  generalize D.upstream all 10000000 _ ∅ = to' at h0 h1
  have trans {a b c} (x : D.Leads a b) (y : D.Leads b c) : D.Leads a c := by induction y with | here => exact x | step m _ ih => exact .step m ih
  have up : ∀ x ∈ all, ∃ t ∈ ts, ∃ q ∈ t.all, ∃ k, D.words.ans.place[q]? = some k ∧ D.Leads x k := by
    subst ha
    refine D.upstream_leads ∅ (fun x ⟨t, ht, q, hq, k, hk, l⟩ y m => ⟨t, ht, q, hq, k, hk, trans (.step m .here) l⟩) _ _ _ ?_ (by simp)
    intro x m
    simp only [List.mem_filterMap, List.mem_flatMap] at m
    obtain ⟨q, ⟨t, ht, hq⟩, hk⟩ := m
    exact ⟨t, ht, q, hq, x, hk, .here⟩
  have go : ∀ {i}, D.Leads j i → (to'.contains i ∨ all.contains i) → (∃ t ∈ ts, ∃ q ∈ t.at', D.words.ans.place[q]? = some j) ∨ ∃ t ∈ ts, ∃ q ∈ t.all, ∃ k, D.words.ans.place[q]? = some k ∧ D.Leads j k := by
    intro i l
    induction l with
    | here =>
      rintro (m | m)
      · have s := (h1 _ (HashSet.mem_toList.2 (HashSet.contains_iff_mem.1 m))).1
        simp only [own, Bool.false_eq_true, or_false, HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap, List.mem_flatMap] at s
        obtain ⟨q, ⟨t, ht, hq⟩, hk⟩ := s
        exact .inl ⟨t, ht, q, hq, hk⟩
      · exact .inr (up _ (HashSet.contains_iff_mem.1 m))
    | step m l ih =>
      rintro (n | n)
      · exact ih ((h1 _ (HashSet.mem_toList.2 (HashSet.contains_iff_mem.1 n))).2 _ m)
      · obtain ⟨t, ht, q, hq, k, hk, l'⟩ := up _ (HashSet.contains_iff_mem.1 n)
        exact .inr ⟨t, ht, q, hq, k, hk, trans (.step m l) l'⟩
  exact go l (h0 i ⟨p, hp, hi⟩)

/-- info: 'Ir.Rows.Ways.covers_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ways.covers_all

end Ir.Rows
