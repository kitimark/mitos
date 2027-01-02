module

public import Ir.Rows.Ways

public section

/-!
# The handler inside its middleware

`m.Handle("/a", wrap(newPage(s)))` gives the route what `wrap` gave, and that is a function that runs `h`. Which `h` it is, only the call says: `wrap` stands around each
handler of the program. So this follows the value at the route into the calls that made it, and each of them has its own arguments.

If any part of it is not known, there is no answer here, and the route keeps what the whole program says of it.
-/

namespace Ir.Rows
open Ir Std

/-- A call that is being looked into: the function, what it got, and where the call stands. -/
inductive Frame where
  | call (fn : String) (args : List Name) (outer : List Frame)

/-- A function with the calls around it, so that what it has from them is known. `makers`: the functions that gave it. -/
structure Served where
  fn : String
  scope : List Frame
  makers : List String := []
  /-- A router that stands there, and no function. -/
  router : Option Name := none

structure Inside where
  ways : Ways
  /-- What a function gives back. -/
  outs : HashMap String (List Name)
  params : HashMap String (List Name)
  /-- The calls in a function. -/
  calls : HashMap String (List Call)
  /-- The method of a type of the project that serves a request. -/
  serve : String → List String
  /-- How many arguments a caller writes. Who hands a request on calls something of its own kind. -/
  arity : HashMap String Nat
  /-- What a function names. -/
  names : HashMap String (List String)

def Inside.of (D : Ways) (us : List Unit) (serve : String → List String) : Inside :=
  let fns := us.flatMap (·.fns)
  { ways := D, outs := HashMap.ofList (fns.map fun F => (F.name.text, F.outs)), params := HashMap.ofList (fns.map fun F => (F.name.text, F.params))
    calls := group (·.site.word) (us.flatMap fun u => u.steps.filterMap fun | .call c => some c | _ => none), serve
    arity := HashMap.ofList (fns.map fun F => (F.name.text, F.params.length - if F.method then 1 else 0))
    names := (group (·.1) (us.flatMap fun u => u.refs.filterMap fun r => if r.how == "form" then none else some (r.src.text, r.dst.text))).map fun _ xs => xs.map (·.2) }

def Frame.find (f : String) : List Frame → Option (List Name × List Frame)
  | [] => none
  | .call g args outer :: more => if g == f then some (args, outer) else Frame.find f more

/-- The function that a place is in. A place of a row has none, and a variable that all functions see has none either, or the function of its file. -/
def Inside.owner (I : Inside) (p : Name) : Option String :=
  let rec go (front : String) : Nat → Option String
    | 0 => none
    | n + 1 => if I.params.contains front then some front else
      let less := ((front.dropEndWhile fun c => c != '.' && c != ' ' && c != '(').dropEnd 1).copy
      if less == "" then none else go less n
  go p.text 40

/-- Does `a` have the same call around it as `p`, which has its value? A variable that outlives the call has what other calls put there. -/
def Inside.near (I : Inside) (p a : Name) : Bool := p.text.startsWith "‹" || a.text.startsWith "‹" || match I.owner p, I.owner a with
  | some f, some g => f == g || (f.startsWith g && !(f.drop g.length).copy.front.isAlphanum && (f.drop g.length).copy.front != '_')
  | none, some _ => false
  | _, none => true

/-- So many places are looked at for one handler. With more, the way to it is not known. -/
def stepsAtMost : Nat := 400

/-- The functions that can be at this place, by these calls. The state is how many places may still be looked at. What is at a place of `base` is known to who asks, and has no name here. -/
def Inside.at' (I : Inside) (base : List Name) : Nat → List Frame → List String → Name → StateT Nat Option (List Served)
  | 0, _, _, _ => failure
  | n + 1, scope, makers, p => do
    if base.contains p then return [{ fn := "", scope := [], makers }]
    if (← get) == 0 then failure
    modify (· - 1)
    -- A library's own handler, such as the page of a router for what is not there. Nothing of the project is in it.
    if (let vs := I.ways.words.others p; !vs.isEmpty && vs.all (· == .obj Only.own 0)) then return [{ fn := "", scope := [], makers }]
    -- Nobody puts anything there, such as a prefix of a router that has no handler.
    if (I.ways.words.ans.place.contains p) && (I.ways.words.others p).isEmpty && (I.ways.words.texts p).isEmpty then return []
    match I.ways.params[p]? with
    | some (f, i) =>
      let some (args, outer) := Frame.find f scope | failure
      let some a := args[i]? | failure
      I.at' base n outer makers a
    | none =>
      let idle := I.ways.idle p
      -- A part of an object that a row made for this call, such as the handler of a route.
      let parts' (b : Name) (f : String) : List Name := (I.ways.words.others b).flatMap fun | .obj o _ => if (eachCall o || laterMade o) && I.ways.words.ans.place.contains (o.sub f) then [o.sub f] else [] | _ => []
      let ds := (I.ways.defs.getD p [] ++ (I.ways.later.getD p []).map Def.copy).filter fun | .copy a => !idle.contains a | _ => true
      -- All that leads here has to be one of these.
      let sources := idle ++ ds.flatMap fun
        | .copy a => [a]
        | .val (.obj o k) => (List.range k).map fun i => o.sub s!"[{i}]"
        | .out c => match c.outs.idxOf? p with
          | some i => (match c.callee with | .known f => [f.text] | .value q => (I.ways.words.others q).filterMap (fun (v : Val) => match v with | .func f => some f.text | _ => none) | .method q m => (I.ways.words.others q).flatMap fun (v : Val) => match v with | .inst t => I.ways.methods t m.word | _ => []).filterMap fun (f : String) => (I.outs.getD f [])[i]?
          | none => []
        | .load b f => parts' b f
        | _ => []
      if ds.isEmpty || !I.ways.whole p sources then failure
      return (← ds.mapM fun
        | .copy a => I.at' base n (if I.near p a then scope else []) makers a
        | .val (.func f) => pure [{ fn := f.text, scope, makers }]
        | .val (.inst t) => match I.serve t with
          -- Another value there says what it is. Alone it is a type whose way to serve is not in its own code, such as one with a router in it.
          | [] => if ds.length > 1 then pure [] else failure
          | fs => pure (fs.map fun f => { fn := f, scope := [], makers })
        -- As an object, this is the value that is there by its type, too.
        | .val (.obj ⟨_, " view", _⟩ _) => if ds.any fun | .val (.inst _) => true | _ => false then pure [] else failure
        -- A list of arguments.
        | .val (.obj o k) => if o.text.endsWith "› router" then pure [{ fn := "", scope := [], makers, router := some o }] else if k == 0 || o == Only.outside || Only.Name.isBox o || o.word == Only.viewWord then failure else
          return (← (List.range k).mapM fun i => I.at' base n (if I.near p o then scope else []) makers (o.sub s!"[{i}]")).flatten
        | .val (.text _) | .val (.mix _) => pure []
        | .load b f => if (I.ways.words.others b).isEmpty || (I.ways.words.others b).any fun | .obj o _ => !(eachCall o || laterMade o) | _ => true then failure else
          return (← (parts' b f).mapM fun a => I.at' base n scope makers a).flatten
        | .out c => do
          let some i := c.outs.idxOf? p | failure
          let into (f : String) (scope' : List Frame) : StateT Nat Option (List Served) := do
            let some o := (I.outs.getD f [])[i]? | failure
            I.at' base n (.call f c.args scope :: scope') (f :: makers) o
          match c.callee with
          | .known f => into f.text []
          | .value q =>
            if (I.ways.defs.getD q []).any (fun | .load .. => true | _ => false) then
              -- What a router keeps, such as its middleware. Each function that can be there is looked at, without what it has from a call around it.
              let vs := I.ways.words.others q
              if vs.isEmpty || vs.any (fun | .func _ => false | _ => true) then failure
              return (← vs.mapM fun | .func f => into f.text [] | _ => pure []).flatten
            else
              return (← (← I.at' base n scope [] q).mapM fun (m : Served) => into m.fn m.scope).flatten
          -- Each type that can be there has its own method, and all of them are looked at.
          | .method q m =>
            let vs := (I.ways.words.others q).filter fun | .obj o _ => o.word != Only.viewWord | _ => true
            if vs.isEmpty || vs.any fun | .inst _ => false | _ => true then failure else
              let fs := (vs.flatMap fun | .inst t => I.ways.methods t m.word | _ => []).eraseDups
              if fs.isEmpty then failure else return (← fs.mapM (into · [])).flatten
        | _ => failure).flatten

/-- Is this what a caller gave, here or to a function around? What stands in the code, such as a function of the file, is a call like any other. -/
def Inside.given (I : Inside) (p : Name) : Bool := Id.run do
  let mut (todo, seen) := ([p], (∅ : HashSet Name))
  for _ in [0:100] do
    let x :: more := todo | return false
    todo := more
    if I.ways.params.contains x then return true
    if seen.contains x then continue
    seen := seen.insert x
    for d in I.ways.defs.getD x [] do match d with
      | .copy a => todo := a :: todo
      | .out _ | .load .. | .dark => return true
      | _ => pure ()
  return true

/-- Does this function give the request that it gets to somebody else, as somebody gave it to this one? Then that one is at these places. The second part is the method that it asks for. `loose`: the other one can have
other parameters, as the handler of an interceptor has. -/
def Inside.next (I : Inside) (f : String) (loose : Bool := false) : List (Name × Option Name) :=
  -- What a row makes has it from who called the row, as `http.StripPrefix(path, h)`.
  let given (q : Name) : Bool := f.startsWith "‹" || I.given q
  let mine (a : Name) : Bool := (I.params.getD f []).contains a || (I.ways.defs.getD a []).any fun | .copy b => (I.params.getD f []).contains b | _ => false
  let whole := ((I.calls.getD f []).filterMap fun c => match c.callee with
    | .value q => if (loose || c.args.length == I.arity.getD f 0) && c.args.any mine && given q then some (q, none) else none
    | .method q m => if (m.word == "ServeHTTP" || m.word == ofProject "ServeHTTP") && (c.args.drop 1).any mine && given q then some (q, some m) else none
    | _ => none).eraseDups
  -- `wrap(a.stats)` gives a handler that writes what `f(r)` says. Who reads the route means `stats`, and what else the one around it does is still said of the operation.
  let adapted := match I.params.getD f [] with
    | [_, r] => if !whole.isEmpty || loose then [] else ((I.calls.getD f []).filterMap fun c => match c.callee, c.args with
      | .value q, [a] => if (a == r || (I.ways.defs.getD a []).any (fun | .copy b => b == r | _ => false)) && given q then some (q, none) else none
      | _, _ => none).eraseDups
    | _ => []
  if adapted.length == 1 then adapted else whole

/-- The handlers behind the middleware at these functions, and this middleware. -/
def Inside.behind (I : Inside) (base : List Name) : Nat → List Served → StateT Nat Option (List Served × List String)
  | 0, _ => failure
  | n + 1, ms => do
    let found ← ms.mapM fun m => match I.next m.fn with
      | [] => pure ([m], [])
      | qs => do
        let inner := (← qs.mapM fun q => I.at' base 40 m.scope [] q.1).flatten
        if inner.isEmpty then failure
        let (hs, through) ← I.behind base n inner
        return (hs, m.fn :: through)
    return (found.flatMap (·.1), (found.flatMap (·.2)).eraseDups)

/-- What a router puts around the handler of this route: `Use(auth)` calls `auth(h)` there. Gives the middleware that hands on, and who gets the request besides `h`, or nothing if that is not known of each one. -/
def Inside.around (I : Inside) (route : String) : StateT Nat Option (List Served × List String) := do
  let cs := (I.calls.getD route []).filterMap fun c => match c.callee, c.outs with | .value q, o :: _ => if o.text == "" then none else some (c, q) | _, _ => none
  let found ← cs.mapM fun (c, q) => do
    return (← (I.ways.words.others q).mapM fun
      | .func f => do
        let some o := (I.outs.getD f.text []).head? | failure
        I.behind c.args 8 (← I.at' c.args 40 [.call f.text c.args []] [] o)
      | _ => failure)
  return (found.flatten.flatMap fun (hs, _) => hs.filter (·.fn != ""), (found.flatten.flatMap (·.2)).eraseDups)

/-- The handlers of a route that gets these, by the calls around it, and the middleware before them, if it is known where each of it hands the request on. -/
def Inside.handlers (I : Inside) (scope : List Frame) (places : List Name) (routes : List String) : Option (List Served) × List String :=
  let found : StateT Nat Option (List Served × List String) := do
    let (hs, through) ← I.behind [] 8 (← places.mapM fun g => I.at' [] 40 scope [] g).flatten
    -- A router has its own routes.
    if hs.any (·.router.isSome) then failure else return (hs.filter (·.fn != ""), through)
  match (found.run' stepsAtMost).filter (!·.1.isEmpty) with
  | none => (none, [])
  | some (hs, through) => match (routes.mapM I.around).run' stepsAtMost with
    | none => (some hs, [])
    | some more => (some (hs ++ more.flatMap (·.1)), (through ++ more.flatMap (·.2)).eraseDups)

/-! ### Which request a router gets

`log(r)` and `log(sub)` are one function around two routers, so each of them would get the requests of both. Here each request is followed from where somebody hands it to a handler. -/

/-- Calls that hand a request to a handler, other than in the middle of such a way: what gets it, the request, and the function with the call. -/
def Inside.entries (I : Inside) : List (Name × Name × String) :=
  (I.calls.toList.flatMap fun (f, cs) =>
    let on := (I.next f).map (·.1)
    cs.filterMap fun c =>
      let request := c.args.getLast?.filter fun r => (I.ways.words.others r).any fun | .obj o _ => o.text.endsWith "› request" | _ => false
      match c.callee, request with
      | .value q, some r => if on.contains q then none else some (q, r, f)
      | .method q m, some r => if on.contains q || !(m.word == "ServeHTTP" || m.word == ofProject "ServeHTTP") then none else some (q, r, f)
      | _, _ => none).eraseDups

/-- Does this function hand on the very request that it got? -/
def Inside.same (I : Inside) (f : String) : Bool :=
  let ps := I.params.getD f []
  let mine (a : Name) : Bool := ps.contains a || (let ds := I.ways.defs.getD a []; !ds.isEmpty && ds.all fun | .copy b => ps.contains b | _ => false)
  let on := (I.next f).map (·.1)
  (I.calls.getD f []).all fun c => match c.callee with
    | .value q | .method q _ => !on.contains q || c.args.getLast?.any mine
    | _ => true

/-- The routers that get the request of this entry, and the middleware before them. -/
def Inside.led (I : Inside) (q : Name) (f : String) : Option (List Name × List String) :=
  -- A row puts its middleware around a handler in a loop, `h = around(h)`. Then this begins at the handler itself, and the middleware is followed by itself.
  let loop := (I.ways.defs.getD q []).any fun | .out c => c.args.contains q | _ => false
  let from' := if loop then (I.ways.defs.getD q []).filterMap fun | .copy a => some a | _ => none else [q]
  let go : StateT Nat Option (List Name × List String) := do
    let (hs, through) ← I.behind [] 8 (← from'.mapM fun p => I.at' [] 40 [] [] p).flatten
    let (others, more) ← if loop then I.around f else pure ([], [])
    return ((hs ++ others).filterMap (·.router), (through ++ more).eraseDups)
  (go.run' stepsAtMost).filter fun (_, through) => through.all I.same

/-- What is known of the requests: each router with the ones that it gets, and the middleware for which this is all. -/
structure Led where
  pairs : HashMap String (List Name) := ∅
  through : HashSet String := ∅

def Inside.requests (I : Inside) : Led := Id.run do
  let mut pairs : HashMap String (List Name) := ∅
  let mut through : HashSet String := ∅
  let mut open' : List String := []
  for (q, r, f) in I.entries do
    match I.led q f with
    | some (routers, fs) =>
      through := through.insertMany fs
      for o in routers do pairs := pairs.alter o.text fun x => some (r :: x.getD [])
    | none => open' := ((I.ways.words.others q).filterMap fun | .func g => some g.text | .inst t => (I.serve t).head? | _ => none) ++ open'
  -- What a request that is not followed can come to has the requests of all.
  let mut seen : HashSet String := ∅
  repeat
    let g :: more := open' | break
    open' := more
    unless seen.contains g do
      seen := seen.insert g
      for (q, _) in I.next g do open' := ((I.ways.words.others q).flatMap fun | .func g => [g.text] | .inst t => I.serve t | _ => []) ++ open'
  return { pairs, through := through.filter (!seen.contains ·) }

/-- Does this function call nobody but the one that it got in this very call? Then each caller says by itself where it goes on. A handler that it keeps in a variable can be the one
of another call. -/
def Inside.relays (I : Inside) (f : String) : Bool :=
  let rec own (p : Name) : Nat → Bool
    | 0 => false
    | n + 1 => match I.ways.params[p]? with
      | some (g, _) => g == f
      | none => I.owner p == some f && (let ds := I.ways.defs.getD p []; !ds.isEmpty && ds.all fun | .copy a => own a n | _ => false)
  let on := I.next f true
  !on.isEmpty && on.all fun (q, _) => own q 20

/-- What this middleware only leads to because it hands the request on. What it calls or names besides is not here. -/
def Inside.handed (I : Inside) (f : String) (loose : Bool := false) : List String :=
  let on := I.next f loose
  let to (q : Name) : Option Name → List String
    | none => (I.ways.words.others q).filterMap fun | .func g => some g.text | _ => none
    | some m => m.text :: (I.ways.words.others q).flatMap fun | .inst t => (I.ways.impls.getD t []).filterMap fun i => if i.word == m.word then some i.fn.text else none | .func g => [g.text] | _ => []
  let more := (I.calls.getD f []).flatMap fun c => match c.callee with
    | .known g => [g.text]
    | .value q => if on.contains (q, none) then [] else to q none
    | .method q m => if on.contains (q, some m) then [] else to q (some m)
  let methods := on.filterMap fun (_, m) => m.map (·.text)
  let named := (I.names.getD f []).filter (!methods.contains ·)
  (on.flatMap fun (q, m) => to q m).eraseDups.filter fun g => !more.contains g && !named.contains g

end Ir.Rows
