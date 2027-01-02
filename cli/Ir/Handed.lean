module

public import Ir.Facts
public import Ir.Only

public section

/-!
# What a function does with what it got

`f` calls its parameter, `a` calls `f(x)` and `b` calls `f(y)`. The exact rule says that `f` leads to `x` and to `y`, so a walk from `a` would come to `y`. Here the way from `f`
is only for a question that starts at `f`, and each caller has its own way to what it hands over: `a` to `x`, and `b` to `y`.

That holds only where the value lives no longer than the call. So a value in a variable of a file, in a field of `this` or of another language is no parameter any more, and neither is
one in a function without a name that can run later (`escapes`). Those ways stay as they are.
-/

namespace Ir.Handed
open Std

inductive Ask where
  | run (s : Program.Shape)
  | method (m : Name)
  deriving BEq, Hashable

/-- The function asks this of a part of its parameter. -/
structure Need where
  fn : String
  at' : Nat
  path : List String
  ask : Ask
  deriving BEq, Hashable

/-- Where a value comes from. -/
inductive Source where
  | param (fn : String) (at' : Nat) (path : List String)
  | place (q : Name) (path : List String)
  | val (v : Val) (path : List String)

inductive Def where
  | copy (s : Name)
  | load (p : Name) (path : String)
  | val (v : Val)
  | other

structure World where
  vals : Name → List Val
  fns : HashMap String (List Fn)
  impls : HashMap (String × String) (List Name)
  /-- `Rules.stands` -/
  stands : Name → Name → Bool
  params : HashMap Name (String × Nat)
  defs : HashMap Name (List Def)
  calls : Array (Call × List String)
  /-- The calls of a function, by their number. -/
  callers : HashMap String (List Nat)
  /-- `Program.formsOf` -/
  forms : HashMap Name (List String)
  /-- A place that can outlive a call. -/
  lasting : Name → Bool

/-- What a question finds: the functions that run. -/
def World.targets (W : World) (ask : Ask) (vs : List Val) : List String :=
  (vs.flatMap fun v => match ask, v with
    | .run _, .func f => if W.fns.contains f.text then [f.text] else []
    | .method m, .inst t => ((W.impls.getD (t, m.word) []).filter (W.stands m)).map (·.text)
    | _, _ => []).eraseDups

/-- The answers so far. Many objects share their parts, so each place is looked at once for each path and question. -/
abbrev Memo := HashMap (Name × List String × Ask) (List String)

/-- What a question finds at a place, in the part that the path names. -/
def World.at (W : World) (ask : Ask) : List String → Name → StateM Memo (List String)
  | [], q => return W.targets ask (W.vals q)
  | x :: p, q => do
    if let some out := (← get)[(q, x :: p, ask)]? then return out
    let mut out : List String := []
    let mut seen : HashSet Name := ∅
    for v in W.vals q do
      let .obj o n := v | continue
      if o == Only.outside || Only.Name.isBox o then continue
      for y in parts x n do
        let q' := o.sub y
        if seen.contains q' then continue
        seen := seen.insert q'
        for f in ← W.at ask p q' do unless out.contains f do out := f :: out
    modify (·.insert (q, x :: p, ask) out)
    return out

def World.from (W : World) (ask : Ask) (v : Val) : List String → StateM Memo (List String)
  | [] => return W.targets ask [v]
  | x :: p => match v with
    | .obj o n => if o == Only.outside || Only.Name.isBox o then return [] else return (← (parts x n).mapM fun y => W.at ask p (o.sub y)).flatten.eraseDups
    | _ => return []

def World.of (stands : Name → Name → Bool) (vals : Name → List Val) (us : List Unit) : World := Id.run do
  let fns := group (·.name.text) (us.flatMap (·.fns))
  let impls := (group (fun i : Impl => (i.type, i.word)) (us.flatMap (·.impls))).map fun _ is => (is.map (·.fn)).filter (fns.contains ·.text)
  -- Other languages can keep a variable of a function for the next call.
  let known (u : Unit) : Bool := u.fns.all fun F => let e := (((F.line.splitOn ":").headD "").splitOn ".").getLastD ""; ["", "go", "ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs", "c", "h", "cc", "cpp", "cxx", "hpp", "hh", "hxx"].contains e
  let mut strange : HashSet String := ∅
  let mut vars : HashSet String := ∅
  let mut params : HashMap Name (String × Nat) := ∅
  let mut defs : HashMap Name (List Def) := ∅
  for u in us do
    unless known u do strange := strange.insert u.name
    for d in u.decls do if ["const", "var", "field"].contains d.kind then vars := vars.insert s!"{d.name.unit} {d.name.word}"
    for F in u.fns do
      -- The one that a method is called on is no value that its caller hands over.
      for (p, i) in F.params.zipIdx do if p.text != "" && !(i == 0 && (F.method || !([".go:", ".c:", ".h:", ".cc:", ".cpp:", ".cxx:", ".hpp:", ".hh:", ".hxx:"].any fun e => F.line.contains e))) then params := params.insert p (F.name.text, i)
  let add (m : HashMap Name (List Def)) (d : Name) (x : Def) := m.alter d fun o => some (x :: o.getD [])
  for u in us do for s in u.steps do
    match s with
    | .copy d s => defs := add defs d (.copy s)
    | .load d p f => defs := add defs d (.load p f)
    | .is d v => defs := add defs d (.val v)
    | .call c => for o in c.outs do defs := add defs o .other
    | .join .. | .store .. | .dark .. => pure ()
  let mut calls : Array (Call × List String) := #[]
  let mut callers : HashMap String (List Nat) := ∅
  let W : World := { vals, fns, impls, stands, params, defs, calls, callers, forms := Program.formsOf us, lasting := fun n => n.word != "" || strange.contains n.unit || vars.contains ((n.text.splitOn "@").headD "") }
  for u in us do for s in u.steps do
    let .call c := s | continue
    let to := match c.callee with
      | .known f => if fns.contains f.text then [f.text] else []
      | .value p => W.targets (.run "") (vals p)
      | .method p m => W.targets (.method m) (vals p)
    for f in to do callers := callers.alter f fun o => some (calls.size :: o.getD [])
    calls := calls.push (c, to)
  return { W with calls, callers }

/-- Where the value at a place comes from, by the steps of its function. Each place is looked at once for each path: two branches that come together would double the work each time.
What is too far is not followed, and there the source is all that the place can have. -/
def World.trace (W : World) (q : Name) (path : List String) : List Source := Id.run do
  let mut seen : HashSet (Name × List String) := ∅
  let mut todo := [(q, path)]
  let mut out : List Source := []
  repeat
    let (q, path) :: rest := todo | break
    todo := rest
    if seen.contains (q, path) then continue
    seen := seen.insert (q, path)
    let here := match W.params[q]? with | some (f, i) => [Source.param f i path] | none => []
    let ds := W.defs.getD q []
    if path.length > 3 || seen.size > 2000 || here.isEmpty && (W.lasting q || ds.isEmpty) then out := .place q path :: out; continue
    out := here ++ out
    for d in ds do match d with
      | .copy s => todo := (s, path) :: todo
      | .load p x => todo := (p, x :: path) :: todo
      | .val v => out := .val v path :: out
      | .other => pure ()
    if ds.any (· matches .other) then out := .place q path :: out
  return out

/-- The ways of the calls, each from one function to another one. -/
structure Ways where
  /-- Ways that do not depend on who calls, with their places. -/
  own : HashMap String (HashMap String String) := ∅
  /-- Ways through a parameter. -/
  takes : HashMap String (HashMap String String) := ∅
  /-- Functions that read a parameter of one around them, with that one. -/
  inner : HashSet (String × String) := ∅
  needs : HashMap String (List Ask) := ∅

private def put (m : HashMap String (HashMap String String)) (a at' : String) (bs : List String) : HashMap String (HashMap String String) :=
  if bs.isEmpty then m else m.alter a fun o => some (bs.foldl (·.insertIfNew · at') (o.getD ∅))

def World.ways (W : World) (escapes : HashSet String) : StateM Memo Ways := do
  let mut w : Ways := {}
  let mut seen : HashSet Need := ∅
  let mut todo : List Need := []
  -- First what each call says by itself, and then what the callers hand over for each thing that somebody needs.
  for (c, to) in W.calls do
    let (a, at') := (c.site.word, c.site.text)
    let (p, ask) ← match c.callee with
      | .known _ => w := { w with own := put w.own a at' to }; continue
      | .value p => pure (p, Ask.run (Program.shape W.forms p c.args))
      | .method p m => pure (p, Ask.method m)
    for s in W.trace p [] do match s with
      | .place q path => w := { w with own := put w.own a at' (← W.at ask path q) }
      | .val v path => w := { w with own := put w.own a at' (← W.from ask v path) }
      | .param f i path =>
        let some q := (W.fns.getD f []).head?.bind (·.params[i]?) | continue
        let ts ← W.at ask path q
        if a != f then w := { w with inner := w.inner.insert (a, f) }
        if escapes.contains a then w := { w with own := put w.own a at' ts } else
          w := { w with takes := put w.takes a at' ts }
          let n : Need := ⟨f, i, path, ask⟩
          unless seen.contains n do seen := seen.insert n; todo := n :: todo
  repeat
    let n :: rest := todo | break
    todo := rest
    let some q := (W.fns.getD n.fn []).head?.bind (·.params[n.at']?) | continue
    let all ← W.at n.ask n.path q
    let mut got : HashSet String := ∅
    w := { w with takes := put w.takes n.fn "" all }
    for k in W.callers.getD n.fn [] do
      let some (c, _) := W.calls[k]? | continue
      let (a, at') := (c.site.word, c.site.text)
      let some r := c.args[n.at']? | continue
      if r.text == "" then continue
      got := got.insertMany (← W.at n.ask n.path r)
      for s in W.trace r n.path do match s with
        | .place q path => w := { w with own := put w.own a at' (← W.at n.ask path q) }
        | .val v path => w := { w with own := put w.own a at' (← W.from n.ask v path) }
        | .param f i path =>
          let some q := (W.fns.getD f []).head?.bind (·.params[i]?) | continue
          let ts ← W.at n.ask path q
          if a != f then w := { w with inner := w.inner.insert (a, f) }
          if escapes.contains a then w := { w with own := put w.own a at' ts } else
            w := { w with takes := put w.takes a at' ts }
            let n : Need := ⟨f, i, path, n.ask⟩
            unless seen.contains n do seen := seen.insert n; todo := n :: todo
    -- What gets there in another way, such as from a library, is no caller's.
    w := { w with own := put w.own n.fn "" (all.filter (!got.contains ·)) }
  return { w with needs := seen.fold (init := ∅) fun m n => m.alter n.fn fun o => let as := o.getD []; some (if as.contains n.ask then as else n.ask :: as) }

/-- What a walk follows in place of the ways of the exact rule. -/
structure Result where
  /-- What a function asks of its parameters, or of something in them, also through others that it hands them to. -/
  needs : HashMap String (List Ask) := ∅
  /-- These ways are only for a question that starts there. -/
  only : HashSet (String × String) := ∅
  /-- A caller leads to what it hands over. -/
  own : HashMap (String × String) String := ∅
  /-- Who gives it, for each of `only`. -/
  giver : HashMap (String × String) String := ∅
  /-- More that is only for a question that starts there: a function in the middle hands on what it got. -/
  starts : List (String × String × String) := []

def of (L : Only.Rules) (S : Only.Ans) (vals' : Name → List Val) (starts : List String) (us : List Unit) : Result := Id.run do
  -- Many questions are about the same place, and most places have neither a function nor an object.
  let table := S.place.fold (init := (∅ : HashMap Name (List Val))) fun m p _ =>
    match (vals' p).filter fun | .func _ | .inst _ | .obj .. => true | _ => false with | [] => m | vs => m.insert p vs
  let vals (p : Name) := table.getD p []
  let W := World.of L.stands vals us
  -- A library can run these at any time.
  let mut escapes : HashSet String := S.goes.fold (init := ∅) fun m (a, b, w) => if !m.contains b && W.fns.contains b && (w != "" || Program.isBox a && !W.fns.contains a) then m.insert b else m
  -- An operation leads to these, and no caller is on that way.
  escapes := escapes.insertMany starts
  -- Nor on the way to a function inside one of these, which has what that one got.
  let begins := HashSet.ofList starts
  let within (f : String) (c : Char) : Bool := Id.run do
    let mut front := ""
    for part in f.splitOn c.toString do
      if begins.contains front then return true
      front := if front == "" then part else front ++ c.toString ++ part
    return false
  if !starts.isEmpty then for (f, _) in W.fns do if within f '$' || within f '.' then escapes := escapes.insert f
  let (w0, memo0) := (W.ways escapes).run ∅
  let mut (w, memo) := (w0, memo0)
  let mut inner := w.inner
  repeat
    -- Who calls such a function by itself has to live in the same call: it is the one with the parameter, or another function in that one that stays there.
    let owners := group (·.1) inner.toList
    let mut new : List String := []
    for (a, bs) in w.own do for (b, _) in bs do unless escapes.contains b || a == b do
      for (_, f) in owners.getD b [] do unless a == f do
        if !escapes.contains a && ["$", "."].any (fun x => a.startsWith (f ++ x)) then inner := inner.insert (a, f) else new := b :: new
    if new.isEmpty && inner.size == (owners.fold (fun n _ xs => n + xs.length) 0) then break
    unless new.isEmpty do
      escapes := escapes.insertMany new
      (w, memo) := (W.ways escapes).run memo
      inner := inner.insertMany w.inner
  -- Who takes such a function has also what that one takes.
  let mut takes := w.takes
  let live := (Told.once (inner.toList.map (·.1))).filter fun f => !escapes.contains f && takes.contains f
  let liveSet := HashSet.ofList live
  let users := group (·.2) ((w.takes.toList ++ w.own.toList).flatMap fun (a, bs) => bs.toList.filterMap fun (b, _) => if liveSet.contains b && a != b then some (a, b) else none)
  let mut todo := live
  repeat
    let f :: rest := todo | break
    todo := rest
    let mine := (takes.getD f ∅).toList
    for (a, _) in users.getD f [] do
      let had := takes.getD a ∅
      let now := mine.foldl (fun m (b, t) => m.insertIfNew b t) had
      if now.size > had.size then
        takes := takes.insert a now
        if liveSet.contains a then todo := a :: todo
  let own := w.own
  let pairs := HashSet.ofList ((takes.toList ++ own.toList).flatMap fun (a, bs) => bs.toList.map fun (b, _) => (a, b))
  let goes := S.goes.fold (init := (∅ : HashSet (String × String))) fun m (a, b, _) => if pairs.contains (a, b) then m.insert (a, b) else m
  let only := takes.toList.flatMap fun (a, bs) => bs.toList.filterMap fun (b, _) => if (own.getD a ∅).contains b then none else some (a, b)
  let only' := HashSet.ofList only
  let given := HashMap.ofList (own.toList.flatMap fun (a, bs) => bs.toList.filterMap fun (b, t) => if goes.contains (a, b) then none else some ((a, b), t))
  -- Two of them are enough, since one can be the function itself.
  let who := own.fold (init := (∅ : HashMap String (List String))) fun m a bs => bs.fold (init := m) fun m b _ =>
    if only'.contains (a, b) then m else m.alter b fun o => let os := o.getD []; some (if os.length < 2 then a :: os else os)
  return { needs := w.needs, only := only', own := given
           giver := HashMap.ofList (only.filterMap fun (a, b) => ((who.getD b []).find? (· != a)).map ((a, b), ·))
           starts := (only.filter fun (a, b) => !goes.contains (a, b)).map fun (a, b) => (a, b, (((takes.getD a ∅)[b]?).getD "")) }

end Ir.Handed
