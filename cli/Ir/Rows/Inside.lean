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

structure Inside where
  ways : Ways
  /-- What a function gives back. -/
  outs : HashMap String (List Name)
  params : HashMap String (List Name)
  /-- The calls in a function. -/
  calls : HashMap String (List Call)
  /-- The method of a type of the project that serves a request. -/
  serve : String → List String

def Inside.of (D : Ways) (us : List Unit) (serve : String → List String) : Inside :=
  let fns := us.flatMap (·.fns)
  { ways := D, outs := HashMap.ofList (fns.map fun F => (F.name.text, F.outs)), params := HashMap.ofList (fns.map fun F => (F.name.text, F.params))
    calls := group (·.site.word) (us.flatMap fun u => u.steps.filterMap fun | .call c => some c | _ => none), serve }

def Frame.find (f : String) : List Frame → Option (List Name × List Frame)
  | [] => none
  | .call g args outer :: more => if g == f then some (args, outer) else Frame.find f more

/-- So many places are looked at for one handler. With more, the way to it is not known. -/
def stepsAtMost : Nat := 400

/-- The functions that can be at this place, by these calls. The state is how many places may still be looked at. -/
def Inside.at' (I : Inside) : Nat → List Frame → List String → Name → StateT Nat Option (List Served)
  | 0, _, _, _ => failure
  | n + 1, scope, makers, p => do
    if (← get) == 0 then failure
    modify (· - 1)
    match I.ways.params[p]? with
    | some (f, i) =>
      let some (args, outer) := Frame.find f scope | failure
      let some a := args[i]? | failure
      I.at' n outer makers a
    | none =>
      let idle := I.ways.idle p
      let ds := (I.ways.defs.getD p []).filter fun | .copy a => !idle.contains a | _ => true
      -- All that leads here has to be one of these.
      let sources := idle ++ ds.flatMap fun
        | .copy a => [a]
        | .val (.obj o k) => (List.range k).map fun i => o.sub s!"[{i}]"
        | .out c => match c.outs.idxOf? p with
          | some i => (match c.callee with | .known f => [f] | .value q => (I.ways.words.others q).filterMap (fun (v : Val) => match v with | .func f => some f | _ => none) | .method .. => []).filterMap fun (f : Name) => (I.outs.getD f.text [])[i]?
          | none => []
        | _ => []
      if ds.isEmpty || !I.ways.whole p sources then failure
      return (← ds.mapM fun
        | .copy a => I.at' n scope makers a
        | .val (.func f) => pure [{ fn := f.text, scope, makers }]
        | .val (.inst t) => pure ((I.serve t).map fun f => { fn := f, scope := [], makers })
        -- A list of arguments.
        | .val (.obj o k) => if k == 0 || o == Only.outside || Only.Name.isBox o || o.word == Only.viewWord then failure else
          return (← (List.range k).mapM fun i => I.at' n scope makers (o.sub s!"[{i}]")).flatten
        | .val (.text _) | .val (.mix _) => pure []
        | .out c => do
          let some i := c.outs.idxOf? p | failure
          let into (f : String) (scope' : List Frame) : StateT Nat Option (List Served) := do
            let some o := (I.outs.getD f [])[i]? | failure
            I.at' n (.call f c.args scope :: scope') (f :: makers) o
          match c.callee with
          | .known f => into f.text []
          | .value q => return (← (← I.at' n scope [] q).mapM fun (m : Served) => into m.fn m.scope).flatten
          | .method .. => failure
        | _ => failure).flatten

/-- Does this function give the request that it gets to somebody else? Then that one is at these places. -/
def Inside.next (I : Inside) (f : String) : List Name :=
  let mine (a : Name) : Bool := (I.params.getD f []).contains a || (I.ways.defs.getD a []).any fun | .copy b => (I.params.getD f []).contains b | _ => false
  ((I.calls.getD f []).filterMap fun c => match c.callee with
    | .value q => if c.args.any mine then some q else none
    | .method q m => if m.word == "ServeHTTP" && (c.args.drop 1).any mine then some q else none
    | _ => none).eraseDups

/-- The handlers behind the middleware at these functions. -/
def Inside.behind (I : Inside) : Nat → List Served → StateT Nat Option (List Served)
  | 0, _ => failure
  | n + 1, ms => return (← ms.mapM fun m => match I.next m.fn with
    | [] => pure [m]
    | qs => do
      let inner := (← qs.mapM fun q => I.at' 40 m.scope [] q).flatten
      if inner.isEmpty then failure else I.behind n inner).flatten

/-- The handlers of a route that gets these, by the calls around it. -/
def Inside.handlers (I : Inside) (scope : List Frame) (places : List Name) : Option (List Served) :=
  let found : StateT Nat Option (List Served) := do
    let direct ← places.mapM fun g => I.at' 40 scope [] g
    I.behind 8 direct.flatten
  (found.run' stepsAtMost).filter (!·.isEmpty)

end Ir.Rows
