module

public import Lean.Data.Name
public import Std.Data.HashMap.Iterator
public import Cli.Registered.Derive

/-! # What a registered name needs in order to act -/

set_option autoImplicit false

@[expose] public section

namespace Registered
open Lean

structure Acts where
  /-- What a source has to get to before the name acts. One of the lists is enough. -/
  needs : Std.HashMap Name (List (List Name)) := {}
  /-- Those that can always act, and the others by the first name that they need. This is `needs` in another order. -/
  always : List Name := []
  first : Std.HashMap Name (List (Name × List Name)) := {}
  /-- Those that only act in their own file. -/
  local_ : Std.HashSet Name := {}
  /-- What a name has in its type and its value. -/
  has : Std.HashMap Name (List Name) := {}
  /-- The names that it quotes. If Lean runs it, a source can get these. -/
  quotes : Std.HashMap Name (List Name) := {}
  /-- The names that it only writes, such as the right side of a `notation`. This works as `quotes` does. -/
  writes : Std.HashMap Name (List Name) := {}
  /-- The theorems for `grind`. -/
  grind : List Name := []
  /-- Those that have an attribute or are an instance. -/
  noted : Std.HashSet Name := {}
  /-- What Lean runs and never puts into a term, such as a macro. -/
  runs : Std.HashSet Name := {}
  /-- How many names the rules can give. See `Acts.all`. -/
  size : Nat := 0

/-- Write down one thing that is enough for `n` to act. -/
def Acts.need (a : Acts) (n : Name) : List Name → Acts
  | [] => { a with always := n :: a.always }
  | x :: xs => { a with first := a.first.insert x ((n, xs) :: a.first.getD x []) }

/-- Each name that a rule can give. -/
def Acts.all (a : Acts) : List Name :=
  a.always ++ a.first.toList.flatMap (·.2.map (·.1)) ++ a.has.toList.flatMap (·.2) ++ a.quotes.toList.flatMap (·.2) ++ a.writes.toList.flatMap (·.2)

/-- Put `needs` in the order in which `acting` asks. -/
def Acts.order (a : Acts) : Acts :=
  a.needs.toList.foldl (fun a (n, needs) => if needs.contains [] then a.need n [] else needs.eraseDups.foldl (·.need n) a) a

/-- What `acting` works on. The names are counted once for all sources. -/
def Acts.index (a : Acts) : Acts := { a.order with size := a.order.all.length }

/-- What is known of a name in one source: it acts there, it can be in a term, or Lean runs it while it reads the source. -/
inductive Fact where
  | act (n : Name)
  | term (n : Name)
  | ran (n : Name)
deriving DecidableEq, Hashable

/-- What follows from one fact, with the other facts that this takes. -/
def Acts.rules (a : Acts) (can here : Name → Bool) : Fact → List (Fact × List Fact)
  | .act _ => []
  | .term n => (.ran n, []) :: ((a.has.getD n []).filter can).map (.term ·, []) ++
      ((a.first.getD n []).filter (here ·.1)).flatMap fun (m, others) => [(.act m, others.map .term), (.term m, others.map .term)]
  | .ran n => ((a.has.getD n []).filter can).map (.ran ·, []) ++
      ((a.quotes.getD n [] ++ a.writes.getD n []).filter can).flatMap fun q => [(.act q, []), (.term q, [])]

def Acts.start (a : Acts) (can here : Name → Bool) (start more : List Name) : List Fact :=
  ((start ++ more).filter can).map .term ++ (more.filter can).map .act ++
    (a.always.filter here).flatMap fun n => [.act n, if a.runs.contains n then .ran n else .term n]

/-- All that is known of the names in a source which writes the names `start` and uses `more`. It `can` only use what it imports, and
`here` says whether a registered name can act in it. -/
def Acts.facts (a : Acts) (can here : Name → Bool) (start more : List Name) : Std.HashSet Fact :=
  derive (a.rules can here) (3 * (a.size + start.length + more.length)) (a.start can here start more)

/-- The names that act in such a source. -/
def Acts.acting (a : Acts) (can here : Name → Bool) (start more : List Name) : List Name :=
  (a.facts can here start more).toList.filterMap fun
    | .act n => some n
    | _ => none

/-- What is known in a source whatever it writes, for `Acts.after`. -/
def Acts.before (a : Acts) (can here : Name → Bool) : Derive.State Fact :=
  Derive.begin (a.rules can here) (3 * a.size) (a.start can here [] [])

/-- The same as `facts`, from what `before` gives for the same `can` and `here`. The declarations of one source have most of it in common. -/
def Acts.after (a : Acts) (can here : Name → Bool) (before : Derive.State Fact) (start more : List Name) : Std.HashSet Fact :=
  before.add (a.rules can here) (3 * (a.size + start.length + more.length)) (((start ++ more).filter can).map .term ++ (more.filter can).map .act)

/-- What `after` has and `before` has not. -/
def Acts.also (a : Acts) (can here : Name → Bool) (before : Derive.State Fact) (start more : List Name) : Std.HashSet Fact :=
  before.also (a.rules can here) (3 * (a.size + start.length + more.length)) (((start ++ more).filter can).map .term ++ (more.filter can).map .act)

end Registered
