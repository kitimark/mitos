module

public import Lean.Data.Name
public import Std.Data.HashMap.Iterator
public import Derive

/-! # What a registered name needs in order to act -/

set_option autoImplicit false

@[expose] public section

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

/-- Write down one thing that is enough for `n` to act. -/
def Acts.need (a : Acts) (n : Name) : List Name → Acts
  | [] => { a with always := n :: a.always }
  | x :: xs => { a with first := a.first.insert x ((n, xs) :: a.first.getD x []) }

/-- Put `needs` in the order in which `Project.acting` asks. -/
def Acts.index (a : Acts) : Acts :=
  a.needs.toList.foldl (fun a (n, needs) => if needs.contains [] then a.need n [] else needs.eraseDups.foldl (·.need n) a) a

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

