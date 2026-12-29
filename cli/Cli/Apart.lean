module

public import Cli.Walked
meta import Cli.Repo
meta import Mitos.Walk
meta import Std.Data.HashSet
meta import Std.Data.HashMap

public section

/-!
# What only something general leads to

An interceptor of gRPC can get the handler of each service, so whoever starts a server leads to all operations. A reader names
such steps (`apart` in `readers/README.md`). An answer lists what is behind them like all else, and counts what has no other way.
-/

namespace Cli
open Mitos

/-- What these hops lead to without a state that `skip` has. -/
def without (hops : List Hop) (start : State) (skip : State → Bool) : Std.HashSet State := Id.run do
  let next := hops.foldl (init := (∅ : Std.HashMap State (List State))) fun m h =>
    if skip h.after then m else m.insert h.before (h.after :: m.getD h.before [])
  let mut seen : Std.HashSet State := {start}
  let mut todo := [start]
  -- A state gets into `todo` once, so there are no more rounds than states.
  for _ in [0:hops.length + 1] do
    let s :: rest := todo | break
    todo := rest
    for t in next.getD s [] do
      unless seen.contains t do
        seen := seen.insert t
        todo := t :: todo
  return seen

private def hop (a b : String) : Hop := ⟨⟨"code", a⟩, ⟨"uses", a, b, ""⟩, ⟨"code", b⟩⟩
#guard let seen := without [hop "a" "b", hop "b" "c", hop "a" "x", hop "x" "c", hop "x" "d", hop "c" "a"] ⟨"code", "a"⟩ (·.name == "x")
  ["a", "b", "c"].all (seen.contains ⟨"code", ·⟩) && !["x", "d"].any (seen.contains ⟨"code", ·⟩)

/-- What is general on a way, in words. It is empty if nothing is. -/
def Wired.general (w : Wired) (way : List State) : String := " or ".intercalate (unique (way.filterMap w.why))

/-- The states among `shown` that only something general leads to, and what that is. -/
def Walked.apart (w : Walked) (shown : List State) : Option (String × List State) :=
  let whys := unique (w.hops.filterMap fun h => w.why h.after)
  if whys.isEmpty then none else
    let others := without w.hops w.start fun s => (w.why s).isSome
    match shown.filter (!others.contains ·) with
    | [] => none
    | ss => some (" or ".intercalate whys, ss)

end Cli
