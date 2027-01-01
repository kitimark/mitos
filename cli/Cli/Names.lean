module

public import Cli.Wired
meta import Cli.Repo

public section

/-!
# What a name in a question stands for
-/

namespace Cli
open Mitos

/-- A name is given whole, from any `.` or `/` in it, or as a pattern with `*`. -/
def names (asked name : String) : Bool :=
  if asked.contains '*' then globMatch asked name || globMatch ("**/" ++ asked) name
  else name == asked || name.endsWith ("." ++ asked) || name.endsWith ("/" ++ asked)

#guard names "Server.Get" "server/app.Server.Get"
#guard !names "Server.Get" "server/app.BigServer.Get"
#guard names "app.v1.*/Get" "app.v1.Apps/Get"

/-- The kind that a question names, as in `operation:x`, and the name. -/
def Wired.part (w : Wired) (asked : String) : Option String × String :=
  let kinds := w.config.wires.flatMap fun x => [x.source, x.target]
  match asked.splitOn ":" with
    | k :: rest => if rest != [] && kinds.contains k then (some k, ":".intercalate rest) else (none, asked)
    | [] => (none, asked)

/-- Whether a question can mean this. What a library got has no name that a person knows. -/
def Wired.fits (w : Wired) (asked : String) (s : State) : Bool :=
  let (kind, name) := w.part asked
  s.point != library && kind.all (· == s.point) && names name s.name

/-- What is listed and fits. An exact name wins over the ends of longer ones. -/
def Wired.find (w : Wired) (asked : String) : List State :=
  let ok := w.spots.filter fun (p, n) => w.fits asked ⟨p, n⟩
  let exact := ok.filter (·.2 == (w.part asked).2)
  (if exact.isEmpty then ok else exact).map fun (p, n) => ⟨p, n⟩

/-! ### A generic name and its parts

A call through a generic interface leads to a name of its own for the arguments of the type, such as `It.At(of int)`. So that call is no link to `It.At`. A question
about `It.At` is about each of these names too. -/

/-- The generic name of which this one is a part: `It.At` for `It.At(of int)`. -/
def genericOf (n : String) : Option String := match n.splitOn "(of " with
  | whole :: _ :: _ => some whole
  | _ => none

#guard genericOf "a.It.At(of []int, string)" == some "a.It.At" && genericOf "a.It.At" == none

/-- Whether `x` is a part of `s`. -/
def isPart (s x : State) : Bool := x.point == s.point && genericOf x.name == some s.name

/-- These things and all their parts. Each command that looks for who leads to a thing asks for these. -/
def Wired.withParts (w : Wired) (ss : List State) : List State :=
  let given := Std.HashSet.ofList ss
  ss ++ (w.spots.map fun (p, n) => (⟨p, n⟩ : State)).filter fun x => !given.contains x && (genericOf x.name).any fun n => given.contains ⟨x.point, n⟩

/-- Where a walk from these things begins. Backward that is at the parts too. Forward the link `can-be` leads to them. -/
def Wired.from_ (w : Wired) (back : Bool) (ss : List State) : List State := if back then w.withParts ss else ss

/-- The two ends of a question. The one that is led to has its parts, without those that are at the other end. A pattern at the other end stands for the others,
so it has no part of this one. -/
def Wired.ends (w : Wired) (A B : List State) (back : Bool) : List State × List State :=
  let (used, users) := if back then (A, B) else (B, A)
  let all := w.withParts used
  let others := users.filter (!all.contains ·)
  let users := if others.isEmpty then users else others
  let used := all.filter (!users.contains ·)
  if back then (used, users) else (users, used)

/-- The question, from either end. -/
def Wired.query (w : Wired) (back : Bool) : Query := if back then Query.flip { wires := w.config.wires } else { wires := w.config.wires }

/-- The holes that can have the start of a link with a name that nobody listed, also where nobody read. Without one, a name with a `*` stands for
what is listed and for nothing else, as far as links go. -/
def Wired.unlisted (w : Wired) (q : Query) : List Hole :=
  let wires := table q.wires
  let listed := Std.HashSet.ofList w.spots
  (w.graph.ledger.holes q.rels).filter fun h => (wires.getD h.rel []).any fun x =>
    match (if x.back then h.dst else h.src) with
    | .name n => !listed.contains (onePoint x.source, n)
    | _ => true

end Cli
