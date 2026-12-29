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

/-- Whether a question can mean this. -/
def Wired.fits (w : Wired) (asked : String) (s : State) : Bool :=
  let (kind, name) := w.part asked
  kind.all (· == s.point) && names name s.name

/-- What is listed and fits. An exact name wins over the ends of longer ones. -/
def Wired.find (w : Wired) (asked : String) : List State :=
  let ok := w.spots.filter fun (p, n) => w.fits asked ⟨p, n⟩
  let exact := ok.filter (·.2 == (w.part asked).2)
  (if exact.isEmpty then ok else exact).map fun (p, n) => ⟨p, n⟩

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
