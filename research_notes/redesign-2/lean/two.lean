import Mitos.Answer
import Mitos.Search
import Mitos.Find
open Mitos
/- One ledger, two questions. `uses`/`can-be`: the source. `runs`: what was compiled. -/
def src : Part := { unit := "p", read := ["uses"], links := [⟨"uses","other","closed","a.go:29"⟩, ⟨"uses","start","Flush","a.go:14"⟩] }
def obj : Part := { unit := "p", read := ["runs"], links := [⟨"runs","start","Flush",""⟩, ⟨"runs","Flush","W.FlushError",""⟩, ⟨"runs","W.FlushError","target",""⟩] }
def edit : Query := { wires := [⟨"code","uses",false,"code"⟩] }
def run : Query := { wires := [⟨"code","runs",false,"code"⟩] }
def show_ (ps : List Part) (q : Query) (a : String) : Option (List String × List String) :=
  (ask (.of { units := ["p"], parts := ps }) q [⟨"code",a⟩]).map fun x => ((x.states.map (·.name)).mergeSort (· ≤ ·), x.holes.map (·.why))
#eval show_ [src,obj] edit "other"
#eval show_ [src,obj] run "other"
#eval show_ [src,obj] run "start"
/- The code does not compile: no `obj`. Only the second question opens. -/
#eval show_ [src] edit "other"
#eval show_ [src] run "start"
/- A part that reads nothing adds links and promises nothing. -/
#eval show_ [src, { obj with read := [], links := obj.links.map fun l => { l with rel := "uses" } }] edit "start"
