module

public import Ir.Rows.All
public import Ir.Rows.Protocol
public import Ir.Rows.Texts

public section

/-!
# The operations of a project: who sends one, and what serves it

This is what the bridge asks for. It needs the units with their rows (`grown`) and the answer of the exact rule for them.
-/

namespace Ir.Rows
open Ir Std

structure Project where
  units : List Unit
  ans : Only.Ans
  words : Words

def Project.of (units : List Unit) (ans : Only.Ans) : Project := { units, ans, words := Ir.Rows.words ans units }

def told (c : Call) (what : String) : Bool := c.callee == .known (fact what)
/-- A method of a library that nobody in the project calls through an interface tells nothing: the router, the connection or the address has no value then. -/
def Project.idle (P : Project) (c : Call) : Bool := c.site.unit == factUnit &&
  let at' := if c.callee == .known (fact "serves HTTP") then 4 else if c.callee == .known (fact "sends HTTP") then 1 else 0
  (c.args[at']?.map fun a => (P.words.others a).isEmpty && (P.words.at' [] 20 a).isEmpty).getD true


/-- An operation with who sends it, or what serves it. -/
structure Told where
  op : Option String
  who : String
  at' : String
  http : Bool
  deriving Inhabited

/-- Is this of a package of JavaScript, and not of the language or the browser? -/
def foreign (f : Name) : Bool := f.unit == "library" && !f.text.startsWith "library js."

def Project.calls (P : Project) : List Call := P.units.flatMap fun u => u.steps.filterMap fun | .call c => if P.idle c then none else some c | _ => none

def Project.sent (P : Project) : List Told := P.calls.flatMap fun c =>
  if told c "sends HTTP" then (Web.sends P.words.vals c).map fun o => ⟨o.map Web.name, c.site.word, c.site.text, true⟩
  else if told c "sends gRPC" then
    let vs := (c.args[1]?.map P.words.vals).getD []
    (if vs.isEmpty then [none] else vs.map fun | .text s => grpcName s | .mix ps => ps.getLast?.bind grpcName | _ => none).eraseDups.map fun o => ⟨o, c.site.word, c.site.text, false⟩
  else
    -- A package of somebody else that gets an address can ask for it, and so can what nobody knows.
    let other := match c.callee with
      | .known f => foreign f
      | .value p => (P.words.others p).any fun | .any => true | .func f => foreign f | _ => false
      | _ => false
    let addressed := c.args.any fun a => (P.words.vals a).any fun | .text s | .mix (s :: _) => s.startsWith "/" || s.startsWith "http" | _ => false
    if other && addressed then [⟨none, c.site.word, c.site.text, true⟩] else []

def Project.served (P : Project) : List Told :=
  let S : Sol := { vals := P.words.vals, need := fun _ => true, loose := false }
  P.calls.flatMap fun c =>
  if told c "serves HTTP" then
    let fs := ((c.args[3]?.map P.words.vals).getD []).filterMap fun | .func f => some f.text | _ => none
    (Web.serves P.words.vals c).flatMap fun o => fs.map fun f => ⟨o.map Web.name, f, c.site.text, true⟩
  else if told c "serves one gRPC" then
    let fs := ((c.args[1]?.map P.words.vals).getD []).filterMap fun | .func f => some f.text | _ => none
    ((c.args[0]?.map P.words.vals).getD []).flatMap fun v => fs.map fun f => ⟨match v with | .text s => grpcName s | _ => none, f, c.site.text, false⟩
  else if told c "serves gRPC" then
    -- What runs around each operation of this server runs for this one too.
    let ops := grpcFacts.serves.flatMap fun r => (rows S r c).map fun (o, h) => (r, o, h.text)
    let around (r : Serves) := r.around.flatMap fun f => ((c.args[0]?.map P.words.vals).getD []).flatMap fun
      | .obj o _ => (P.words.vals (o.sub f)).flatMap fun | .func f => [f.text] | .inst t => P.units.flatMap fun u => u.impls.filterMap fun i => if i.type == t then some i.fn.text else none | _ => []
      | _ => []
    if ops.isEmpty then [⟨none, "", c.site.text, false⟩] else ops.flatMap fun (r, o, h) => (h :: around r).map fun h => ⟨grpcName o, h, c.site.text, false⟩
  else []

/-- The routes that a request of this client can come to. A narrower one takes it from a wider one. -/
def routesFor (o : String) (served : List Told) : List Told × Bool :=
  let all := (served.filterMap (·.op)).eraseDups.filterMap Cli.Route.Op.of?
  match Cli.Route.Op.of? o with
  | none => (served.filter (·.op == some o), false)
  | some c =>
    let hits := served.filter fun f => match f.op.bind Cli.Route.Op.of? with | some s => c.meets s != Cli.Route.Meets.no | none => false
    let clear := hits.filter fun f => match f.op.bind Cli.Route.Op.of? with | some s => c.clear s all | none => false
    (if clear.isEmpty then hits else clear, clear.isEmpty && !hits.isEmpty)

/-- Is this the name of an operation? -/
def isOp (n : String) : Bool := Cli.Route.isHttp n || n.contains '/' && (grpcName n).any (fun s => s == n || "/" ++ s == n) && !n.endsWith ".go"

/-- Where each function, box and operation leads, and what is open there. -/
def Project.links (P : Project) : HashMap String (List String) × HashMap String (List String) := Id.run do
  let sent := P.sent
  let served := P.served
  let mut next : HashMap String (List String) := ∅
  let mut holes : HashMap String (List String) := ∅
  for (x, y, w) in P.ans.goes do
    if y == "?" then holes := holes.insert x (w :: holes.getD x []) else next := next.insert x (y :: next.getD x [])
  for f in sent do
    match f.op with
    | some o =>
      next := next.insert f.who (o :: next.getD f.who [])
      if !next.contains o then
        next := next.insert o ((routesFor o (served.filter (·.http == f.http))).1.map (·.who))
        for s in (served.filter fun s => s.http == f.http && s.op.isNone).take 1 do holes := holes.insert o [s!"{s.at'} serves an operation that is not known"]
    | none => holes := holes.insert f.who (s!"{f.at'} sends an operation that is not known" :: holes.getD f.who [])
  for s in served do if let some o := s.op then
    next := next.insert o (s.who :: next.getD o [])
  return (next, holes)

/-! ### The rows as a whole -/

/-- One row for one name: of two the second would say nothing. -/
def twice (rs : List Row) : List String := (rs.foldl (fun (seen, out) r => if seen.contains r.callee then (seen, r.callee :: out) else (seen.insert r.callee, out)) ((∅ : HashSet String), ([] : List String))).2

end Ir.Rows
