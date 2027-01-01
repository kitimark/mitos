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

def told (c : Call) (what : String) : Bool := c.callee == .known (fact what)
/-- Is this of a package of JavaScript, and not of the language or the browser? -/
def foreign (f : Name) : Bool := f.unit == "library" && !f.text.startsWith "library js."

/-- The places that `sends` and `serves` ask for a text. One that is missing here is only not known. -/
def asksFor (X : Only.Ans) (units : List Unit) : List Name := Id.run do
  let bare : Words := { ans := X, table := ∅ }
  let objs (p : Name) := (bare.others p).filterMap fun | .obj o _ => some o | _ => none
  let mut out : Array Name := #[]
  let mut routers : HashSet Name := ∅
  for u in units do for s in u.steps do if let .call c := s then
    if match c.callee with | .known f => f.unit == factUnit || foreign f | _ => true then out := out ++ c.args.toArray
    if told c "sends HTTP" then for a in c.args.drop 3 do for o in objs a do out := out.push (o.sub Web.has)
    for r in grpcFacts.serves do if told c r.callee then
      for a in c.args[r.table]?.toList do for o in objs a do
        out := out.push (o.sub r.service)
        for v in bare.others (o.sub r.list) do if let .obj l k := v then out := out ++ ((List.range k).map fun i => l.sub (elem i r.op)).toArray
    if told c "serves HTTP" then
      let mut todo := (c.args.drop 4).flatMap objs
      repeat
        let o :: more := todo | break
        todo := more
        if routers.contains o then continue
        routers := routers.insert o
        out := out ++ #[o.sub " at", o.sub " root", o.sub " up"]
        todo := objs (o.sub " up") ++ todo
  return out.toList

def Project.of (units : List Unit) (ans : Only.Ans) : Project := { units, ans, words := Ir.Rows.words ans units (asksFor ans units) }

/-- A method of a library that nobody in the project calls through an interface tells nothing: the router, the connection or the address has no value then. -/
def Project.idle (P : Project) (c : Call) : Bool := c.site.unit == factUnit &&
  let at' := if c.callee == .known (fact "serves HTTP") then 4 else if c.callee == .known (fact "sends HTTP") then 1 else 0
  (c.args[at']?.map fun a => (P.words.others a).isEmpty && (P.words.texts a).isEmpty).getD true

/-- An operation with who sends it, or what serves it. -/
structure Told where
  op : Option String
  who : String
  at' : String
  http : Bool
  deriving Inhabited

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

/-- The units that look at the path of a request by themselves, in Go. A function there can serve an operation that no route has. -/
def Project.byHand (P : Project) : List String := P.units.filterMap fun u =>
  let takes (f : String) := u.steps.any fun | .is _ (.obj o _) => o.text == "any " ++ f | _ => false
  if takes "net/http.Request.URL" && takes "net/url.URL.Path" then some s!"{u.name} looks at the path of a request by itself" else none

/-- Is this the name of an operation? -/
def isOp (n : String) : Bool := Cli.Route.isHttp n || n.contains '/' && (grpcName n).any (fun s => s == n || "/" ++ s == n) && !n.endsWith ".go"

/-- Where each function, box and operation leads, and what is open there. -/
def Project.links (P : Project) : HashMap String (List String) × HashMap String (List String) := Id.run do
  let sent := P.sent
  let served := P.served
  let byHand := P.byHand.take 1
  let mut next : HashMap String (List String) := ∅
  let mut holes : HashMap String (List String) := ∅
  for (x, y, w) in P.ans.goes do
    if y == "?" then holes := holes.insert x (w :: holes.getD x []) else next := next.insert x (y :: next.getD x [])
  for f in sent do
    match f.op with
    | some o =>
      next := next.insert f.who (o :: next.getD f.who [])
      if !next.contains o then
        let to := (routesFor o (served.filter (·.http == f.http))).1.map (·.who)
        next := next.insert o to
        if f.http && to.isEmpty then holes := holes.insert o byHand
        for s in (served.filter fun s => s.http == f.http && s.op.isNone).take 1 do holes := holes.insert o (s!"{s.at'} serves an operation that is not known" :: holes.getD o [])
    | none => holes := holes.insert f.who (s!"{f.at'} sends an operation that is not known" :: holes.getD f.who [])
  for s in served do if let some o := s.op then
    next := next.insert o (s.who :: next.getD o [])
  return (next, holes)

/-! ### The rows as a whole -/

/-- One row for one name: of two the second would say nothing. -/
def twice (rs : List Row) : List String := (rs.foldl (fun (seen, out) r => if seen.contains r.callee then (seen, r.callee :: out) else (seen.insert r.callee, out)) ((∅ : HashSet String), ([] : List String))).2

end Ir.Rows
