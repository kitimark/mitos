module

public import Ir.Rows.All
public import Ir.Rows.Protocol
public import Ir.Rows.Texts
public import Ir.Rows.Ways
public import Ir.Rows.Inside

public section

/-!
# The operations of a project: who sends one, and what serves it

This is what the bridge asks for. It needs the units with their rows (`grown`) and the answer of the exact rule for them.
-/

namespace Ir.Rows
open Ir Std

/-- No object is here. What gets a text gets a part of this instead, so the exact rule knows that somebody writes there: a part of an object that nobody writes is no place.
A copy would make one place of all that get the same. -/
def aText : Name := ⟨"", "", "a text"⟩
/-- The units for the exact rule, without what is only a text. A list of texts is left out too, but not in a program that sends or serves something: a path can come out of one. -/
def heard (us : List Unit) : List Unit :=
  let written (u : Unit) : Unit := { u with steps := u.steps.map fun
    | .is d v => if v.words then .load d aText " text" else .is d v
    | .join d .. => .load d aText " text"
    | s => s }
  if us.any unit' then us.map written else us.map fun u => (written u).quiet
where unit' (u : Unit) : Bool := u.steps.any fun | .call c => (match c.callee with | .known f => f.unit == factUnit | _ => false) | _ => false

structure Project where
  units : List Unit
  ans : Only.Ans
  words : Words

def told (c : Call) (what : String) : Bool := c.callee == .known (fact what)
/-- A route, or middleware with a path. That can answer by itself, and most only look at the request. -/
def servesHttp (c : Call) : Bool := told c "serves HTTP" || told c "can serve HTTP"
/-- A unit of a script is its file. -/
def isScript (unit : String) : Bool := ["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs", "vue", "svelte", "astro", "html", "mdx"].contains ((unit.splitOn ".").getLastD "")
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
    if told c "serves gRPC" then for a in c.args[1]?.toList do for o in objs a do
      out := out.push (o.sub serviceName)
      for r in grpcServes do
        for v in bare.others (o.sub r.list) do if let .obj l k := v then out := out ++ ((List.range k).map fun i => l.sub (elem i r.op)).toArray
    if servesHttp c then
      let mut todo := (c.args.drop 4).flatMap objs
      repeat
        let o :: more := todo | break
        todo := more
        if routers.contains o then continue
        routers := routers.insert o
        out := out ++ #[o.sub " at", o.sub " within", o.sub " root", o.sub " up", o.sub " via", o.sub " alone", o.sub " mounted", o.sub " relative"]
        todo := objs (o.sub " up") ++ objs (o.sub " via") ++ todo
  return out.toList

def Project.of (units : List Unit) (ans : Only.Ans) : Project := { units, ans, words := Ir.Rows.words ans units (asksFor ans units) }

/-- A method of a library that nobody in the project calls through an interface tells nothing: the router, the connection or the address has no value then. -/
def Project.idle (P : Project) (c : Call) : Bool := c.site.unit == factUnit &&
  let at' := if servesHttp c then 4 else if c.callee == .known (fact "sends HTTP") then 1 else 0
  (c.args[at']?.map fun a => (P.words.others a).isEmpty && (P.words.texts a).isEmpty).getD true

/-- An operation with who sends it, or what serves it. -/
structure Told where
  op : Option String
  who : String
  at' : String
  http : Bool
  /-- The functions between who sends and the client, which do it for their callers: the address is an argument of them. -/
  through : List String := []
  /-- Handlers that `who` runs for another route only. -/
  not : List String := []
  /-- The functions that gave the handler, as in `HandleFunc("/a", newHandler(s))`. -/
  makers : List String := []
  /-- What stands at the route as its handler, if that is known. What else runs there is middleware: it runs before the handler, and serves nothing. -/
  handlers : List String := []
  /-- Middleware of this route that hands its request to these handlers and to no other one. -/
  steps : List String := []
  /-- The methods that an operation without a name can have. Empty: each one. -/
  methods : List String := []
  /-- The last parts that the path of an operation without a name can have. Empty: each one. -/
  lasts : List String := []
  /-- Why the operation has no name, if that is not because of a part that nobody knows. -/
  why : String := ""
  deriving Inhabited, BEq

/-- What a person reads about an operation without a name. -/
def Told.reason (t : Told) (sends : Bool) : String := if t.why != "" then t.why else (if t.at' == "" then "a library" else t.at') ++ " " ++ match t.http, sends with
  | true, true => "sends an HTTP request whose operation is not known"
  | true, false => "serves a path that is computed"
  | false, true => "sends, and it is not known for which operation"
  | false, false => "serves an operation that is not known"

/-- The methods that somebody calls where the values say whose it is. -/
def Project.asked (P : Project) : HashSet String := .ofList (P.units.flatMap fun u => u.steps.filterMap fun | .call { callee := .method _ m, site, .. } => if site.text == "" then none else some ((m.word.dropSuffix? (ofProject "")).map (·.copy) |>.getD m.word) | _ => none)
/-- This is in a function that Go makes for a method of something inside a struct, such as `app.Handle` of `struct{ *http.ServeMux }`, and nobody calls one with this name by an
interface. A call that names it goes to the router itself, so a route here is none. -/
def unasked (asked : HashSet String) (c : Call) : Bool := c.site.text == "" && match c.site.word.dropSuffix? " (by its field)" with
  | some f => !asked.contains ((f.copy.splitOn ".").getLastD "")
  | none => false
def Project.calls (P : Project) : List Call :=
  let asked := P.asked
  P.units.flatMap fun u => u.steps.filterMap fun | .call c => if P.idle c || unasked asked c then none else some c | _ => none

/-- All functions that stand somewhere as a value. -/
def Project.values (P : Project) : List String := (P.units.foldl (init := (∅ : HashSet String)) fun m u => u.steps.foldl (init := m) fun m s => match s with | .is _ (.func f) => m.insert f.text | _ => m).toList

/-- A last stop: together these places have so many values that to look through them, for each call, would take minutes, and would find about all functions that are values. -/
def Project.crowd (P : Project) (ps : List Name) : Bool := (ps.foldl (fun n p => n + ((P.words.ans.place[p]?).map fun i => (Only.at' P.words.ans.vals i).size).getD 0) 0) > 500000

/-- The functions that run if somebody runs a value of these, each once. In a crowd it can be each function that is a value. -/
def handlersOf (P : Project) (vs : List Val) (deep : Bool := false) : List String :=
  let items : Val → List Name := fun | .obj o n => (parts "[*]" n).map (o.sub ·) | _ => []
  let vs := once vs
  if P.crowd (vs.flatMap items) then P.values else
  -- In JavaScript what is in a list of a list, too: `get(path, [login, [show]])`.
  let inner (v : Val) : List Val := (items v).flatMap fun x => (P.words.others x).filter fun | .obj .. => true | _ => false
  let all := if deep then once (vs ++ vs.flatMap inner) else vs
  if P.crowd (all.flatMap items) then P.values else
  once <| all.flatMap fun
  | .func f => [f.text]
  | .inst t => P.units.flatMap fun u => u.impls.filterMap fun i => if i.type == t && i.word == "ServeHTTP" then some i.fn.text else none
  | v@(.obj ..) => (items v).flatMap fun x => (P.words.others x).filterMap fun | .func f => some f.text | _ => none
  | _ => []

def Project.ways (P : Project) : Ways := Ways.of P.units P.words

/-- Each way to send by this call: a helper that gets the address sends what each of its callers asks for. -/
def sentBy (D : Ways) (c : Call) (ops : (Name → List Val) → List (Option String)) (http : Bool) (methods : (Name → List Val) → List String := fun _ => []) : List Told :=
  (D.split c c.args).flatMap fun (w, V) =>
    let level := w.frames.length
    let who := w.fn c.site.word level
    let at' := match w.frames.getLast? with | some k => D.line k {} | none => D.line c {}
    (ops V).map fun o => { op := o, who, at', http, through := ((List.range level).map (w.fn c.site.word)).filter (· != who), methods := if o.isNone then methods V else [] }

/-- Does this text say where something is? `["", "/a"]` does, and `a/b` is as well the name of a package or a type of media. -/
def isAddress : Val → Bool
  | .text s => (s.startsWith "/" || s.startsWith "http") && s.toList.any Char.isAlphanum
  | .mix ps => (ps.headD "").startsWith "http" || ps.any fun s => s.contains '/' && s.toList.any Char.isAlphanum && !s.contains ' '
  | _ => false

/-- The places that an address can come to, also as a part of a text, or after a function made another text of it. What is there can be not known, and it is an address all the same. -/
def addresses (D : Ways) : HashSet Spot := Id.run do
  let X := D.words.ans
  let isUrl (p : Name) := (D.words.others p).any fun | .obj o _ => o.text.endsWith "› url" | _ => false
  let mut joins : HashMap Spot (List Spot) := ∅
  let mut todo := X.place.toList.filterMap fun (p, i) => if p.text.endsWith "› url text" then some (.nr i) else none
  for (d, ds) in D.defs.toList do for x in ds do
    match x with
    | .val v => if isAddress v then todo := spot X d :: todo
    | .join a b =>
      if isUrl a || isUrl b then todo := spot X d :: todo
      if d.text.endsWith "› between trail" && (D.defs.getD a []).any fun | .val (.text s) => s.contains '/' | _ => false then todo := spot X b :: todo
      -- What a text was made of, and the text.
      let (from', to') := if d.text.endsWith " trail" then ([a], b) else ([a, b], d)
      for q in from' do joins := joins.insert (spot X q) (spot X to' :: joins.getD (spot X q) [])
    | _ => pure ()
  let mut seen : HashSet Spot := ∅
  repeat
    let s :: more := todo | break
    todo := more
    unless seen.contains s do
      seen := seen.insert s
      todo := joins.getD s [] ++ (match s with | .nr i => (Only.at' X.to i).list.map .nr | _ => []) ++ todo
  return seen

/-- The functions of libraries that can get to gRPC and are not read, each as its package and its name. The reader for Go says for each unit which ones it mentions. -/
def Project.speakers (P : Project) : HashSet String := .ofList (P.units.flatMap fun u => u.steps.filterMap fun
  | .is d (.text p) => if d.text.endsWith " speaks" && !Go.isKnown (Go.canon ((p.splitOn " ").headD "")) then some p else none
  | _ => none)

/-- What goes out from, or is served by, a library that is not read: a call into it is an open place. -/
def Project.spoken (P : Project) (D : Ways) (serves : Bool) : List Told :=
  let units := P.speakers
  if units.isEmpty then [] else P.calls.flatMap fun c =>
    let into := (match c.callee with
      | .known f | .method _ f => [f]
      | .value p => (P.words.others p).filterMap fun | Val.func f => some f | _ => none).find? fun (f : Name) => units.contains s!"{f.unit} {((f.text.splitOn ".").getLast?).getD ""}" && !f.text.startsWith "set "
    let server := c.args.any fun a => (P.words.others a).any fun | Val.obj o _ => o.text.endsWith "› peer" | _ => false
    match into with
    | some f => if serves && !server then [] else
      [{ op := none, who := if serves then "" else c.site.word, at' := D.line c {}, http := false, why := s!"{D.line c {}} calls {f.text}, which uses gRPC and is not read" }]
    | none => []

/-- gRPC watches the health of a server by itself, if the package for that is there and a configuration asks for it. -/
def Project.watched (P : Project) (D : Ways) : List Told :=
  if !P.calls.any fun c => c.callee.static == some "google.golang.org/grpc/health.init" then [] else
  P.calls.flatMap fun c => if !told c "asks for health" then [] else (((c.args[0]?.map P.words.texts).getD []).flatMap fun
    | .text s => if (s.splitOn "healthCheckConfig").length > 1 then [some "grpc.health.v1.Health/Watch"] else []
    | _ => [none]).eraseDups.map fun o => { op := o, who := c.site.word, at' := D.line c {}, http := false }

/-- Where a call of `Invoke` or `NewStream` has the name of the operation, by an interface that the project wrote and with an object that nobody here makes. Who wrote
`Invoke(ctx, "/shop.Shop/Buy", in, out)` means a connection of gRPC, which fits the interface. -/
def Project.byShape (P : Project) (c : Call) : Option Name :=
  match c.callee with
  | .method v f =>
    let at' := if f.text.endsWith ").Invoke" && c.args.length > 4 then some 2 else if f.text.endsWith ").NewStream" && c.args.length > 3 then some 3 else none
    let vs := P.words.others v
    if vs.isEmpty || vs.any (fun v => v == .any || v == Only.lib) then (at'.bind (c.args[·]?)).filter fun a => (P.words.texts a).any fun | .text s => s.startsWith "/" && (grpcName s).isSome | _ => false else none
  | _ => none

/-- The operations that this can be, and `none` for one that nobody knows. -/
def opsAt (op : Name) (V : Name → List Val) : List (Option String) := let vs := V op
  (if vs.isEmpty then [none] else vs.map fun | .text s => grpcName s | .mix ps => ps.getLast?.bind grpcName | _ => none).eraseDups

/-- The operations that the comment of generated code gives to a method of a client. -/
def Project.commented (P : Project) (D : Ways) : HashMap String (List String) := group (·.1) (P.calls.flatMap fun c =>
  if !told c "is for gRPC" then [] else match c.args[1]? with
    | some op => (sentBy D { c with args := [op] } (opsAt op) false).filterMap fun t => t.op.map (t.who, ·)
    | none => []) |>.map fun _ xs => (xs.map (·.2)).eraseDups

def Project.sentAll (P : Project) (D : Ways) : List Told :=
  let urls := addresses D
  -- The address in `app.get("/a", f)` is one that it serves.
  let servers : HashSet (String × String) := .ofList (P.calls.filterMap fun c => if c.callee.static.any fun f => (Script.unreadServer f).isSome then some (c.site.word, c.site.text) else none)
  P.calls.flatMap fun c =>
  if told c "sends HTTP" then sentBy D c (fun V => (Web.sends V c).map (·.map Web.name)) true fun V => match c.args with
    | [m, _, _, options] => let ms := Web.methods V m options; if ms.all fun m => m.any ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"].contains then (ms.filterMap id).eraseDups else []
    | _ => []
  else if let some op := if told c "sends gRPC" then c.args[1]? else P.byShape c then
    let ops := opsAt op
    sentBy D { c with args := if told c "sends gRPC" then c.args.drop 1 else [op] } ops false
  else
    -- A package of somebody else that gets an address can ask for it, and so can what nobody knows.
    let other := match c.callee with
      | .known f => foreign f
      -- In JavaScript a value without a type can be a library that nobody read, `x.load(url)`. Go has a type there.
      | .value p => (P.words.others p).any fun | .any => true | .func f => foreign f | .obj o _ => o == Only.outside && isScript c.site.unit | _ => false
      | _ => false
    let addressed := c.args.any fun a => urls.contains (spot P.words.ans a) || (P.words.vals a).any isAddress
    if other && addressed && !servers.contains (c.site.word, c.site.text) then [{ op := none, who := c.site.word, at' := c.site.text, http := true }] else []

/-- **A request that `httptest.NewRequest` makes is no doubt if it only gets to routers and handlers that are followed.** No client can send one, so it comes to what somebody hands it
to. The values say what that is. If a router that nobody reads gets it, as in `app.Test(r)`, each operation can be meant. A handler hands its request to many functions of libraries
that only read it, such as `mux.Vars(r)`, and that is none of these, unless it is `ServeHTTP`. Not seen: a request in a struct that goes to a library as a whole. -/
def Project.madeRequests (P : Project) : List Told :=
  let made := P.calls.filterMap fun c => if told c "makes a request" then some (c, (c.args.flatMap P.words.others).filterMap fun | .obj o _ => if o.text.endsWith "› request" then some o else none | _ => none) else none
  if made.isEmpty then [] else
  let ours : HashSet Name := .ofList (made.flatMap (·.2))
  let own : HashMap String Fn := .ofList (P.units.flatMap fun u => u.fns.map fun F => (F.name.text, F))
  let followed (f : String) : Bool := f.startsWith "‹" || own.contains f
  let serve := group (·.type) (P.units.flatMap fun u => u.impls.filter (·.word == "ServeHTTP"))
  let requests (a : Name) : List Name := (P.words.others a).filterMap fun | .obj o _ => if ours.contains o then some o else none | _ => none
  -- All that can be there serves in a way that is followed.
  let known (h : Name) : Bool := let vs := P.words.others h
    !vs.isEmpty && vs.all fun
      | .func f => followed f.text
      | .inst t => (serve.getD t []).any fun i => followed i.fn.text || i.fn.unit == factUnit
      | .obj o _ => o.text.startsWith "‹" || o.word == Only.viewWord || !(o == Only.outside || Only.Name.isBox o)
      | .any => false
      | _ => true
  let strange (q : Name) : Bool := let vs := P.words.others q; vs.isEmpty || vs.any fun | .any => true | .obj o _ => o == Only.outside || Only.Name.isBox o | .func f => !followed f.text | _ => false
  let bad : HashSet Name := .ofList (P.calls.flatMap fun c =>
    let rs := c.args.flatMap requests
    if rs.isEmpty then [] else
    let handler := match own[c.site.word]? with | some F => F.params.length == (if F.method then 3 else 2) && F.params.getLast?.any (fun p => !(requests p).isEmpty) | none => false
    if told c "serves each HTTP" then if c.args.head?.any known then [] else rs else
    match c.callee with
    | .known f => if f.unit == factUnit || followed f.text || f.unit.startsWith "net/http" || handler && !f.text.endsWith ".ServeHTTP" then [] else rs
    | .method q m => if m.word.endsWith (ofProject "") || !strange q || (handler || m.unit.startsWith "net/http") && m.word != "ServeHTTP" then [] else rs
    | .value q => if c.site.word.startsWith "‹" || handler || !strange q then [] else rs)
  made.flatMap fun (c, os) => if !os.isEmpty && !os.any bad.contains then [] else
    [{ op := none, who := c.site.word, at' := c.site.text, http := true, why := s!"{c.site.text} makes a request with httptest.NewRequest, and what serves it is not known" }]

def Project.sent (P : Project) (D : Ways) : List Told :=
  let commented := P.commented D
  -- Such a method takes its operation out of a list, `this.methods[2]`, and if nobody knows how the list was made, the comment still says which one it is.
  let sentAll := if commented.isEmpty then P.sentAll D else (P.sentAll D).flatMap (fun t => match commented[t.who]? with
    | some ops => if t.http then [t] else ops.map fun o => { t with op := some o }
    | none => [t]) |>.eraseDups
  let all := sentAll ++ P.madeRequests ++ P.spoken D false ++ P.watched D
  -- At a call that says its operation, the client itself knows no more.
  -- A member that is taken off the client has a function of its own, so the calls of that one say it too.
  let known : HashSet (String × String) := .ofList (all.flatMap fun t => if t.http || t.op.isNone then [] else
    if (t.who.splitOn " told ").length > 1 then ("", t.at') :: (D.callers.getD t.who []).map fun k => ("", k.site.text) else [(t.who, t.at')])
  all.filter fun t => t.http || t.op.isSome || !t.through.any (·.endsWith "› member") || !known.contains (t.who, t.at') && !known.contains ("", t.at')

/-- The functions of Go that look at the path of a request by themselves. A place begins with the name of its function. -/
def Project.looks (P : Project) : List String :=
  let isPath (n : Name) := ["net/url.URL.Path", "net/url.URL.RawPath", "net/http.Request.RequestURI"].any fun f => n.text.endsWith (" " ++ f)
  (P.units.flatMap fun u => u.steps.filterMap fun
    | .copy d s => if isPath s && !isPath d then some (".".intercalate ((d.text.dropWhile (· == '\'')).copy.splitOn ".").dropLast) else none
    | _ => none).eraseDups.filter fun f => P.units.any fun u => u.fns.any (·.name.text == f)

/-- The paths that each function compares something with. -/
def Project.compares (P : Project) : HashMap String (List String) :=
  group (·.1) (P.units.flatMap fun u => u.steps.filterMap fun | .is d (.text s) => (d.text.dropSuffix? " compares").map fun f => (f.copy, s) | _ => none) |>.map fun _ xs => (xs.map (·.2)).eraseDups

/-- What each function leads to in one step. Many links are there for more than one reason, and once is enough. -/
def steps (goes : HashSet (String × String × String)) : HashMap String (List String) :=
  (goes.fold (init := (∅ : HashMap String (HashSet String))) fun m (a, b, _) => if b == "?" then m else m.alter a fun o => some ((o.getD ∅).insert b)).map fun _ xs => xs.toList

/-- All that these functions lead to, without them. -/
def leadsTo (to' : HashMap String (List String)) (fs : List String) (through : String → Bool := fun _ => true) : HashSet String := Id.run do
  let mut seen : HashSet String := ∅
  let mut todo := fs.flatMap fun f => (to'.getD f []).filter through
  repeat
    let f :: more := todo | break
    todo := more
    unless seen.contains f do
      seen := seen.insert f
      for g in to'.getD f [] do if !seen.contains g && through g then todo := g :: todo
  return seen

/-- The links from the other side. -/
def turned (to' : HashMap String (List String)) : HashMap String (List String) :=
  to'.fold (init := ∅) fun m a bs => bs.foldl (init := m) fun m b => m.alter b fun o => some (a :: o.getD [])

/-- All that lead to one of these, where each step on the way and the end is `through`. -/
def leadHere (from' : HashMap String (List String)) (fs : List String) (through : String → Bool := fun _ => true) : HashSet String := Id.run do
  let mut seen : HashSet String := ∅
  let mut todo := (fs.filter through).flatMap (from'.getD · [])
  repeat
    let f :: more := todo | break
    todo := more
    unless seen.contains f do
      seen := seen.insert f
      if through f then for g in from'.getD f [] do if !seen.contains g then todo := g :: todo
  return seen

/-- `NewBankHandler(svc)` and `RegisterBankHandler(server, svc)` of generated code of Connect serve what somebody gives them. If nobody here names one, nobody here serves by it. -/
def Project.unusedServers (P : Project) : HashSet String :=
  let named : HashSet String := .ofList (P.units.flatMap fun u => u.steps.flatMap fun
    | .call c => (Callee.name c.callee).toList.map (·.text)
    | .is _ (.func f) => [f.text]
    | _ => [])
  .ofList (P.units.flatMap fun u => u.fns.filterMap fun F =>
    let w := ((F.name.text.splitOn ".").getLast?).getD ""
    if u.name.endsWith "connect" && w.endsWith "Handler" && (w.startsWith "New" || w.startsWith "Register") && !named.contains F.name.text then some F.name.text else none)

/-- The handler of a server gets each path. One that only hands on to a router serves nothing by itself, unless it looks at the path. A function that looks at the path, and
that no known route or server leads to, can serve each operation, so it is a hole. -/
def Project.servedWhole (P : Project) (D : Ways) (routes : List String) : List Told :=
  let unused := P.unusedServers
  let looks := P.looks.filter fun f => !unused.contains ((f.splitOn "$").headD "")
  let paths := P.compares
  let to' := steps P.ans.goes
  let own : HashSet String := .ofList (P.units.flatMap fun u => u.fns.map (·.name.text))
  let handlers := P.calls.flatMap fun c => if !told c "serves each HTTP" then [] else
    -- A server or a test made this request. The one that a route hands on says nothing of the root.
    let byHand := match c.args with | [_, q] => (P.words.others q).any (fun | .obj o _ => (P.words.vals (o.sub " root")).any (fun | .text _ => true | _ => false) | _ => false) | _ => true
    if !byHand then [] else ((handlersOf P ((c.args[0]?.map P.words.vals).getD [])).filter fun f => own.contains f && !f.startsWith "‹").map (c, ·)
  let from' := if handlers.isEmpty then ∅ else turned to'
  let ends := from'.toList.filterMap fun (g, _) => if g.endsWith "› route" || g.endsWith ".ServeHTTP" then some g else none
  let (hands, sees) := (leadHere from' ends, leadHere from' looks)
  -- A path that it compares with is one that it serves. It can take others too, such as all with the same start.
  -- What another handler compares is its own affair.
  let near := (looks.filter fun g => !(paths.getD g []).isEmpty).map fun g => (g, leadHere from' [g] fun g => !g.endsWith "› route" && !g.endsWith "ServeHTTP" && !g.startsWith "what ")
  let serves (f : String) : List String := if hands.contains f && !looks.contains f && !sees.contains f then [] else
    "/{**}" :: ((near.filter fun (g, to) => g == f || to.contains f).flatMap fun (g, _) => paths.getD g []).eraseDups.filter fun p => !p.contains '{' && (Cli.Route.Op.of? ("* " ++ p)).isSome
  let all := handlers.flatMap fun (c, f) => (serves f).map fun p => { op := some ("* " ++ p), who := f, at' := D.line c {}, http := true, not := [""] }
  let known := leadsTo to' (routes ++ all.map (·.who))
  all ++ (looks.filter fun f => !known.contains f && !all.any (·.who == f)).map fun f => { op := none, who := f, at' := "", http := true, not := [""], why := s!"{f} looks at the path of a request by itself" }

/-- What a package serves that has no rows: one hole for each unit that uses it. -/
def Project.servedUnread (P : Project) : List Told := P.units.flatMap fun u =>
  let uses := u.steps.filterMap fun | .call c => c.callee.static.bind fun f => if f.startsWith "get " || f.startsWith "set " then none else (Script.unreadServer f).map fun p => (p, c) | _ => none
  (uses.take 1).map fun (p, c) => { op := none, who := c.site.word, at' := c.site.text, http := true, not := [""], why := s!"{c.site.text} has {p}, and what it serves is not read" }

/-- **In JavaScript a value that nobody knows can be a router**, as in `r.get("/a", list)` or `r.service(Orders, { get })` if `r` has no type. Which operation it is needs the
place of the router, so these handlers serve one that is not known. Only a call that looks like it counts: an address, or `request` for an event, and then a function of the project. -/
def Project.servedAny (P : Project) : List Told := P.units.flatMap fun u => if !isScript u.name then [] else
  let words := Script.verbs ++ ["all", "use", "route", "on", "handle", "service", "rpc"]
  let taken : HashMap Name (String × Name) := .ofList (u.steps.filterMap fun | .load d p f => if f.startsWith "." && words.contains (f.drop 1).copy then some (d, (f.drop 1).copy, p) else none | _ => none)
  if taken.isEmpty then [] else
  let members := u.steps.foldl (init := taken) fun m x => match x with | .copy d s => (taken[s]?).elim m fun t => m.insertIfNew d t | _ => m
  u.steps.flatMap fun
    | .call { callee := .value d, site, args, .. } => match members[d]? with
      | none => []
      | some (w, p) =>
        let vs := P.words.others p
        if !(vs.isEmpty || vs.any fun | .any => true | .obj o _ => o == Only.outside || o.text == "a value without a type" | _ => false) then [] else
        let told (http : Bool) (what : String) (given : List Name) : List Told :=
          let vs := given.flatMap P.words.vals
          -- What is in any part of an object that is written out, `{ get }`.
          let parts := (once vs).filterMap fun | .obj o _ => some (o.sub "{*}") | _ => none
          let fs := if P.crowd parts then P.values else handlersOf P (vs ++ parts.flatMap P.words.others) true
          let why := s!"{site.text} calls {w} of a value that nobody knows, and that can register {what}"
          if fs.isEmpty then [] else [{ op := none, who := site.word, at' := site.text, http, not := [""], handlers := fs, why }]
        let first := (args[1]?.map P.words.vals).getD []
        if w == "service" || w == "rpc" then told false "a service" (args.drop 2)
        else if w == "on" then if first.contains (.text "request") then told true "a server" (args.drop 2) else []
        else if w == "use" || w == "route" then told true "a route" (args.drop 1)
        else if first.any isAddress then told true "a route" (args.drop 2) else []
    | _ => []

/-- As an interface, a router is also what reflection finds in its type, and that is one object for all of this type. A row made the router itself, and its routes are there. -/
def made (V : Name → List Val) (p : Name) : List Val :=
  let vs := V p
  let own := vs.filter fun | .obj o _ => o.word != Only.viewWord | _ => true
  if own.any (fun | .obj .. => true | _ => false) then own else vs

/-- For the handlers behind middleware. -/
def Project.inside (P : Project) (D : Ways) : Inside :=
  let serve := group (·.1) (P.units.flatMap fun u => u.impls.filterMap fun i => if i.word == "ServeHTTP" && !i.fn.text.startsWith "‹" then some (i.type, i.fn.text) else none)
  Inside.of D P.units fun t => (serve.getD t []).map (·.2)

/-- What is known of the requests of routers. It is worked out once, so it is no function. -/
structure Apart where
  inside : Inside
  led : Led
  /-- Who stored a request or its root at a router: the place of the router, and what was stored. -/
  stores : HashMap String (List (Name × Name))

def Project.apart (P : Project) (inside : Inside) : Apart :=
  let led := inside.requests
  { inside, led, stores := if led.through.isEmpty then ∅ else (group (·.1) (P.units.flatMap fun u => u.steps.flatMap fun
    | .store h path s => if path != " via" && path != " root" then [] else (P.words.others h).filterMap fun | .obj o _ => if o.text.endsWith "› router" then some (o.text ++ path, h, s) else none | _ => none
    | _ => [])).map fun _ xs => xs.map (·.2) }

/-- The values of the places, where a router has the requests that it gets, and not those of each router behind the same middleware. -/
def Apart.vals (A : Apart) (P : Project) (V : Name → List Val) (p : Name) : List Val :=
  let of (path : String) (more : Name → List Val) : Option (List Val) := (p.text.dropSuffix? path).bind fun r => do
    let all ← A.stores[p.text]?
    let (behind, own) := all.partition fun (h, _) => (A.inside.owner h).any A.led.through.contains
    if behind.isEmpty then none else
      -- What a library gives back is there next to the request that its row makes, and it is the same one.
      let made (vs : List Val) : List Val := let ours := vs.filter fun | .obj o _ => !Only.Name.isBox o | _ => false; if ours.isEmpty then vs else ours
      let paired := (A.led.pairs.getD r.copy []).flatMap fun q => made (more q)
      let said := all.flatMap fun (_, s) => V s
      some ((own.flatMap (fun (_, s) => V s) ++ paired ++ (V p).filter (!said.contains ·)).eraseDups)
  ((of " via" V).or (of " root" fun q => (P.words.others q).flatMap fun | .obj o _ => V (o.sub " root") | _ => [])).getD (V p)

/-- Middleware with a path runs for the routes that a request for this path can come to. So each route leaves out what is for other paths. -/
def Project.pathed (P : Project) (routes : List Told) : List Told :=
  let V := made P.words.vals
  let ways := P.calls.flatMap fun c => if !told c "can serve HTTP" then [] else
    let ops := (Web.serves V { c with args := c.args.take 5 })
    (handlersOf P ((c.args.drop 5).flatMap P.words.vals) true).map (·, ops)
  if ways.isEmpty then routes else
  let by_ := (group (·.1) ways).map fun _ xs => xs.flatMap (·.2)
  let meets (o : Cli.Route.Op) : Option Cli.Route.Op → Bool
    | none => true
    | some w => o.meets w != Cli.Route.Meets.no || w.meets o != Cli.Route.Meets.no
  routes.map fun t => match t.op.bind Cli.Route.Op.of? with
    | none => t
    | some o => { t with not := t.not ++ by_.toList.filterMap fun (f, ops) => if t.handlers.contains f || t.makers.contains f || ops.any (meets o) then none else some f }

def Project.served (P : Project) (D : Ways) : List Told :=
  let routes := P.pathed (servedRoutes P D)
  routes ++ P.servedWhole D (routes.map (·.who)) ++ P.servedUnread ++ P.servedAny ++ P.spoken D true
where servedRoutes (P : Project) (D : Ways) : List Told :=
  let inside := P.inside D
  let unused := P.unusedServers
  let V := made P.words.vals
  let apart := P.apart inside
  P.calls.flatMap fun c =>
  let at' := D.line c {}
  -- Most middleware with a path only looks at the request. What a library made, such as `cors()`, would be an operation that leads nowhere, and without a path it is no operation.
  if servesHttp c && !(told c "can serve HTTP" && ((handlersOf P ((c.args.drop 5).flatMap P.words.vals) true).isEmpty || (c.args[2]?.map P.words.texts).all (·.isEmpty))) then
    let fs := ((c.args[3]?.map P.words.vals).getD []).filterMap fun | .func f => some f.text | _ => none
    -- The dialect and the route are of this call. The rest belongs together.
    let given := (c.args.drop 5)
    let script := !["go", "brace", "gateway"].any fun d => ((c.args[0]?.map P.words.texts).getD []).contains (.text d)
    let all := handlersOf P (given.flatMap P.words.vals) script
    ((D.split c (c.args.drop 1 |>.eraseIdx 2)).flatMap fun (w, V) =>
      let here := handlersOf P (given.flatMap V) script
      -- What gives a router gives no handler: the routes of that one have theirs.
      let vs := given.flatMap (made V)
      let router := vs.any (fun | .obj .. => true | _ => false) && vs.all fun | .obj o _ => o.text.endsWith "› router" | .inst _ | .text _ | .mix _ => true | _ => false
      -- Behind its middleware, if each call on the way is known.
      let scope := ((w.fn c.site.word 0) :: (w.frames.map (·.site.word))).zip w.frames |>.foldr (fun (f, k) outer => [Frame.call f k.args outer]) []
      let (behind, steps) := if router then (none, []) else inside.handlers scope given fs
      let (hs, more) : List String × List String := match behind with | some ms => ((ms.map Served.fn).eraseDups, (ms.flatMap Served.makers).eraseDups) | none => (here, [])
      let makers := if router then [] else if behind.isSome then more else (given.flatMap fun g => (D.rests w c.site.word 24 [] 0 g {}).makers).eraseDups
      (Web.serves (apart.vals P (made V)) { c with args := c.args.take 5 }).flatMap fun o => fs.map fun f => { op := o.map Web.name, who := f, at' := D.line c w, http := true, not := all.filter (!here.contains ·), makers, handlers := hs, steps, lasts := if o.isSome then [] else Web.lasts (made V) c }).eraseDups
  else if told c "serves one gRPC" then if unused.contains c.site.word then [] else
    let hs := (c.args[1]?.map P.words.vals).getD []
    let fs := hs.filterMap fun | .func f => some f.text | _ => none
    let vs := (c.args[0]?.map P.words.vals).getD []
    -- A place in a list that nobody fills has neither. With one of them something is served.
    let ops : List (Option String) := if vs.isEmpty then if hs.isEmpty then [] else [none] else (vs.map fun | .text s => grpcName s | _ => none).eraseDups
    ops.flatMap fun o => if o.isNone then [{ op := none, who := "", at', http := false }] else fs.map (fun f => { op := o, who := f, at', http := false })
  else if told c "serves gRPC by" then
    let given := (c.args[0]?.map P.words.others).getD []
    if given.isEmpty || strange given then [{ op := none, who := "", at', http := false }] else []
  else if told c "serves gRPC" then
    -- What runs around each operation of this server runs for this one too.
    let ops := grpcServes.flatMap fun r => ((c.args[1]?.map (r.rows V)).getD []).map fun (o, h) => (r, o, h.text)
    let around (r : Serves) := r.around.flatMap fun f => ((c.args[0]?.map P.words.vals).getD []).flatMap fun
      | .obj o _ => (P.words.vals (o.sub f)).flatMap fun | .func f => [f.text] | .inst t => P.units.flatMap fun u => u.impls.filterMap fun i => if i.type == t then some i.fn.text else none | _ => []
      | _ => []
    if ops.isEmpty then [{ op := none, who := "", at', http := false }] else ops.flatMap fun (r, o, h) => (h :: around r).map fun h => { op := grpcName o, who := h, at', http := false }
  else []

/-- The interceptors of servers of gRPC. Each operation goes on to its own handler by itself, as the row says. So one that only calls what it got leads nowhere else, if nobody but the
library calls it. The others keep a handler, and then it can be the one of each operation. -/
def Project.interceptors (P : Project) (D : Ways) : List (String × Bool) :=
  let I := P.inside D
  let kinds := ["› interceptor", "› interceptor of streams"]
  let fs := (P.calls.flatMap fun c => if c.site.unit != factUnit && !c.site.word.startsWith "‹" then [] else match c.callee with
    | .value q => if kinds.any (q.text.endsWith ·) then (P.words.others q).filterMap fun | .func f => if f.text.startsWith "‹" then none else some f.text | _ => none else []
    | _ => []).eraseDups
  fs.filterMap fun f => if (I.next f true).isEmpty then none else
    some (f, I.relays f && (D.callers.getD f []).all fun c => c.site.word.startsWith "‹" && match c.callee with | .value q => kinds.any (q.text.endsWith ·) | _ => false)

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

/-- What a route runs, without what is for another one. -/
def Project.runs (P : Project) : Told → List String :=
  let to' := group (·.1) P.ans.goes.toList
  fun t => if t.not.isEmpty then [t.who] else ((to'.getD t.who []).map (·.2.1)).filter fun f => f != "?" && !t.not.contains f

/-- Where each function, box and operation leads, and what is open there. What a helper sends for its callers is at `get(…)`, and only a question about `get` goes there. -/
def Project.links (P : Project) : HashMap String (List String) × HashMap String (List String) := Id.run do
  let D := P.ways
  let sent := P.sent D
  let served := P.served D
  let run := P.runs
  let mut next : HashMap String (List String) := ∅
  let mut holes : HashMap String (List String) := ∅
  for (x, y, w) in P.ans.goes do
    if y == "?" then holes := holes.insert x (w :: holes.getD x []) else next := next.insert x (y :: next.getD x [])
  let atParameter := sent.flatMap fun t => t.through.map fun f => { t with who := f ++ "(…)", through := [] }
  for f in sent ++ atParameter do
    match f.op with
    | some o =>
      next := next.insert f.who (o :: next.getD f.who [])
      if !next.contains o then
        let to := (routesFor o (served.filter (·.http == f.http))).1.flatMap run
        next := next.insert o to
        for s in (served.filter fun s => s.http == f.http && s.op.isNone).take 1 do holes := holes.insert o (s.reason false :: holes.getD o [])
    | none => holes := holes.insert f.who (f.reason true :: holes.getD f.who [])
  for s in served do if let some o := s.op then
    next := next.insert o (run s ++ next.getD o [])
  return (next, holes)

/-! ### What the bridge asks for besides -/

/-- A function of Lean that has some of its arguments, `f#2`. Code has one only where it makes one. -/
def isPartial (f : String) : Bool := match f.splitOn "#" with
  | _ :: r@(_ :: _) => let k := r.getLastD ""; k != "" && k.all Char.isDigit
  | _ => false
#guard isPartial "a.f#0" && isPartial "f#12" && !isPartial "C.#x" && !isPartial "f" && !isPartial "f#"

/-- The names that a function of Lean can be made from by the compiler, the longest first: `a.f._boxed#0` is `a.f._boxed` with no argument yet, and that is `a.f`. -/
def madeFrom (t : String) : List String :=
  let whole := if isPartial t then "#".intercalate (t.splitOn "#").dropLast else t
  let rec go : List String → List String
    | [] | [_] => []
    | p :: rest => if p.startsWith "_" then ".".intercalate rest.reverse :: go rest else []
  (if whole == t then [] else [whole]) ++ go (whole.splitOn ".").reverse
#guard madeFrom "a.f._boxed#0" == ["a.f._boxed", "a.f"] && madeFrom "a.f._lam_0._boxed" == ["a.f._lam_0", "a.f"] && madeFrom "f#1" == ["f"] && madeFrom "a.b" == [] && madeFrom "_x" == []

/-- A function that nobody can name: what a row made, and a method that a struct only has by its field, if nothing calls it. So code outside does not call it either. -/
def nobodys (called : HashSet String) (f : String) : Bool := f.startsWith "‹" || (f.endsWith " (by its field)" || isPartial f) && !called.contains f
/-- What something else leads to. Made once: a function that gives a function makes it again at each call. -/
def called (X : Only.Ans) : HashSet String := X.goes.fold (init := ∅) fun m (a, b, _) => if a == b then m else m.insert b

/-- What makes a text of a value asks it for `toString`, and gRPC runs the interceptors of a connection or a server. If code outside gives the value, that is its own code,
and nobody means it who reads `fetch(url)` or `client.Buy(ctx, order)`. These are the reasons for an open place that say only that. -/
def textAsks (us : List Unit) : HashSet String :=
  let quiet (p : Name) : Bool := p.text.endsWith "› as text" || p.text.endsWith "› interceptor" || p.text.endsWith "› interceptor of streams" || p.text.endsWith "› stats"
  -- What a server runs for a description, and if the description is not known, `served` says it.
  let told (p : Name) : Bool := p.text.startsWith "‹" && ["› Methods ", "› Streams ", "› intercept "].any fun s => (p.text.splitOn s).length > 1
  let (asks, others) := (us.flatMap (·.steps)).foldl (init := ((∅ : HashSet String), (∅ : HashSet String))) fun (asks, others) s => match s with
    | .call c => (match c.callee with
      | .value p => if quiet p then (asks.insert c.site.text, others) else if told p then (asks, others) else (asks, others.insert c.site.text)
      | .method _ f => if f.text.startsWith "(google.golang.org/grpc." then (asks, others) else (asks, others.insert c.site.text)
      | .known _ => (asks, others))
    | _ => (asks, others)
  .ofList ((asks.toList.filter (!others.contains ·)).map (· ++ " calls a function that the library gives"))

/-! ### The rows as a whole -/

/-- One row for one name: of two the second would say nothing. -/
def twice (rs : List Row) : List String := (rs.foldl (fun (seen, out) r => if seen.contains r.callee then (seen, r.callee :: out) else (seen.insert r.callee, out)) ((∅ : HashSet String), ([] : List String))).2

end Ir.Rows
