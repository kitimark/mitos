module

public import Ir.Rows.Basic
public import Ir.Rows.Http
public import Ir.Group
public import Ir.Text
public import Ir.Only
meta import Ir.Basic
meta import Ir.Rows.Basic
meta import Ir.Only
meta import Ir.Rows.Http
meta import Cli.Route

public section

/-!
# What the rows tell of a protocol

A row tells a fact by a call of a function that has the name of the fact: `sends HTTP`. So no name of a library is here, and a new client or
router is only a row. This file says what the arguments of each fact mean, and gives its operations by the values that a solver found.

For HTTP a name can need more than one place: the method, the address, its base, and for a server the routers above. `none` is an operation that is not known.
-/

namespace Ir.Rows
open Cli.Route

/-- The packages of gRPC and Connect. -/
def grpcPackages : List String := ["google.golang.org/grpc", "connectrpc.com/connect", "connectrpc.com/connect/v2"]

/-- `serves gRPC` serves each row of a table: argument 1 is the description of a service, as the generated code for Go has it. -/
structure Serves where
  list : String
  op : String
  handler : String
  /-- Parts of the server, argument 0, with what runs around each operation. Rows fill them. -/
  around : List String
def grpcServes : List Serves :=
  [("Methods", "MethodDesc.MethodName", "MethodDesc.Handler", " unary"), ("Streams", "StreamDesc.StreamName", "StreamDesc.Handler", " stream")].map fun (list, op, h, around) =>
    { list := s!".google.golang.org/grpc.ServiceDesc.{list}", op := s!"google.golang.org/grpc.{op}", handler := s!"google.golang.org/grpc.{h}", around := [around, " stats"] }
def serviceName : String := ".google.golang.org/grpc.ServiceDesc.ServiceName"

/-- The operations of such a description, each with its handler. -/
def Serves.rows (r : Serves) (V : Name → List Val) (table : Name) : List (String × Name) :=
  let objs (p : Name) := (V p).filterMap fun | .obj o n => some (o, n) | _ => none
  let texts (p : Name) := (V p).filterMap fun | .text s => some s | _ => none
  let funcs (p : Name) := (V p).filterMap fun | .func f => some f | _ => none
  (objs table).flatMap fun (o, _) => (texts (o.sub serviceName)).flatMap fun s => (objs (o.sub r.list)).flatMap fun (l, k) =>
    (List.range k).flatMap fun i => (texts (l.sub (elem i r.op))).flatMap fun m => (funcs (l.sub (elem i r.handler))).map fun h => (s!"/{s}/{m}", h)

/-- `/shop.Orders/Get`, also behind an address. -/
def grpcName (s : String) : Option String :=
  let s := match s.dropPrefix? dotted with
    | some r => match (r.copy.splitOn ".").reverse with | m :: rest => ".".intercalate rest.reverse ++ "/" ++ m | [] => ""
    | none => s
  match (s.splitOn "/").reverse with
  | m :: svc :: rest => if s.startsWith "/" && rest.length > 1 then none else if m != "" && svc != "" then some s!"{svc}/{m}" else none
  | _ => none

namespace Web
open Ir.Rows.Http

/-- Stands between two paths that are put together with one `/`. -/
def glue : Char := '\u0004'
def glued (k : Known) : Known := Id.run do
  let mut out : Known := []                -- from the end to the start
  let mut after := false                   -- behind the sign: no `/` more
  for c in k do
    if c == some glue then
      while out.head? == some (some '/') do out := out.drop 1
      out := some '/' :: out; after := true
    else if after && c == some '/' then pure ()
    else out := c :: out; after := false
  return out.reverse

/-- `base \u0005 address`: the address as a page or a request at the base means it. -/
def onBase : Char := '\u0005'
def resolved (k : Known) : Option Known :=
  let base := k.takeWhile (· != some onBase)
  match k.dropWhile (· != some onBase) with
  | [] => some k
  | _ :: url =>
    if (afterHost url).isSome then resolved' url else
    let host := match afterHost base with | some p => base.take (base.length - p.length) | none => []
    let folder := base.drop host.length
    match url with
    | some '/' :: _ => resolved' (host ++ url)
    | none :: _ => none
    -- Only another query, or nothing: the path stays.
    | [] | some '?' :: _ | some '#' :: _ => resolved' (base.takeWhile (fun | some c => !stop c | none => true) ++ url)
    | _ => resolved' (host ++ (folder.reverse.dropWhile (· != some '/')).reverse ++ url)
where resolved' (k : Known) : Option Known := if k.contains (some onBase) then none else some k
/-- What is known of the texts at a place. `none`: nothing. -/
def texts (vals : List Val) : List (Option Known) := vals.filterMap fun
  | .text s => some (some (known [s]))
  | .mix ps => some (some (known ps))
  | .any => some none
  | _ => none
def whole (k : Known) : Option String := if k.all (·.isSome) then some (String.ofList (k.filterMap id)) else none

/-! ### The path of a route, as a router writes it -/

def parts (s : String) : List String := Id.run do
  let mut out := []; let mut now := ""; let mut deep := 0
  for c in s.toList do
    if c == '/' && deep == 0 then out := now :: out; now := ""
    else
      if c == '{' then deep := deep + 1
      if c == '}' then deep := deep - 1
      now := now.push c
  return (now :: out).reverse

/-- One part of a pattern. `many`: this and all behind it. -/
inductive Bit where | text (s : String) | any | many | maybe
def bit (dialect p : String) : Bit :=
  let has (s : String) := (p.splitOn s).length > 1
  match dialect with
  | "go" => if p == "{$}" then .text "" else if p.startsWith "{" then if p.endsWith "...}" then .many else .any else .text (decode p.toList)
  | "brace" => -- chi and gorilla: a pattern such as `.*` can take a `/`
    if p.startsWith "*" || has "{" && (has ".*" || has ".+") then .many else if has "{" then .any else .text p
  | "hono" => if has "{" && (has ".*" || has ".+") then .many else if p == "*" then .any else if p.startsWith ":" then if p.endsWith "?" then .maybe else .any else .text p
  | "gateway" => if has "**" then .many else if has "{" || p == "*" then .any else .text p
  | _ => if has "*" then .many else if has ":" then if p.endsWith "?" then .maybe else .any else .text p

/-- Each path that a pattern stands for. In Go a pattern that ends in `/` takes all below. -/
def paths (dialect : String) : List String → List Path
  | [] => [.done]
  | [""] => if dialect == "go" then [.many] else [.part (.text "") .done]
  -- In Hono this takes `/a` too, and a `*` with something behind it is one part.
  | ["*"] => if dialect == "hono" then [.many, .done] else match bit dialect "*" with | .any => [.part .any .done] | _ => [.many]
  | p :: ps =>
    let rest := paths dialect ps
    match bit dialect p with
    | .text "" => if ps.isEmpty then [.part (.text "") .done] else rest
    | .text s => rest.map (.part (.text s))
    | .any => rest.map (.part .any)
    | .maybe => rest ++ rest.map (.part .any)
    | .many => [.many]

/-- The method, the host and the path of `GET example.com/a`. The router of Go has all in one text, and chi the method. -/
def apart (dialect s : String) : Option String × String :=
  let (m, p) := if dialect == "go" || dialect == "brace" && (s.splitOn " ").head!.all Char.isUpper then match (s.replace "\t" " ").splitOn " " with | m :: p :: _ => (some m, p) | _ => (none, s) else (none, s)
  (m, if p.startsWith "/" || p == "" then p else match p.splitOn "/" with | _ :: r@(_ :: _) => if dialect == "go" then "/" ++ "/".intercalate r else "/" ++ p | _ => "/" ++ p)

/-! ### Operations by the values -/

abbrev Vals := Name → List Val
def objs (V : Vals) (p : Name) : List Name := (V p).filterMap fun | .obj o _ => some o | _ => none

/-- More places than this are as good as not known: the values do not say which request came by which way. -/
def placesAtMost : Nat := 6
/-- On both sides of a pattern in such a place. What comes by this way is taken by the pattern, which begins where it stands. -/
def within : String := "\u0005"
/-- The place without these patterns, and each of them with its path from the root. -/
def limits (place : String) : String × List String := Id.run do
  let mut (out, found, inside) := ("", [], false)
  for x in place.splitOn within do
    if inside then found := (out ++ "\u0004" ++ (apart "go" x).2) :: found else out := out ++ x
    inside := !inside
  return (if found.isEmpty then out else (out.dropEndWhile (· == '\u0004')).copy, found)
#guard limits "/a\u0004\u0005GET /in/\u0005" == ("/a", ["/a\u0004\u0004/in/"]) && limits "/a" == ("/a", [])

/-- A place: whether something that is not known is in front, and the path. -/
abbrev Place := Bool × Option String
/-- So many routers are looked at for one route. A service with many servers in one program has far more ways than that, and then the place is not known. -/
def routersAtMost : Nat := 400
/-- What is known of the routers that were looked at, and how many may still be. -/
structure Looked where
  known : Std.HashMap (Name × Bool) (List Place) := ∅
  left : Nat := routersAtMost

/-- Where a router stands: its path, and whether something that is not known is in front. `none`: the path is not known. ` up` is what it was put into, and ` via` a request
that somebody handed to it. Routers can stand in a ring, and then the way round says nothing new. A router of chi sees only what is behind the place where it is mounted
(` relative`), and any other handler there sees the whole path. `short`: this is about a request for such a one.

Many ways can lead through one router, so what was found of it is kept. The second part says if that holds for each way to it: in a ring it is only for this one. -/
def placesFrom (V : Vals) : Nat → List Name → Bool → Name → StateM Looked (List Place × Bool)
  | 0, _, _, _ => return ([(true, some "")], false)
  | n + 1, on, short, r => do
    if r == Ir.Only.outside then return ([(true, some "")], true)
    let short := short || !(V (r.sub " relative")).isEmpty
    if let some ps := (← get).known[(r, short)]? then return (ps, true)
    if (← get).left == 0 then return ([(true, some "")], false)
    modify fun s => { s with left := s.left - 1 }
    let at' := ((texts (V (r.sub " at") ++ if short then V (r.sub " mounted") else [])).map fun k => k.bind whole).eraseDups
    -- At the root, if somebody says so. What is no text there says only that requests come.
    -- Nor does it say anything if the way it came is known.
    let known := !(V (r.sub " up") ++ V (r.sub " via")).isEmpty
    let roots := ((V (r.sub " root")).filterMap fun | .text s => some (s != "") | _ => if known then none else some true).eraseDups
    let few (ps : List Place) := let ps := ps.eraseDups; if ps.length > placesAtMost then [(true, some "")] else ps
    let ups (part : String) := (objs V (r.sub part)).eraseDups.filter (· != r)
    let from' (us : List Name) : StateM Looked (List Place × Bool) := do
      let mut (out, sure) := (([] : List Place), !us.any on.contains)
      for u in us do
        if on.contains u then continue
        let (ps, s) ← placesFrom V n (r :: on) (short && r.text.endsWith " request") u
        (out, sure) := ((out ++ ps).eraseDups, sure && s)
        if out.length > placesAtMost then return ([(true, some "")], sure)
      return (out, sure)
    let behind (ps : List Place) (qs : List (Option String)) : List Place := ps.flatMap fun (open', p) =>
      (if qs.isEmpty then [some ""] else qs).map fun q => (open', do if (← q) == "" then return (← p) else return (← p) ++ "\u0004" ++ (← q))
    -- A router of Go sees the whole path, but only what the pattern takes that it was put at. Two patterns say nothing here, since each way has its own.
    let limit := match ((texts (V (r.sub " within"))).map fun k => k.bind whole).eraseDups with | [some p] => within ++ p ++ within | _ => ""
    let (up, s₁) ← from' (ups " up")
    let (via, s₂) ← from' (ups " via")
    -- What it was put into says its place, also if requests come by too many other ways.
    let all := (few (behind (roots.map (·, some "")) at' ++ behind up ((if at'.isEmpty then [some ""] else at').map (·.map (limit ++ ·)))) ++ via).eraseDups
    let all := if all.isEmpty && (ups " up" ++ ups " via").isEmpty then behind [((V (r.sub " alone")).isEmpty, some "")] at' else all
    if s₁ && s₂ then modify fun s => { s with known := s.known.insert (r, short) all }
    return (all, s₁ && s₂)

/-- The places of these routers. -/
def places (V : Vals) (rs : List Name) : List Place := ((rs.mapM fun r => return (← placesFrom V 12 [] false r).1).run' {}).run.flatten

def prefixed (o : Op) (front : Bool) : Option Op := if front && o.path.texts.isEmpty then none else some { o with prefixed := front }

/-- What a request for this path and method comes to, by one call of `serves HTTP`. -/
def serves (V : Vals) (c : Call) : List (Option Op) :=
  match c.args with
  | [dialect, method, path, _, router] => Id.run do
    let some (Val.text d) := (V dialect)[0]? | return [none]
    -- Express runs middleware at its path and below.
    let (d, more) := if d == "below" then ("hono", "/*") else (d, "")
    let ms : List (Option (Option String)) := match texts (V method) with | [] => [some none] | ms => ms.map fun (k : Option Known) => (k.bind whole).map fun m => if m == "*" then none else some m.toUpper
    let ps := match texts (V path) with | [] => if d == "gateway" then [none] else [some "/*"] | ps => ps.map fun (k : Option Known) => (k.bind whole).map (· ++ more)
    let at' := match objs V router with | [] => [(true, some "")] | rs => match (places V rs).eraseDups with | [] => [(true, some "")] | ps => ps
    return (ms.flatMap fun m => ps.flatMap fun p => at'.flatMap fun (front, pre) => match m, p, pre with
      | some m, some p, some pre =>
        let (pre, limited) := limits pre
        let taken := limited.map fun l => paths "go" ((parts (String.ofList ((glued (known [l])).filterMap id))).drop 1)
        let (own, p) := apart d p
        -- Hono takes the place itself for `/` below it.
        let p := if d == "hono" && p == "/" && pre.any (· != '/') then "" else p
        let whole := String.ofList ((glued (known [if p == "" && pre != "" then pre else pre ++ "\u0004" ++ p])).filterMap id)
        -- chi puts a router at `/users` and at `/users/`.
        let bare := if d == "brace" && p == "/" && pre != "" then paths d ((parts (whole.dropEnd 1).copy).drop 1) else []
        (paths d ((parts whole).drop 1) ++ bare).filter (fun q => !(d == "hono" && (whole == "/*" || whole == "*") && q == .done) && taken.all (·.any (·.meets q))) |>.map fun q => prefixed { method := m <|> own, path := q } front
      | _, _, _ => [none]).eraseDups
  | _ => [none]

/-- The last parts that the path of this route can have, if each one is known, as in `"/" + name + "/late"`. Nothing: not known. What stands in front of the router changes only what is before it. -/
def lasts (V : Vals) (c : Call) : List String :=
  match c.args with
  | dialect :: _ :: path :: _ =>
    let ks := texts (V path)
    let plain (x : Char) := x.isAlphanum || x == '-' || x == '_'
    let ends := ks.map fun (k : Option Known) => k.bind fun k =>
      let (last, rest) := k.reverse.span (· != some '/')
      if rest.isEmpty || last.isEmpty || !last.all (·.any plain) then none else some (String.ofList (last.reverse.filterMap id))
    if (V dialect).contains (.text "below") || ends.isEmpty || ends.any (·.isNone) then [] else (ends.filterMap id).eraseDups
  | _ => []

/-- The name of a part that an object surely has. A reader writes it for each part of an object that is written out. -/
def has : String := " has"
/-- The methods of a request. Without one it is GET. An object of options that only perhaps has one gives both. -/
def methods (V : Vals) (method options : Name) : List (Option String) :=
  let lacks := options.text != "" && (V options).any fun | .obj o _ => !(V (o.sub has)).contains (.text "method") | .any | .text _ | .mix _ => true | _ => false   -- a text is an address, as in `axios(url)`
  let ms := (texts (V method)).map fun k => (k.bind whole).map String.toUpper
  if ms.isEmpty || lacks then some "GET" :: ms else ms
/-- An address behind each base. -/
def based (V : Vals) (base : Name) (k : Known) : List (Option Known) :=
  let bases := texts (V base)
  if bases.isEmpty || (afterHost k).isSome || k.head? == some none then [some (if k.contains (some glue) then glued k else k)] else bases.map fun b => b.map fun b => glued (b ++ some glue :: k)
/-- What one call of `sends HTTP` asks for. -/
def sends (V : Vals) (c : Call) : List (Option Op) :=
  match c.args with
  | [method, url, base, options] =>
    let urls := texts (V url)
    ((methods V method options).flatMap fun m => (if urls.isEmpty then [none] else urls).flatMap fun k => match m, k with
      | some m, some k => (based V base k).map fun k => (k.bind resolved).bind (client m)
      | _, _ => [none]).eraseDups
  | _ => [none]

/-- The name of an operation. A `/` in a part was written as `%2F`. -/
def name (o : Op) : String :=
  let rec go : Path → List String | .done => [] | .many => ["{**}"] | .part (.text s) p => s.replace "/" "%2F" :: go p | .part .any p => "{}" :: go p
  s!"{o.method.getD "*"} /{"/".intercalate ((if o.prefixed then ["{prefix}"] else []) ++ go o.path)}"

private def V (rows : List (String × List Val)) : Vals := fun n => (rows.lookup n.text).getD []
private def n (s : String) : Name := ⟨"", "", s⟩
private def call (as : List String) : Call := ⟨n "", .known (n ""), as.map n, []⟩
private def server (d : String) (m p : List Val) (more : List (String × List Val) := [("r root", [.text ""])]) : List String :=
  (serves (V ([("d", [.text d]), ("m", m), ("p", p), ("r", [.obj (n "r") 0])] ++ more)) (call ["d", "m", "p", "h", "r"])).map fun o => (o.map name).getD "?"
private def asks (m u b o : List Val) (more : List (String × List Val) := []) : List String :=
  (sends (V ([("m", m), ("u", u), ("b", b), ("o", o)] ++ more)) (call ["m", "u", "b", "o"])).map fun o => (o.map name).getD "?"

#guard (lasts (V [("p", [.mix ["/", "/late"]])]) (call ["d", "m", "p"])) == ["late"] && (lasts (V [("p", [.mix ["/", "/late"], .mix ["/a", ""]])]) (call ["d", "m", "p"])).isEmpty && (lasts (V [("p", [.text "/a/{id}"])]) (call ["d", "m", "p"])).isEmpty
#guard server "go" [] [.text "GET /rules/{id}"] == ["GET /rules/{}"] && server "go" [] [.text "/static/"] == ["* /static/{**}"] && server "go" [] [.text "POST example.com/a/{$}"] == ["POST /a/"]
#guard server "go" [] [.mix ["GET ", "/rules"]] == ["?"] && server "go" [] [.text "/"] == ["* /{**}"] && server "go" [] [.text "GET /a"] [] == ["GET /{prefix}/a"]
#guard server "brace" [.text "GET"] [.text "/u/{id:[0-9]+}/x"] == ["GET /u/{}/x"] && server "brace" [.text "GET"] [.text "/f/*"] == ["GET /f/{**}"]
#guard server "colon" [.text "get"] [.text "/u/:id"] [("r at", [.text "/api/"]), ("r up", [.obj (n "s") 0]), ("s root", [.text ""])] == ["GET /api/u/{}"]
#guard server "hono" [.text "GET"] [.text "/"] [("r at", [.text "/u"]), ("r root", [.text ""])] == ["GET /u"] && server "hono" [] [.text "/"] == ["* /"] && server "hono" [] [.text "a/*/:b{.+}"] == ["* /a/{}/{**}"]
#guard server "hono" [] [.text "/a/*"] == ["* /a/{**}", "* /a"] && server "hono" [] [.text "*"] == ["* /{**}"] && server "hono" [] [.text "/a/:b{[0-9]+}/:c?"] == ["* /a/{}", "* /a/{}/{}"]
#guard server "colon" [.text "GET"] [.text "/u/:id?"] == ["GET /u", "GET /u/{}"]
#guard asks [] [.text "/a/b?x=1"] [] [] == ["GET /a/b"] && asks [.text "post"] [.mix ["/u/", ""]] [] [] == ["POST /u/{}"] && asks [] [.any] [] [] == ["?"]
#guard asks [] [.text "/users"] [.text "/api"] [] == ["GET /api/users"] && asks [] [.text "users"] [.text "https://x.y/api/"] [] == ["GET /{prefix}/api/users"] && asks [] [.mix ["", "/users"]] [] [] == ["GET /{prefix}/users"]
#guard asks [.text "PUT"] [.text "/a"] [] [.obj (n "o") 0] == ["GET /a", "PUT /a"] && asks [.text "PUT"] [.text "/a"] [] [.obj (n "o") 0] [("o has", [.text "method"])] == ["PUT /a"]
#guard asks [] [.text "http://h.x/a/\u0005b"] [] [] == ["GET /{prefix}/a/b"] && asks [] [.text "http://h.x/a/\u0005/b"] [] [] == ["GET /{prefix}/b"]
#guard asks [] [.text "http://h.x/a/b?c\u0005?d"] [] [] == ["GET /{prefix}/a/b"]
#guard grpcName "https://h/shop.Orders/Get" == some "shop.Orders/Get" && grpcName "rpc shop.v1.Orders.Get" == some "shop.v1.Orders/Get" && grpcName "shop.v1.Orders.Get" == none && grpcName "/f./shop.Orders/Get" == none

end Web
end Ir.Rows
