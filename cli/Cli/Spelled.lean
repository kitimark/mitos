module

public import Cli.Homes
public import Cli.Names
meta import Cli.Homes

public section

/-!
# The other ways to write a name

A name of the readers has one form. People and agents also type what their language, their editor or a stack trace shows. No rule here
hides anything: what a question can mean is listed, and if that is more than one thing, `mitos` asks which. The forms in `Wired.others` count only if nothing has
the name as it is typed, so they never change what a name means that already means something.
-/

namespace Cli
open Mitos Route

/-- An operation as code writes a method: `shop.Orders.Get` for `shop.Orders/Get`. No other name changes. -/
def dotted (n : Name) : Name := match n.splitOn "/" with
  | [service, method] => service ++ "." ++ method
  | _ => n

#guard dotted "shop.v1.Orders/Get" == "shop.v1.Orders.Get" && dotted "web/src/orders.get" == "web/src/orders.get"

/-- Whether answers list this kind of thing first, as `mitos.toml` says. An operation is one. -/
def Config.shows (c : Config) (point : String) : Bool := c.points.any fun p => p.main && p.name == point

/-- Whether a question with a dot can mean this operation. -/
def Wired.fitsDotted (w : Wired) (asked : String) (s : State) : Bool :=
  let (kind, name) := w.part asked
  w.config.shows s.point && kind.all (· == s.point) && names name (dotted s.name)

/-- What a question means: all that fits (`Wired.find`), and for a name without a `*` also each operation that fits with a dot. A listed name that is
the asked one letter by letter wins, as before. -/
def Wired.look (w : Wired) (asked : String) : List State :=
  let found := w.find asked
  if asked.contains '*' || w.spots.any (fun x => x.2 == (w.part asked).2 && w.fits asked ⟨x.1, x.2⟩) then found else
    found ++ (w.spots.map fun (p, n) => (⟨p, n⟩ : State)).filter fun s => w.fitsDotted asked s && !w.fits asked s

/-- What fits too, of a kind that nothing found has. `two` is a whole name in Lean and wins there, and the end of `tool.two` in Go. If nobody said which
language is meant, that is no reason to take the first one. -/
def Wired.hidden (w : Wired) (asked : String) : List State :=
  if asked.contains '*' then [] else
    (w.spots.map fun (p, n) => (⟨p, n⟩ : State)).filter fun s => w.fits asked s && !(w.look asked).any (·.point == s.point)

/-! ### Forms that count only if nothing else fits -/

/-- A name without what only its language needs: `(*T).M`, `Map[K].Get`, `T.M()`, `T.prototype.m` and `./a`. -/
def tidy (asked : String) : String :=
  -- Lean says so that a name stands in no namespace.
  let asked := ((asked.dropPrefix? "_root_.").map (·.copy)).getD asked
  let a := ((asked.dropPrefix? "./").map (·.copy)).getD asked
  let a := ((a.dropPrefix? "/").map (·.copy)).getD a
  -- What is called stands before its arguments. In `(*T).M` nothing stands before the bracket but a dot.
  let a := if a.endsWith ")" then
      let front := "(".intercalate (a.splitOn "(").dropLast
      if front == "" || front.endsWith "." || front.endsWith "/" then a else front
    else a
  let a := "".intercalate ((a.splitOn "[").zipIdx.map fun (x, i) => if i == 0 then x else "]".intercalate ((x.splitOn "]").drop 1))
  (((a.replace "(*" "").replace "(" "").replace ")" "").replace ".prototype." "."

#guard ["(*Server).Get", "Server.Get()", "Server.Get(ctx, id)", "(Server).Get", "Server[K, V].Get", "./Server.Get", "Server.prototype.Get"].all (tidy · == "Server.Get")
#guard tidy "app.(*Server).Get" == "app.Server.Get" && tidy "_root_.A.b" == "A.b" && tidy "/shop.Orders/Get" == "shop.Orders/Get" && tidy "app.run" == "app.run"

/-- `#` and `::` in place of the dot between a type and its method. -/
def withDots (a : String) : String := (a.replace "::" ".").replace "#" "."

/-- Each way to read a text as a file and a name in it: `a.ts:f`, `a.ts#f`, `a.ts::f` and `a.ts/f`. -/
def cuts (a : String) : List (String × String) :=
  [":", "#", "/"].flatMap fun sep =>
    let ps := a.splitOn sep
    (List.range (ps.length - 1)).filterMap fun k =>
      let name := (((sep.intercalate (ps.drop (k + 1))).dropPrefix? ":").map (·.copy)).getD (sep.intercalate (ps.drop (k + 1)))
      if name == "" then none else some (sep.intercalate (ps.take (k + 1)), withDots name)

#guard ["a.ts:A.f", "a.ts#A.f", "a.ts::A.f", "a.ts/A.f", "a.ts:A#f"].all fun a => (cuts a).contains ("a.ts", "A.f")

/-- The files of the repository that a path can mean, whole or its end. -/
def filesNamed (files : List String) (path : String) : List String :=
  if files.contains path then [path] else files.filter (·.endsWith ("/" ++ path))

/-- A name with the whole import path of Go, in the form of the readers. `mods` has the path and the folder of each module. -/
def fromImport (mods : List (String × String)) (a : String) : Option String :=
  let fits := mods.filter fun (m, _) => m != "" && (a.startsWith (m ++ "/") || a.startsWith (m ++ "."))
  -- The package at the root of `x.dev/raft/v3` is `raft` in the code, and `v3` here.
  let atRoot := mods.findSome? fun (m, dir) => match dir, (m.splitOn "/").reverse with
    | "", v :: p :: _ => if v.startsWith "v" && v.length > 1 && (v.drop 1).all Char.isDigit then (a.dropPrefix? (p ++ ".")).map fun rest => s!"{v}.{rest}" else none
    | _, _ => none
  (·.or atRoot) <| (fits.mergeSort fun x y => x.1.length ≥ y.1.length).head?.map fun (m, dir) =>
    let rest := (a.drop m.length).copy
    if dir != "" then dir ++ rest else if rest.startsWith "/" then (rest.drop 1).copy else (m.splitOn "/").getLastD "" ++ rest

#guard let mods := [("x.dev/shop", ""), ("x.dev/shop/api", "api/go")]
  fromImport mods "x.dev/shop/app.Server.Get" == some "app.Server.Get" && fromImport mods "x.dev/shop.Run" == some "shop.Run" &&
    fromImport mods "x.dev/shop/api/v1.Get" == some "api/go/v1.Get" && fromImport mods "x.dev/shopping.Get" == none
#guard fromImport [("x.dev/raft/v3", "")] "raft.step" == some "v3.step" && fromImport [("x.dev/raft", "")] "raft.step" == none

/-- An operation of HTTP as people write it: `/rules/:id`, `get /rules/{id}/` and `GET /files/{path...}`. Without a method it is one for each. -/
def requestOf (asked : String) : Option (Option String × String) :=
  let read (m : Option String) (path : String) := if !path.startsWith "/" then none else
    let path := (((path.splitOn "?").headD "").splitOn "#").headD ""
    let parts := ((path.splitOn "/").drop 1).map fun p => if p == "{prefix}" then p else if p.startsWith "{" && (p.endsWith "...}" || p == "{**}") then "{**}"
      else if p.startsWith ":" && p != ":" || p.startsWith "{" && p.endsWith "}" then "{}" else p
    some (m, "/" ++ "/".intercalate parts)
  match asked.splitOn " " with
  | [path] => read none path
  | [m, path] => read (some m.toUpper) path
  | _ => none

#guard ["/rules/:id", "/rules/{id}", "/rules/{}", "/rules/:id?a=1"].all (requestOf · == some (none, "/rules/{}")) && requestOf "get /f/{path...}" == some (some "GET", "/f/{**}")
#guard requestOf "/a/" == some (none, "/a/") && requestOf "/" == some (none, "/") && requestOf "a/b" == none && requestOf "Server Get" == none

/-- The operations of HTTP that a text can mean: the same path, or else each route that takes a request with this one. If one is the narrowest of them (`Route.clear_narrowest`), it is
meant, and the others are the second list. -/
def Wired.requests (w : Wired) (asked : String) : List State × List State :=
  match requestOf asked with
  | none => ([], [])
  | some (m, path) =>
    let all := (w.spots.filter fun (p, n) => w.config.shows p && isHttp n).map fun (p, n) => (⟨p, n⟩ : State)
    let own (s : State) := m.getD ((s.name.splitOn " ").headD "")
    let same := all.filter fun s => s.name == s!"{own s} {path}"
    -- A `/` at the end is easily typed or left out.
    let bare (n : String) := if n.endsWith "/" && !n.endsWith " /" then (n.dropEnd 1).copy else n
    let near := all.filter fun s => bare s.name == bare s!"{own s} {path}"
    if !same.isEmpty then (same, []) else if !near.isEmpty then (near, []) else
      let is (s : State) (ok : Route.Op → Route.Op → Bool) : Bool := match Route.Op.of? s!"{own s} {path}", Route.Op.of? s.name with
        | some a, some b => ok a b
        | _, _ => false
      let hits := all.filter (is · fun a b => a.meets b == .surely)
      let routes := hits.filterMap (Route.Op.of? ·.name)
      let first := hits.filter (is · fun a b => a.clear b routes)
      if first.isEmpty then (hits, []) else (first, hits.filter (!first.contains ·))

/-- The line about a path that several routes take, if the answer is about one of these names. -/
def Wired.wider (w : Wired) (asked : String) (names : List String) : Option String :=
  match (if (w.look asked).isEmpty then w.requests asked else ([], [])) with
  | ([s], o :: os) => if names.contains s.name then
      some s!"{asked} comes to {s.name}, the narrowest route. {o.name}{if os.isEmpty then "" else s!" and {os.length} more"} can take it too, if a server asks its routes in turn." else none
  | _ => none

/-- The first list with something in it. -/
def firstOf {α : Type} (ls : List (List α)) : List α := (ls.find? (!·.isEmpty)).getD []

/-- What a name means that nothing has as it is typed: the first of these readings that fits something. -/
def Wired.others (w : Wired) (homes : Homes) (mods : List (String × String)) (asked : String) : List State :=
  let a := tidy asked
  let sent := (w.requests asked).1
  if !sent.isEmpty then sent else if a.contains '*' then [] else
    let look (n : Option String) : List State := (n.map w.look).getD []
    -- The file comes first: another file can have the whole name, and this one a private `a.b` that is shown with its module.
    let inFile := unique <| (cuts a).flatMap fun (path, name) =>
      let fits := (w.spots.map fun (p, n) => (⟨p, n⟩ : State)).filter (w.fits name)
      (filesNamed w.files path).flatMap fun f =>
        let here := fits.filter fun s => !homes.unknown s.name && homes.inArea { at_ := f, isFile := true } s.name
        firstOf [here.filter (·.name == (w.part name).2), here]
    let slash := let ps := (withDots a).splitOn "/"; "/".intercalate (ps.dropLast.dropLast ++ [".".intercalate (ps.drop (ps.length - 2))])
    firstOf [inFile, look (some a), look (fromImport mods a), look (some (withDots a)), look (some ((withDots a).replace ":" ".")), look (some slash)]

/-- Listed names with the same last part, also with other capital letters. -/
def Wired.near (w : Wired) (asked : String) : List State :=
  let last := (lastPart ((withDots (tidy asked)).replace ":" ".")).toLower
  if last == "" then [] else (w.spots.filter fun (_, n) => (lastPart n).toLower == last).map fun (p, n) => ⟨p, n⟩

end Cli
