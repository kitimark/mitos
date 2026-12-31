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
open Mitos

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
#guard tidy "app.(*Server).Get" == "app.Server.Get" && tidy "/shop.Orders/Get" == "shop.Orders/Get" && tidy "app.run" == "app.run"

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
  (fits.mergeSort fun x y => x.1.length ≥ y.1.length).head?.map fun (m, dir) =>
    let rest := (a.drop m.length).copy
    if dir != "" then dir ++ rest else if rest.startsWith "/" then (rest.drop 1).copy else (m.splitOn "/").getLastD "" ++ rest

#guard let mods := [("x.dev/shop", ""), ("x.dev/shop/api", "api/go")]
  fromImport mods "x.dev/shop/app.Server.Get" == some "app.Server.Get" && fromImport mods "x.dev/shop.Run" == some "shop.Run" &&
    fromImport mods "x.dev/shop/api/v1.Get" == some "api/go/v1.Get" && fromImport mods "x.dev/shopping.Get" == none

/-- The first list with something in it. -/
def firstOf {α : Type} (ls : List (List α)) : List α := (ls.find? (!·.isEmpty)).getD []

/-- What a name means that nothing has as it is typed: the first of these readings that fits something. -/
def Wired.others (w : Wired) (homes : Homes) (mods : List (String × String)) (asked : String) : List State :=
  let a := tidy asked
  if a.contains '*' then [] else
    let look (n : Option String) : List State := (n.map w.look).getD []
    let inFile := unique <| (cuts a).flatMap fun (path, name) => (filesNamed w.files path).flatMap fun f =>
      (w.look name).filter fun s => !homes.unknown s.name && homes.inArea { at_ := f, isFile := true } s.name
    let slash := let ps := (withDots a).splitOn "/"; "/".intercalate (ps.dropLast.dropLast ++ [".".intercalate (ps.drop (ps.length - 2))])
    firstOf [inFile, look (some a), look (fromImport mods a), look (some (withDots a)), look (some ((withDots a).replace ":" ".")), look (some slash)]

/-- Listed names with the same last part, also with other capital letters. -/
def Wired.near (w : Wired) (asked : String) : List State :=
  let last := (lastPart ((withDots (tidy asked)).replace ":" ".")).toLower
  if last == "" then [] else (w.spots.filter fun (_, n) => (lastPart n).toLower == last).map fun (p, n) => ⟨p, n⟩

end Cli
