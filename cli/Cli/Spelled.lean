module

public import Cli.Names

public section

/-!
# The other ways to write a name

A name of the readers has one form. People and agents also type what their language, their editor or a stack trace shows. No rule here
hides anything: what a question can mean is listed, and if that is more than one thing, `mitos` asks which.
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

end Cli
