module

public import Ir.Only
public import Ir.Rows.Basic

public section

/-!
# What the exact rule assumes of each library

`Only.Rules` is for the calls that have no row. A person reads each entry, and the reason stands beside it. An entry that is wrong can give a wrong "no".
-/

namespace Ir.Rows.Rules
open Ir

/-- Without an entry: a library keeps all that it gets, and its later calls can run that. -/
def plain : Only.Rules where
  inside f := f.unit == factUnit         -- the steps of a row say what these do

def go : Only.Rules := { plain with
  typed := true                          -- a value of an interface comes with its type, so the address of an own object says nothing more at a call
  /- They run what they get before they return, and have no variable that holds it. `programs/go` shows that for `sort`, `slices` and `maps`, and those have rows too.
  The others make texts and numbers, or write to a file. `time.AfterFunc` runs later and has a row. -/
  forgets := fun f => ["sort.", "slices.", "maps.", "fmt.", "log.Print", "log.Fatal", "log.Panic", "strings.", "bytes.", "strconv.", "errors.", "os.", "time.", "runtime", "io.", "encoding/binary."].any (f.startsWith ·)
  /- They make a value from a type that only the run knows. -/
  dark := fun f => ["reflect.New", "reflect.NewAt", "reflect.Zero", "reflect.MakeFunc", "reflect.Copy"].contains f
  /- What is written into a variable of a package, or a field of its type, can run at each later call of that package or type: `slog.SetDefault`, `cobra.Command.Run`. -/
  opens := fun f =>
    let t := if f.startsWith "(" then ((f.splitOn ").").head!.replace "(*" "").replace "(" "" else ""
    let dirs := (if t == "" then f else t).splitOn "/"
    let pkg := String.intercalate "/" (dirs.dropLast ++ [((dirs.getLast!).splitOn ".").head!])
    s!"set {pkg}." :: if t == "" then [] else [s!"set {t}"] }

/-- An object of JavaScript has no type beside it, so a call of one that nobody knows gives it away. Only to read or write a part does not (`Only.ofPart`). -/
def script : Only.Rules := { plain with
  funcs := true
  -- What `Object.assign`, a prototype and `Object.defineProperty` gave to an object of this program (`besides` in Ir/Rows/Script.lean). The handler of a proxy is no such part: a
  -- library can make a proxy with a handler of the project.
  slot := fun f => f == " parts" || f.startsWith " desc" }
/-- C and C++: `typed` is not promised. -/
def c : Only.Rules := plain

/-- After these calls each value can be anywhere. -/
def wild (f : String) : Bool := ["(reflect.Value).Set", "(reflect.Value).SetPointer", "(reflect.Value).SetMapIndex", "(reflect.Value).Call"].contains f

/-- For units of more than one language. `typed` holds only if each of them promises it. -/
def both (a b : Only.Rules) : Only.Rules :=
  { inside := fun f => a.inside f || b.inside f, typed := a.typed && b.typed, funcs := (a.typed || a.funcs) && (b.typed || b.funcs), api := fun f => a.api f || b.api f, forgets := fun f => a.forgets f || b.forgets f, dark := fun f => a.dark f || b.dark f, opens := fun f => a.opens f ++ b.opens f,
    slot := fun f => a.slot f || b.slot f }

/-- The rules for units with these names. A unit of Go is a package, and in the other languages it is a file. -/
def of (units : List String) : Only.Rules :=
  let file (n : String) := [".ts", ".tsx", ".js", ".jsx", ".mts", ".cts", ".mjs", ".cjs", ".vue", ".c", ".cc", ".cpp", ".cxx", ".h"].any (n.endsWith ·)
  if units.any file then both go script else go

end Ir.Rows.Rules
