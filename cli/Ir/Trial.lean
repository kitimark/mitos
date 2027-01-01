module

public import Ir.Rows.Basic
public import Ir.Facts
public import Ir.Only

public section

/-! # Until the readers and the rows say it themselves (deleted then)

The names that a person types for Go, and what Go's library keeps and runs later. -/

namespace Ir.Trial
open Std

/-- `(*m/server/app.Server[T]).Get$Get$1` as `server/app.Server.Get`. `mods` has each module with its folder. -/
def goName (mods : List (String × String)) (text : String) : String :=
  let bare := (text.splitOn "$").headD "" |>.replace "(*" "" |>.replace "(" "" |>.replace ")" ""
  let bare := (bare.splitOn " ").headD ""
  let bare := String.join ((bare.splitOn "[").zipIdx.map fun (p, i) => if i == 0 then p else String.intercalate "]" ((p.splitOn "]").drop 1))
  let bare := (bare.splitOn "#").headD ""
  let best := (mods.filter fun (m, _) => bare.startsWith (m ++ ".") || bare.startsWith (m ++ "/")).mergeSort (fun a b => a.1.length ≥ b.1.length)
  match best with
  | [] => bare
  | (m, dir) :: _ =>
    let path := (bare.drop (m.length + 1)).toString
    if bare.startsWith (m ++ ".") then s!"{if dir == "" then (m.splitOn "/").getLastD "" else dir}.{path}" else
    let parts := path.splitOn "/"
    let last := (parts.getLastD "").splitOn "."
    let folder := "/".intercalate ([dir].filter (· != "") ++ parts.dropLast ++ [last.headD ""])
    let rest := ".".intercalate (last.drop 1)
    if folder == "" then rest else s!"{folder}.{rest}"

#guard goName [("m", "")] "(*m/server/app.Server[T]).Get$Get$1" == "server/app.Server.Get"
#guard goName [("x/m", "")] "x/m.start$1" == "m.start" && goName [("m", "")] "(io.Closer).Close" == "io.Closer.Close"

def withDecls (mods : List (String × String)) (u : Unit) : Unit :=
  if !u.decls.isEmpty then u else
  let calls := u.fns.filterMap fun F => if F.name.text == u.name ++ ".main" then u.fns.findSome? fun (G : Fn) =>
    if G.name.text == u.name ++ ".init" then some (Step.call { site := ⟨u.name, F.name.text, F.line⟩, callee := .known G.name, args := [], outs := [] }) else none else none
  { u with
    steps := u.steps ++ calls
    asked := .file "go.mod" :: ((u.fns.map fun F => (F.line.splitOn ":").headD "").eraseDups.filter (· != "")).map .file
    decls := u.fns.map fun F =>
      let (file, line) := match F.line.splitOn ":" with | [f, n] => (f, n.toNat?.getD 0) | _ => ("", 0)
      { name := F.name, shown := goName mods F.name.text, file, first := line, last := line, kind := "inner", test := false, registered := false, note := "" } }

def goRules : Only.Rules where
  typed := true
  inside f := f.unit == Rows.factUnit
  forgets f := ["sort.", "slices.", "maps.", "fmt.", "log.Print", "log.Fatal", "log.Panic", "strings.", "bytes.", "strconv.", "errors.", "os.", "time.", "runtime", "io.", "encoding/binary."].any (f.startsWith ·)
  dark f := ["reflect.New", "reflect.NewAt", "reflect.Zero", "reflect.MakeFunc", "reflect.Copy"].contains f
  opens f :=
    let t := if f.startsWith "(" then ((f.splitOn ").").head!.replace "(*" "").replace "(" "" else ""
    let p := if t == "" then f else t
    let dirs := p.splitOn "/"
    let pkg := String.intercalate "/" (dirs.dropLast ++ [((dirs.getLast!).splitOn ".").head!])
    s!"set {pkg}." :: if t == "" then [] else [s!"set {t}"]

/-- What each language promises. If more than one is here, only what all of them promise. -/
def rulesOf (readers : List String) : Only.Rules := { goRules with typed := readers.all (· == "go") }

def goWild (f : String) : Bool := ["(reflect.Value).Set", "(reflect.Value).SetPointer", "(reflect.Value).SetMapIndex", "(reflect.Value).Call"].contains f

/-- Without the rows of a protocol, what code sends or serves is open in each function that calls the library of one. -/
def protocols (shown : String → String) (us : List Unit) : List Cli.Fact :=
  us.flatMap fun u =>
    ["sends", "serves", "forwards"].map (.read u.name · "go") ++ (u.steps.flatMap fun
      | .call c => match (match c.callee with | .known f => some f | .method _ m => some m | _ => none) with
        | some f => if ["net/http", "google.golang.org/grpc", "connectrpc.com"].any (f.unit.startsWith ·) then
            [Told.hole u.name "sends" (.name (shown c.site.word)) .any s!"{c.site.text} calls {f.text}, and nobody says what that sends",
             Told.hole u.name "serves" .any .any s!"{c.site.text} calls {f.text}, and nobody says what that serves"] else []
        | none => []
      | _ => []).eraseDups

/-- Whether this reader says which declaration names which. -/
def hasRefs (reader : String) : Bool := reader == "ts"

end Ir.Trial
