module

public import Ir.Rows.Script
public import Ir.Rows.Go

public section

/-! # The rows of all languages, and which one a name has -/

namespace Ir.Rows

def all : List Row := Script.all ++ Go.all

/-- A method of a library that has no row can still be one that the project gave this object. Then it runs, next to what the library does. -/
def ofObject (name : String) : Row :=
  { callee := "", word := "", more := true, body := [.load (.its "f") (.arg 0) (.fix s!".{name}"), .call (.own (.its "f")) [.arg 0, .from 1] [.out 0]] }

/-- `own`: a unit of the project. `beside`: somebody keeps a description, a prototype or a proxy beside an object. -/
def find (own : String → Bool) (beside : Bool) : Once Name (Option Row) :=
  let script := table Script.all (fun n => Script.canon n.text) own
  let go := table Go.all (fun n => Go.canon n.text) own
  Once.mk fun n =>
    if own n.unit then none
    else if n.unit == "library" then match script.ask n with
      | some r => some r
      | none => match (n.text.splitOn ".").reverse with
        | m :: _ :: _ => if n.text.startsWith "get " || n.text.startsWith "set " || n.text.contains '/' then none else some (ofObject m)
        | _ => none
    else if n.unit == "" && isPart n.text then
      if let some r := script.ask n then some r else if beside then match n.text.splitOn " " with | how :: rest => some (Script.part how (" ".intercalate rest)) | [] => none else none
    else go.ask n

/-- These words keep something beside an object. -/
def besideWords : List String := ["defineProperty", "defineProperties", "assign", "create", "setPrototypeOf", "getPrototypeOf", "__defineGetter__", "__defineSetter__", "Proxy", "getOwnPropertyDescriptors"]

def script : Once Name (Option Row) := table Script.all (fun n => Script.canon n.text) fun _ => false

def grown (us : List Unit) (own : String → Bool) : List Unit :=
  let names (s : Step) : List Name := match s with | .call c => (Callee.name c.callee).toList | .is _ (.func f) => [f] | _ => []
  let beside := us.any fun u => u.steps.any fun s => (names s).any fun n => n.unit == "library" && besideWords.contains (n.text.splitOn "." |>.getLast!) || n.text == "library Proxy" || n.unit == "" && (script.ask n).isSome
  let rows := find own beside
  us.map (·.withRows rows.ask)

end Ir.Rows
