module

public import Ir.Told

public section

/-!
# What code can do that nobody could read

A package of Go that does not compile has no steps, so it could call anything. But Go has rules that hold for its text too: a package can name only what it imports and what begins with a
capital letter, and it writes the name. So most of the project is out of its reach, and a question about that stays closed. The text is there even where the compiler gives up.

It can still come to a method without its name, by a value that it hands to somebody else, and to a function that is a value. Those count if their package can be reached at all.
-/

namespace Ir.Blind
open Std

/-- The paths that a file of Go imports, each on a line of its own. -/
def importsOf (text : String) : List String := (text.splitOn "\n").filterMap fun l =>
  let l := (((l.trimAscii.copy.dropPrefix? "import ").map (·.copy)).getD l).trimAscii.copy
  match l.splitOn "\"" with
  | [name, path, rest] => if (name.trimAscii.copy.all fun c => c.isAlphanum || c == '_' || c == '.') && (rest.trimAscii.copy == "" || rest.trimAscii.copy.startsWith "//") then some path else none
  | _ => none

#guard importsOf "package a\nimport \"x/y\"\nimport (\n\tz \"x/z\" // it\n\t_ \"q\"\n)\nvar s = \"no\"\nfunc f() { g(\"x\") }" == ["x/y", "x/z", "q"]

/-- How far the code of a package gets. -/
structure Reach where
  unit : String
  /-- The packages of the project that it imports, also through others. -/
  packages : HashSet String
  /-- Somebody hands it values of other packages, or nobody knows what it imports. -/
  wide : Bool
  /-- It imports a package that is not there. What that one writes, nobody knows. -/
  gone : Bool
  /-- It can use a library that sends or serves. -/
  net : Bool
  text : String
  /-- The words of the text. Who uses a function or a method of Go by its name writes it as a word of its own. -/
  words : HashSet String := .ofList ((text.split fun c => !(c.isAlphanum || c == '_' || c.val ≥ 128)).toList.map (·.copy))
  /-- The names after a `go:linkname`. The linker takes each one. -/
  links : HashSet String := .ofList ((text.splitOn "\n").flatMap fun l => if l.contains "go:linkname" then (l.split Char.isWhitespace).toList.map (·.copy) else [])

/-- `text` is the text of a package that nobody could read, if it is known, with the modules of the project that its go.mod leads to, and the packages that it imports and that are there. `handed`: whether other
code gives this one something that nobody knows, and the packages of the functions and types that it gives. `imported`: what `importsOf` says of these texts, since each of many
broken packages comes through the same ones. -/
def reach (imported : HashMap String (List String)) (text : String → Option (String × List String × List String)) (units : HashMap String Unit) (handed : String → Bool × List String) (u : Unit) : Option Reach := do
  let (own, _, _) ← text u.name
  let places : List String := u.decls.map (·.file) ++ u.gaps.filterMap fun (g : Gap) => match g.at'.splitOn ":" with | f :: _ :: _ => some f | _ => none
  guard (places.all fun f => f == "" || f.endsWith ".go" || f.endsWith "go.mod")
  return Id.run do
    let mut seen : HashSet String := ∅
    let (known, given) := handed u.name
    let mut wide := known
    let mut net := false
    let mut gone := false
    let mut todo := [u.name]
    repeat
      let x :: rest := todo | break
      todo := rest
      if seen.contains x then continue
      seen := seen.insert x
      let some v := units[x]? | continue
      if v.gaps.any (·.src.text == "") then
        let some (t, modules, there) := text x | wide := true; gone := true; net := true; continue
        -- A name that the package does not have stands in a file that is not there, such as one that a generator makes. That one is taken to import what the others do.
        if v.gaps.any fun g => match g.why.splitOn "undefined: " with | _ :: n :: _ => !((n.splitOn " ").headD "").contains '.' | _ => false then gone := true
        for p in (imported[x]?).getD (importsOf t) do
          if units.contains p then todo := p :: todo; continue
          let of (q m : String) : Bool := q == m || q.startsWith (m ++ "/")
          let elsewhere := ((p.splitOn "/").headD "").contains '.'
          if elsewhere || p.startsWith "net" then net := true
          -- Somebody else's package knows nothing of the project. One that is not there can be of the project, or import what the go.mod leads to.
          if modules.any (of p) && !there.contains p || elsewhere && v.gaps.any fun g => [s!"could not import {p} ", "could not be loaded"].any fun t => (g.why.splitOn t).length > 1 then
            gone := true
            net := true
            todo := (units.toList.filterMap fun (q, _) => if modules.any (of q) then some q else none) ++ todo
      else todo := v.imports ++ todo
    return { unit := u.name, packages := seen.insertMany given, wide, gone, net, text := own }

/-- Whether this code can come to a function in one step. `valued`: it is somewhere as a value. What it writes as a method can be one of a type that it does not know, behind an
interface. -/
def Reach.has (r : Reach) (valued : Bool) (f : Name) (method : Bool) : Bool :=
  f.unit == r.unit || method && r.words.contains f.word || r.links.contains f.text ||
    (r.wide || r.packages.contains f.unit) &&
      (valued || f.word == "init" || ((f.word.toList.head?.any (·.isUpper)) && (method || r.gone || r.words.contains f.word)))

/-- Whether this code can have a type with the method: it writes one, or it puts another type into one of its own. -/
def Reach.makes (r : Reach) (method : String) : Bool := [s!") {method}(", "struct {", "struct{"].any fun (t : String) => r.text.contains t

end Ir.Blind
