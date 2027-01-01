module

public import Cli.Case.Words
meta import Cli.Case.Words

public section

/-!
# Who has to be edited when a function changes

`mitos uses` lists what has to change with a function, so the compiler decides here. The function gets another name, and in a second try one more
parameter, and `start` is a user if the compiler then finds an error in it. One of the two is not enough: with another name a call can mean the function
of an embedded type, and a function that is only put somewhere can have any parameters.

A type and a field of Go get another name too, and in the second try a struct gets one more field. A literal without names is an error then.

The lines that declare the function end with `// target`. That is each line that has to have the same signature, such as in an interface.
-/

namespace Coverage
open Cli.Case (File words)

private def mark := "// target"

/-- Change a type or a field on the line that declares it, and nothing if it does not. The one more field that a struct gets is one that nobody uses. -/
private def editedType (name : String) (another : Bool) (l : String) : Option String := do
  let isType := l.startsWith s!"type {name} " || l.startsWith s!"type {name}["
  guard (isType || l.trimAsciiStart.startsWith (name ++ " "))
  let front :: rest := l.splitOn (if another then "struct{ " else name) | none
  return if rest.isEmpty then l else front ++ (if another then "struct{ _ int; " else name ++ "Renamed") ++ (if another then "struct{ " else name).intercalate rest

/-- Change the function on the lines that declare it. `with_` gets what stands after the first bracket. There is nothing if a line does not declare it. -/
private def edited (name : String) (another : Bool) (with_ : String → String) (fs : List File) : Option (List File) := do
  guard (fs.any (·.lines.any (·.endsWith mark)))
  fs.mapM fun f => return { f with lines := ← f.lines.mapM fun l => do
    if !l.endsWith mark then return l
    if let some new := editedType name another l then return new
    -- C and C++ have a macro, a field or a type on such a line. Then only another name can be tried.
    let front :: rest@(_ :: _) := l.splitOn (name ++ "(")
      | guard ([".c", ".cpp", ".h"].any (f.path.endsWith ·))
        let front :: rest@(_ :: _) := l.splitOn name | none
        return if another then l else front ++ name ++ "Renamed" ++ name.intercalate rest
    return front ++ with_ ((name ++ "(").intercalate rest) }

/-- The two ways to change it. `parameter` is one that nobody uses, such as `_ int`. -/
def edits (name parameter : String) (fs : List File) : Option (List (List File)) := do
  let name := (name.splitOn ".").getLastD ""
  return [← edited name false (s!"{name}Renamed({·}") fs,
    ← edited name true (fun rest => s!"{name}({parameter}{if rest.startsWith ")" then "" else ", "}{rest}") fs]

/-- Where something is declared at the left edge: the file, and its first and last line. A method of Go has its type in front, as in `A.f`. -/
def declared (name : String) (fs : List File) : Option (String × Nat × Nat) := fs.findSome? fun f => do
  let (owner, last) := match (name.splitOn ".").reverse with
    | last :: owner :: _ => (some owner, last)
    | _ => (none, name)
  let declares (l : String) : Bool :=
    let ws := ((words l.toList).filter (!·.isEmpty)).map String.ofList
    !l.startsWith " " && !l.startsWith "\t" &&
      (ws.zip (ws.drop 1)).any fun (a, b) => b == last && match owner with
        | some t => a == t && (l.startsWith "func (" || (l.splitOn s!"{t}::{last}(").length > 1)
        | none => ["func", "function", "var", "const", "void", "int", "float", "auto", "char", "size_t", "E"].contains a
  let first ← f.lines.findIdx? declares
  let line := (f.lines.drop first).headD ""
  let more := if (((line.dropSuffix? mark).getD line.toSlice).trimAsciiEnd).endsWith "{" then ((f.lines.drop first).findIdx? (·.startsWith "}")).getD 0 else 0
  return (f.path, first + 1, first + 1 + more)

/-- The places that a compiler names: `./a.go:5:3: …` or `a.ts(5,3): …`. -/
def errorsIn (fs : List File) (out : String) : List (String × Nat) :=
  (out.splitOn "\n").filterMap fun l => fs.findSome? fun f => do
    let rest ← ((l.dropPrefix? "./").getD l.toSlice).dropPrefix? f.path
    guard (rest.startsWith ":" || rest.startsWith "(")
    return (f.path, ← ((rest.drop 1).takeWhile (·.isDigit)).toNat?)

private meta def sample : List File := [⟨"a.go", ["func target() {} // target", "", "func (A) target(x int) {} // target", "func main() { start() }", "func start() {", "\ttarget()", "}"]⟩]

#guard ((edits "A.target" "_ int" sample).getD []).map (fun fs => (fs.flatMap (·.lines)).filter (·.endsWith "// target")) ==
  [["func targetRenamed() {} // target", "func (A) targetRenamed(x int) {} // target"], ["func target(_ int) {} // target", "func (A) target(_ int, x int) {} // target"]]
#guard (edits "f" "_ int" sample).isNone && (edits "target" "_ int" [⟨"a.go", ["func target() {}"]⟩]).isNone
#guard ((edits "target" "_ int" [⟨"a.go", ["type target[T any] struct{ a T } // target", "\ttarget int // target"]⟩]).getD []).map (fun fs => fs.flatMap (·.lines)) ==
  [["type targetRenamed[T any] struct{ a T } // target", "\ttargetRenamed int // target"], ["type target[T any] struct{ _ int; a T } // target", "\ttarget int // target"]]
#guard declared "start" sample == some ("a.go", 5, 7)
#guard declared "start" [⟨"a.ts", ["export const start = target();", "}"]⟩] == some ("a.ts", 1, 1)
#guard declared "a.A.f" [⟨"a.go", ["func f() {}", "func (a A) f() { // target", "\ta.f()", "}"]⟩] == some ("a.go", 2, 4)
#guard (declared "start" [⟨"a.go", ["start()", "\tvar start = 1"]⟩]).isNone
#guard errorsIn [⟨"b/b.go", []⟩, ⟨"a.ts", []⟩] "# a\n./b/b.go:12:3: undefined: target\na.ts(5,3): error TS1\na.tsx(6,3): error\n\tb/b.go" == [("b/b.go", 12), ("a.ts", 5)]

end Coverage
