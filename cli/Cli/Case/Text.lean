module

public import Cli.Repo

public section

/-!
# A made-up case as one text

A case is a small project that somebody made up to show a wrong answer of `mitos`. It is shared as one text, such as in an issue: before each file
a line `== <its path>`. What is checked and what is run are both made from this text, so nothing can be in one and not in the other.
-/

namespace Cli.Case

structure File where
  path : String
  lines : List String
  deriving BEq, Repr

def heading (l : String) : Bool := l.startsWith "== "

def render (fs : List File) : String :=
  "\n".intercalate (fs.flatMap fun f => s!"== {f.path}" :: f.lines) ++ "\n"

/-- The lines of a text. An editor and a page of the web end them in different ways. -/
def linesOf (text : String) : List String :=
  let ls := (text.splitOn "\n").map fun l => ((l.dropSuffix? "\r").map (·.copy)).getD l
  (ls.reverse.dropWhile (· == "")).reverse

/-- The files of a text, and `none` if something stands before the first one. -/
def parse (text : String) : Option (List File) := do
  let step : Option (List File) → String → Option (List File) := fun fs l =>
    if heading l then return ⟨(l.drop 3).trimAscii.copy, []⟩ :: (← fs)
    else match fs with
      | some (f :: fs) => some ({ f with lines := l :: f.lines } :: fs)
      | _ => if l == "" then fs else none
  let fs ← (linesOf text).foldl step (some [])
  return (fs.map fun f => { f with lines := (f.lines.dropWhile (· == "")).reverse }).reverse

#guard parse "\n== a.go\nx\n\ny\n\n== b/c\r\nz\r\n\n" == some [⟨"a.go", ["x", "", "y"]⟩, ⟨"b/c", ["z"]⟩]
#guard (parse "== a.go\nx\n\ny\n== b\n").map render == some "== a.go\nx\n\ny\n== b\n"
#guard parse "hello\n== a.go\n" == none

end Cli.Case
