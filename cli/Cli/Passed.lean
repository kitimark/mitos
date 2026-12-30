module

public import Cli.Tree

public section

/-!
# Which checks passed on exactly these files

A pass is kept with the name that `lookAt` gives to the whole working copy, so any edit makes it old, also one in a submodule
or behind a link. The name of the variables that can matter is kept too (`Cli.Around`). A file that Git ignores is not compared. The passes live under `.git`.
-/

namespace Cli

def passedFile (root : String) : IO String :=
  return (← sh "git" #["rev-parse", "--path-format=absolute", "--git-path", "mitos-passed"] root).trimAscii.copy

/-! ### The text of that file: a tree, the variables and a command on each line, with tabs between them -/

/-- The files, the variables and the command. -/
abbrev Pass := String × String × String

/-- A command that does not fit on one line of the file is not kept, so it only runs again. -/
def fits (s : String) : Bool := !s.toList.contains '\n' && !s.toList.contains '\t'

def lineOfPass (p : Pass) : String := "\t".intercalate [p.1, p.2.1, p.2.2]

/-- A line of an older version has no variables, and is no pass. -/
def parsePass (l : String) : Option Pass :=
  match (l.split '\t').toList.map (·.copy) with
  | [t, e, c] => some (t, e, c)
  | _ => none

def readPasses (text : String) : List Pass :=
  ((text.split '\n').toList.map (·.copy)).filterMap parsePass

/-- The text with one more pass. The last 200 are enough. -/
def addPass (text : String) (p : Pass) : String :=
  let all := ((readPasses text).filter (· != p) ++ [p]).filter fun q => fits q.1 && fits q.2.1 && fits q.2.2
  "\n".intercalate ((all.reverse.take 200).reverse.map lineOfPass)

#guard readPasses (addPass (addPass "" ("T", "E", "a")) ("T", "", "b c")) == [("T", "E", "a"), ("T", "", "b c")]
#guard readPasses (addPass "" ("T", "E", "./bad.sh\ntrue")) == [] && readPasses "T\ta" == []

/-- The text of the file of passes, or nothing if there is none. -/
def passesOf (root : String) : IO String := do
  let file ← passedFile root
  if ← System.FilePath.pathExists file then IO.FS.readFile file else return ""

/-- The commands that passed on this tree with these variables. -/
def passed (root tree env : String) : IO (List String) := do
  return (readPasses (← passesOf root)).filterMap fun (t, e, c) => if t == tree && e == env then some c else none

def changePasses (root : String) (f : String → String) : IO Unit := do
  let old ← passesOf root
  let new := f old
  if new != old then IO.FS.writeFile (← passedFile root) new

end Cli
