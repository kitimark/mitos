module

public import Cli.Repo

public section

/-!
# What a script is, and the paths that a line names
-/

namespace Cli

/-- Where a script or a command is. -/
structure Spot where
  file : String
  line : Nat
  deriving BEq, Repr, Inhabited

def Spot.text (s : Spot) : String := s!"{s.file}:{s.line}"

def shellFile (f : String) : Bool := f.endsWith ".sh" || f.endsWith ".bash"
def scriptFile (f : String) : Bool := shellFile f || f.endsWith ".py"
/-- The commands in the tests of a script are made up. -/
def testFile (f : String) : Bool := (f.splitOn ".test.").length > 1

/-- Whether a script that something starts is one for the shell. Without an ending, its first line says so. -/
def shellText (f text : String) : Bool :=
  shellFile f || !f.endsWith ".py" && (!text.startsWith "#!" || (((text.splitOn "\n").headD "").splitOn "sh").length > 1)

#guard shellText "ci/check" "#!/usr/bin/env bash\nlake test" && shellText "ci/check" "lake test" && !shellText "ci/check" "#!/usr/bin/env node\n" && !shellText "a.py" ""

/-- The paths on a line. One after a variable has only its end, and is marked. -/
def pathsIn (l : String) : List (String × Bool) := Id.run do
  let mut out := #[]
  let mut w := ""
  let mut before := ' '
  let mut last := ' '
  for c in l.toList ++ [' '] do
    if c.isAlphanum || "_-./@+".contains c || c.toNat > 127 then
      if w == "" then before := last
      w := w.push c
    else
      let w' := (w.dropEndWhile fun (c : Char) => c == '.').copy
      if before == '$' then
        -- `$dir/a.sh`: what is before the first slash is the name of the variable.
        match w'.splitOn "/" with
        | _ :: rest@(_ :: _) => out := out.push ("/".intercalate rest, true)
        | _ => pure ()
      else if w' != "" then
        if (before == '}' || before == ')') && w'.startsWith "/" then out := out.push ((w'.drop 1).copy, true) else out := out.push (w', false)
      w := ""
    last := c
  return out.toList.filter fun (p, _) => (p.splitOn ".").length > 1

#guard pathsIn "bash ci/prüf.sh" == [("ci/prüf.sh", false)]
#guard pathsIn "bash \"$here/a.sh\" ./b/c.py ${x}/../d.sh e." == [("a.sh", true), ("./b/c.py", false), ("../d.sh", true)]

/-- Lines without comments, and with those that go on after a `\` put together. -/
def scriptLines (text : String) : List (Nat × String) := Id.run do
  let mut out := #[]
  let mut n := 0
  let mut start := 0
  let mut held := ""
  for l in text.splitOn "\n" do
    n := n + 1
    if held == "" then
      if l.trimAsciiStart.startsWith "#" then continue
      start := n
    if l.endsWith "\\" then held := held ++ l.dropEnd 1 ++ " " else
      out := out.push (start, held ++ l)
      held := ""
  return out.toList

end Cli
