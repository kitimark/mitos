module

public import Cli.Ci
public import Cli.Named
public import Cli.Pieces
meta import Cli.Ci
meta import Cli.Pieces
meta import Cli.Word
meta import Cli.Repo

public section

/-!
# What a line or a script runs of Lake
-/

namespace Cli

/-- A command of Lake in the files of CI, or a program that Lake built. -/
structure Call extends Use where
  /-- All of it, to run from the root of the repository. None if something of it is not known. -/
  text : Option String := none
  deriving Inhabited

/-- The options before the first word that is none, each as one word, and the folder of `--dir`. -/
private def lakeOptions (dir : String) : List String → String × List String × List String
  | w :: ws =>
    let one (a : String) := match ws with
      | v :: rest => let (d, os, more) := lakeOptions dir rest; (d, (a ++ v) :: os, more)
      | [] => (dir, [w], [])
    if w == "--dir" || w == "-d" then match ws with
      | v :: rest => lakeOptions (folder dir v) rest
      | [] => (dir, [], [])
    else if w.startsWith "--dir=" || w.startsWith "-d=" then lakeOptions (folder dir ("=".intercalate ((w.splitOn "=").drop 1))) ws
    else if w == "-K" then one w
    else if valued.contains w then one (w ++ "=")
    else if w.startsWith "-" && w != "--" then let (d, os, more) := lakeOptions dir ws; (d, w :: os, more)
    else (dir, [], w :: ws)
  | [] => (dir, [], [])

/-- What comes after these words is for the program and not for Lake. -/
private def isExe (verb : String) : Bool := ["exe", "exec", "env"].contains (unquote verb)

/-- One command of Lake, from the words after `lake`. -/
private partial def callOf (at_ : String) (env words : List String) : Option (Command × Option String) := do
  let (dir, options, verb :: rest) := lakeOptions at_ words | none
  -- The options between the names of targets are for Lake too.
  let rec all (dir : String) (ws : List String) : String × List String × List String :=
    let (d, os, more) := lakeOptions dir ws
    match more with
    | [] => (d, os, [])
    | w :: ws => if w == "--" || isExe verb then (d, os, w :: ws) else let (d, os', own) := all d ws; (d, os ++ w :: os', own)
  let (dir, more, own) := all dir rest
  let write (d : String) (ws : List String) := " ".intercalate (env ++ "lake" :: (if d == "" then [] else ["--dir", d]) ++ options ++ verb :: more ++ ws)
  -- The name of a folder can have more words, as in `${{ matrix.dir }}`.
  let command ← (commandsOf (write "" own)).head?
  -- What a program gets can be a path from the folder that it runs in.
  let args := own.any (· != "--") && !(isExe verb && own.length == 1)
  let text := if at_ != "" && args then
      let (from_, _, _) := all (lakeOptions "" words).1 rest
      s!"cd {at_} && {write from_ own}"
    else write dir own
  -- Without one of its arguments a program can do something else, such as write files that it should only check.
  let unknown := ciOnly (" ".intercalate (at_ :: dir :: env ++ own)) || isExe verb && ciOnly text
  return ({ command with dir }, if unknown then none else some text)

/-- What a line runs of Lake, and the folder that it ends in. `vars` are variables that hold a program of Lake. -/
private def callsIn (dir line : String) (vars : List (String × String) := []) : List (Command × Option String) × String :=
  let (ps, dir) := pieces dir line
  (ps.flatMap fun p => (fun cs => if p.sure then cs else cs.map fun (c, _) => (c, none)) <|
    let ws := p.words.map fun w =>
      let bare := unquote w
      ((vars.find? fun (v, _) => bare == "$" ++ v || bare == "${" ++ v ++ "}").map (·.2)).getD w
    let first := ws.dropWhile before
    let env := (ws.take (ws.length - first.length)).filter assigned
    let isProgram (w : String) := (w.splitOn ".lake/build/bin/").length > 1
    match ws.dropWhile (unquote · != "lake") with
    | _ :: more =>
      let env := ((ws.takeWhile (unquote · != "lake")).reverse.takeWhile assigned).reverse
      (callOf p.dir env more).toList
    | [] => ws.zipIdx.flatMap fun (w, i) =>
      if !isProgram w then [] else (commandsOf w).filterMap fun c =>
        -- Started here, or only named.
        if i == ws.length - first.length then callOf p.dir env (["--dir", if c.dir == "" then "." else c.dir, "exe"] ++ c.args ++ first.drop 1)
        else some ({ c with dir := join p.dir c.dir }, none), dir)

private def said (dir line : String) : List (String × Option String) := (callsIn dir line).1.map fun (c, t) => (c.show, t)

#guard said "" "lake exe mk_all --check" == [("lake exe mk_all", some "lake exe mk_all --check")]
#guard said "docs" "lake build --keep-toolchain -q A:docs" == [("lake --dir docs build A:docs", some "lake --dir docs build --keep-toolchain -q A:docs")]
#guard said "" "cd a && lake test -- --jobs 2 > x 2>&1 || lake -d=b -K x=y build --log-level error A" ==
  [("lake --dir a test", some "cd a && lake test -- --jobs 2"), ("lake --dir a/b build A", some "lake --dir a/b -Kx=y build --log-level=error A")]
#guard said "" "(cd a; lake exe t ../b) && if ! X=1 lake build; then" == [("lake --dir a exe t", some "cd a && lake exe t ../b"), ("lake build", some "X=1 lake build")]
#guard said "a" "lake --dir b exe t c" == [("lake --dir a/b exe t", some "cd a && lake --dir b exe t c")]
#guard said "${{ m.dir }}" "lake build && cd $GITHUB_WORKSPACE/b && lake build" == [("lake --dir ${{ m.dir }} build", none), ("lake --dir b build", some "lake --dir b build")]
#guard said "" "bash -c \"lake exe t \\\"x y\\\"\"" == [("lake exe t", some "lake exe t \"x y\"")]
#guard said "" "bash -c \"lake exe t 'x y'\" # lake test" == [("lake exe t", some "lake exe t 'x y'")]
#guard said "" "lake exe t $MODE; lake build --wfail \"${x[@]}\"" == [("lake exe t", none), ("lake build ${x[@]}", some "lake build --wfail \"${x[@]}\"")]
#guard said "" "lake test -- --out $X; M=$X lake test; echo \"$(lake test) or lake test --x\"" ==
  [("lake test", none), ("lake test", none), ("lake test", none), ("lake test", some "lake test")]
#guard said "" "\"$PWD/b/.lake/build/bin/t\" --check < c" == [("lake --dir b exe t", some "lake --dir b exe t --check < c")]
#guard said "" "lake exec m --x; cd a && lake env lean -q B.lean" == [("lake exe m", some "lake exec m --x"), ("lake --dir a env lean B.lean", some "cd a && lake env lean -q B.lean")]
#guard said "" "t=$(pwd)/.lake/build/bin/t" == [("lake exe t", none)]

/-- Variables that a script sets to a program of Lake, with the program. -/
private def programs (text : String) : List (String × String) :=
  (scriptLines text).filterMap fun (_, l) => match l.trimAscii.copy.splitOn "=" with
    | [v, p] => if (p.splitOn ".lake/build/bin/").length > 1 && !p.contains ' ' && assigned s!"{v}=" then some (v, p) else none
    | _ => none

/-- The commands of a script. In a step of a workflow, `cd` holds for the lines below it too. A longer script can come back
from a folder in more ways than that. -/
def callsOfText (file : String) (step : Bool) (first : Nat) (dir text : String) : List Call := Id.run do
  let vars := programs text
  let mut at_ := [dir]
  let mut out := #[]
  for (n, l) in scriptLines text do
    let (cs, next) := callsIn (at_.headD dir) l vars
    if step then at_ := after at_ l next
    out := out ++ (cs.map fun (command, text) => { command, file, line := first + n - 1, text : Call }).toArray
  return out.toList

end Cli
