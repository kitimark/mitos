module

public import Cli.Ci
public import Cli.Shell
public import Std.Data.HashMap
public import Std.Data.HashSet
meta import Cli.Repo
meta import Cli.Ci

public section

/-!
# The scripts that CI runs, and the files that they name

From each `run:` of a workflow to the scripts that it names, and on from there. A script in a language other than the
shell is searched for paths only.
-/

namespace Cli

/-- Where a script or a command is. -/
structure Spot where
  file : String
  line : Nat
  deriving BEq, Repr, Inhabited

def Spot.text (s : Spot) : String := s!"{s.file}:{s.line}"

private def shellFile (f : String) : Bool := f.endsWith ".sh" || f.endsWith ".bash"
def scriptFile (f : String) : Bool := shellFile f || f.endsWith ".py"
/-- The commands in the tests of a script are made up. -/
def testFile (f : String) : Bool := (f.splitOn ".test.").length > 1

/-- The paths on a line. One after a variable has only its end, and is marked. -/
def pathsIn (l : String) : List (String × Bool) := Id.run do
  let mut out := #[]
  let mut w := ""
  let mut before := ' '
  let mut last := ' '
  for c in l.toList ++ [' '] do
    if c.isAlphanum || "_-./@+".contains c then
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

/-! ### The values of a workflow -/

/-- A value of a YAML file. -/
structure Entry where
  /-- Where its text starts. -/
  line : Nat
  /-- The keys to it, the inner one first. An item of a list has a key of its own, such as `-6`. -/
  path : List String
  value : String
  deriving BEq, Repr, Inhabited

private def unquote (s : String) : String :=
  if s.length > 1 && (s.startsWith "\"" && s.endsWith "\"" || s.startsWith "'" && s.endsWith "'") then ((s.drop 1).dropEnd 1).copy else s

/-- Only as much of YAML as a workflow uses. A value in `{ }` stays one text. -/
def yaml (text : String) : List Entry := Id.run do
  let indent (l : String) := l.length - l.trimAsciiStart.copy.length
  let mut out := #[]
  let mut keys : List (Nat × String) := []
  -- A value that goes on in the lines below its key. Those of `>` and of a plain one are one line.
  let mut open_ : Option (Nat × Bool × Bool × Entry) := none
  let done (folded plain : Bool) (e : Entry) : Entry :=
    let value := if folded then " ".intercalate ((e.value.splitOn "\n").map (·.trimAscii.copy) |>.filter (· != "")) else e.value
    { e with value := if plain then unquote value else value }
  let mut n := 0
  for l in text.splitOn "\n" do
    n := n + 1
    if let some (i, folded, plain, e) := open_ then
      if l.trimAscii == "" || indent l > i then
        unless plain && l.trimAsciiStart.startsWith "#" do
          open_ := some (i, folded, plain, { e with value := if e.value == "" && !plain && n == e.line then l else e.value ++ "\n" ++ l })
        continue
      out := out.push (done folded plain e)
      open_ := none
    if l.trimAscii == "" || l.trimAsciiStart.startsWith "#" then continue
    let mut i := indent l
    let mut rest := l.trimAscii.copy
    let item (r : String) := r == "-" || r.startsWith "- "
    keys := keys.dropWhile fun k => k.1 > i || k.1 == i && (!item rest || k.2.startsWith "-")
    for _ in [0:rest.length] do
      if !item rest then break
      keys := (i, s!"-{n}") :: keys
      let more := (rest.drop 1).copy
      rest := more.trimAsciiStart.copy
      i := i + 1 + (more.length - rest.length)
    let isKey (k : String) := k != "" && k.all fun (c : Char) => c.isAlphanum || "_-./".contains c
    if let k :: more := rest.splitOn ":" then
      let k := unquote k.trimAscii.copy
      let after := ":".intercalate more
      if !more.isEmpty && isKey k && (after == "" || after.startsWith " ") then
        keys := (i, k) :: keys
        rest := after.trimAscii.copy
    if rest == "" then continue
    let block := rest.startsWith "|" || rest.startsWith ">"
    let e : Entry := ⟨if block then n + 1 else n, keys.map (·.2), if block then "" else rest⟩
    -- The lines below an item are deeper than its dash.
    let top := match keys with | (k, _) :: _ => k | [] => 0
    open_ := some (top, !rest.startsWith "|", !block, e)
  if let some (_, folded, plain, e) := open_ then out := out.push (done folded plain e)
  return out.toList

#guard yaml "a:\n- b: 'c d' \n  e: >\n    f\n    g\n- h\n  i\nj: k:l" ==
  [⟨2, ["b", "-2", "a"], "c d"⟩, ⟨4, ["e", "-2", "a"], "f g"⟩, ⟨6, ["-6", "a"], "h i"⟩, ⟨8, ["j"], "k:l"⟩]

/-- A folder as CI names it. `github.workspace` is the root. -/
private def folder (at_ d : String) : String :=
  let names := ["${{ github.workspace }}", "${{github.workspace}}", "$GITHUB_WORKSPACE", "${GITHUB_WORKSPACE}"]
  match names.findSome? fun n => (unquote d).dropPrefix? n with
  | some rest => clean rest.copy
  | none => join at_ (unquote d)

/-- What a step runs. -/
structure Step where
  line : Nat
  /-- The folder that it runs in. -/
  dir : String
  run : String
  deriving BEq, Repr, Inhabited

/-- Whether this is the key of a step. `run` is also the name of an output of a job. -/
private def Entry.ofStep (e : Entry) (key : String) : Option (List String) := match e.path with
  | k :: item :: "steps" :: job => if k == key && item.startsWith "-" then some (item :: "steps" :: job) else none
  | _ => none

private def valueAt (es : List Entry) (path : List String) : Option String := (es.find? (·.path == path)).map (·.value)

/-- The scripts in the `run:` keys of a workflow or an action. -/
def runsOf (es : List Entry) : List Step := es.filterMap fun e => do
  let step ← e.ofStep "run"
  let key := "working-directory"
  let dir := (valueAt es (key :: step)).or ((valueAt es ([key, "run", "defaults"] ++ step.drop 2)).or (valueAt es [key, "run", "defaults"]))
  return ⟨e.line, folder "" (dir.getD ""), e.value⟩

#guard runsOf (yaml "steps:\n- run: x") == [⟨2, "", "x"⟩]
#guard runsOf (yaml "o:\n  run: w\nsteps:\n  - run: x\n  - name: y\n    run: |\n      p\n\n      q\n  - z: 1") == [⟨4, "", "x"⟩, ⟨7, "", "      p\n\n      q"⟩]
#guard runsOf (yaml "defaults:\n  run:\n    working-directory: a\njobs:\n  j:\n    steps:\n    - run: x\n    - run: >\n        y\n        z\n      working-directory: ./b/") ==
  [⟨7, "a", "x"⟩, ⟨9, "b", "y z"⟩]

/-- A list or a map in brackets that can have a step in it. `yaml` does not look inside, so nobody knows what it runs. -/
def Entry.closed (e : Entry) : Bool :=
  (e.value.startsWith "{" || e.value.startsWith "[") && ["run:", "run\":", "run':"].any fun k => (e.value.splitOn k).length > 1

#guard (yaml "steps:\n- { run: x }\n- \"run\" : y").map (fun e => (e.path.headD "", e.closed)) == [("-2", true), ("run", false)]
#guard ((yaml "a: ${{ x }}\nb: [run, y]").any (·.closed)) == false

/-! ### The commands of a line, as they are written -/

/-- The next sign of a shell line, or all of a text in quotes, of a `$( )` or of a `${ }`. -/
private partial def unit : List Char → List Char × List Char
  | [] => ([], [])
  | '\\' :: c :: cs => (['\\', c], cs)
  | '\'' :: cs => let (a, b) := cs.span (· != '\''); if b.isEmpty then (['\''], cs) else ('\'' :: a ++ ['\''], b.drop 1)
  | '`' :: cs => let (a, b) := cs.span (· != '`'); if b.isEmpty then (['`'], cs) else ('`' :: a ++ ['`'], b.drop 1)
  | '"' :: cs => upTo '"' ['"'] cs
  | '$' :: '(' :: cs => upTo ')' ['$', '('] cs
  | '$' :: '{' :: cs => upTo '}' ['$', '{'] cs
  | c :: cs => ([c], cs)
where
  /-- With no end, the sign that opens it is one like any other. -/
  upTo (stop : Char) (start all : List Char) : List Char × List Char :=
    go stop start.reverse all |>.getD ([start.headD ' '], start.drop 1 ++ all)
  go (stop : Char) (out : List Char) : List Char → Option (List Char × List Char)
    | [] => none
    | c :: cs =>
      if c == stop then some ((c :: out).reverse, cs)
      else if stop == '"' && c == '\'' then go stop (c :: out) cs
      else if stop == '}' && c == '{' then do let (a, b) ← go '}' ['{'] cs; go stop (a.reverse ++ out) b
      else if stop == ')' && c == '(' then do let (a, b) ← go ')' ['('] cs; go stop (a.reverse ++ out) b
      else let (a, b) := unit (c :: cs); go stop (a.reverse ++ out) b

/-- A command with its words as they are written, and the folder that a `cd` before it went to. -/
private structure Piece where
  dir : String
  words : List String
  /-- Whether it is a command for sure. A text in quotes can be one, or only speak of one. -/
  sure : Bool := true

/-- `cd` in one command holds for those after it, up to the end of its `( )`. The last folder is given too. A file that
a command writes to is left out, since only CI wants it. -/
private partial def pieces (dir line : String) (sure : Bool := true) : List Piece × String := Id.run do
  let mut out := #[]
  let mut dir := dir
  let mut up : List String := []
  let mut words : Array String := #[]
  let mut word := ""
  let mut cs := line.toList
  -- After a `>` the next word is no part of the command.
  let mut drop := false
  let mut inner : Array (String × Bool) := #[]
  while !cs.isEmpty do
    let c := cs.headD ' '
    let redirect := c == '<' || c == '>' || c == '&' && cs.getD 1 ' ' == '>'
    let ends := c.isWhitespace || redirect || ";|&()".contains c
    if ends then
      -- The number of a stream.
      if word != "" && !(redirect && word.all Char.isDigit) then
        if drop then drop := false else words := words.push word
      word := ""
    if c == '#' && word == "" then break
    if redirect then
      let (sign, rest) := cs.span fun c => "<>&|".contains c
      if sign == ['<'] && rest.head? != some '(' then words := words.push "<" else drop := rest.head? != some '('
      cs := rest
    else if ends && !c.isWhitespace then
      out := out.push (⟨dir, words.toList, sure⟩ : Piece)
      let ws := words.toList.dropWhile (· != "cd")
      if let [_, d] := ws then dir := folder dir d
      if c == '(' then up := dir :: up
      if c == ')' then dir := up.headD dir; up := up.drop 1
      words := #[]; drop := false
      cs := cs.drop 1
    else if ends then cs := cs.drop 1
    else
      let (u, rest) := unit cs
      let t := String.ofList u
      if u.length > 2 then
        let body := if t.startsWith "$(" then (t.drop 2).copy else (t.drop 1).copy
        if !t.startsWith "${" && !t.startsWith "\\" && body.contains ' ' then
          let runs := t.startsWith "$" || t.startsWith "`" || ["-c", "-lc", "eval"].contains (words.back?.getD "")
          inner := inner.push ((body.dropEnd 1).copy.replace "\\\"" "\"", runs)
      word := word ++ t
      cs := rest
  if word != "" && !drop then words := words.push word
  out := out.push ⟨dir, words.toList, sure⟩
  if let [_, d] := words.toList.dropWhile (· != "cd") then dir := folder dir d
  -- A command can stand in quotes, as in `bash -c "lake build"`.
  return ((out.toList ++ inner.toList.flatMap fun (i, runs) => (pieces dir i runs).1).filter (!·.words.isEmpty), dir)

/-- A command of Lake in the files of CI, or a program that Lake built. -/
structure Call extends Use where
  /-- All of it, to run from the root of the repository. None if something of it is not known. -/
  text : Option String := none
  deriving Inhabited

private def assigned (w : String) : Bool := match w.splitOn "=" with
  | v :: _ :: _ => v != "" && v.all fun (c : Char) => c.isAlphanum || c == '_'
  | _ => false

/-- What can stand before a command. -/
private def before (w : String) : Bool :=
  assigned w || w.all Char.isDigit || ["if", "then", "elif", "else", "while", "until", "do", "!", "{", "time", "exec", "command", "nohup", "sudo", "env", "timeout"].contains w

/-- Whether a text has a value that only CI knows. `$( )` can run here too. -/
private def ciOnly (text : String) : Bool :=
  ((text.splitOn "$").drop 1).any fun t =>
    !t.startsWith "(" && !["PWD", "HOME", "PATH"].contains (t.takeWhile fun (c : Char) => c.isAlphanum || c == '_').copy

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
    else if ["-f", "-o", "--file", "--packages", "--fail-level", "--log-level", "--package"].contains w then one (w ++ "=")
    else if w.startsWith "-" && w != "--" then let (d, os, more) := lakeOptions dir ws; (d, w :: os, more)
    else (dir, [], w :: ws)
  | [] => (dir, [], [])

/-- One command of Lake, from the words after `lake`. -/
private partial def callOf (at_ : String) (env words : List String) : Option (Command × Option String) := do
  let (dir, options, verb :: rest) := lakeOptions at_ words | none
  -- The options between the names of targets are for Lake too.
  let rec all (dir : String) (ws : List String) : String × List String × List String :=
    let (d, os, more) := lakeOptions dir ws
    match more with
    | [] => (d, os, [])
    | w :: ws => if w == "--" || unquote verb == "exe" then (d, os, w :: ws) else let (d, os', own) := all d ws; (d, os ++ w :: os', own)
  let (dir, more, own) := all dir rest
  let write (d : String) (ws : List String) := " ".intercalate (env ++ "lake" :: (if d == "" then [] else ["--dir", d]) ++ options ++ verb :: more ++ ws)
  -- The name of a folder can have more words, as in `${{ matrix.dir }}`.
  let command ← (commandsOf (write "" own)).head?
  -- What a program gets can be a path from the folder that it runs in.
  let args := own.any (· != "--") && !(unquote verb == "exe" && own.length == 1)
  let text := if at_ != "" && args then
      let (from_, _, _) := all (lakeOptions "" words).1 rest
      s!"cd {at_} && {write from_ own}"
    else write dir own
  -- Without one of its arguments a program can do something else, such as write files that it should only check.
  let unknown := ciOnly (" ".intercalate (at_ :: dir :: env ++ own)) || unquote verb == "exe" && ciOnly text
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
#guard said "" "lake exe t $MODE; lake build --wfail \"${x[@]}\"" == [("lake exe t", none), ("lake build", some "lake build --wfail \"${x[@]}\"")]
#guard said "" "lake test -- --out $X; M=$X lake test; echo \"$(lake test) or lake test --x\"" ==
  [("lake test", none), ("lake test", none), ("lake test", none), ("lake test", some "lake test")]
#guard said "" "\"$PWD/b/.lake/build/bin/t\" --check < c" == [("lake --dir b exe t", some "lake --dir b exe t --check < c")]
#guard said "" "t=$(pwd)/.lake/build/bin/t" == [("lake exe t", none)]

/-- Variables that a script sets to a program of Lake, with the program. -/
private def programs (text : String) : List (String × String) :=
  (scriptLines text).filterMap fun (_, l) => match l.trimAscii.copy.splitOn "=" with
    | [v, p] => if (p.splitOn ".lake/build/bin/").length > 1 && !p.contains ' ' && assigned s!"{v}=" then some (v, p) else none
    | _ => none

/-- The commands of a script. In a step of a workflow, `cd` holds for the lines below it too. A longer script can come back
from a folder in more ways than that. -/
private def callsOfText (file : String) (step : Bool) (first : Nat) (dir text : String) : List Call := Id.run do
  let vars := programs text
  let mut at_ := dir
  let mut out := #[]
  for (n, l) in scriptLines text do
    let (cs, next) := callsIn at_ l vars
    if step then at_ := next
    out := out ++ (cs.map fun (command, text) => { command, file, line := first + n - 1, text : Call }).toArray
  return out.toList

/-- What `leanprover/lean-action` runs. It finds out by itself whether there are tests and a linter. -/
private def ofAction (file : String) (packages : List Package) (es : List Entry) (e : Entry) : List Call :=
  match e.ofStep "uses" with
  | none => []
  | some step =>
    let input (k : String) := (valueAt es (k :: "with" :: step)).getD ""
    let dir := clean (input "lake-package-directory")
    let has (test : Package → Bool) := packages.any fun p => p.dir == dir && test p
    let on (k : String) (found : Bool) := input k == "true" || found && input k != "false" && input "auto-config" != "false"
    let lines := (if input "mk_all-check" == "true" then [s!"lake exe mk_all --check {input "mk_all-args"}"] else []) ++
      (if on "build" true then [s!"lake build {input "build-args"}"] else []) ++
      (if on "test" (has (·.testDriver.isSome)) then [s!"lake test {input "test-args"}"] else []) ++
      (if on "lint" (has (·.lintDriver.isSome)) then [s!"lake lint {input "lint-args"}"] else []) ++
      match input "lake-check" with | "true" => ["lake check"] | "paranoid" => ["lake check --paranoid"] | _ => []
    lines.flatMap fun l => callsOfText file true e.line dir l

/-- Every command of Lake in `.github/`. Tests of the CI scripts are left out, since their commands are made up. A value of a
workflow that no step runs by itself, such as one of a matrix, is searched too. -/
def callsOfCi (root : String) (files : List String) (packages : List Package) : IO (List Call) := do
  let mut out := []
  for f in files.filter fun f => f.startsWith ".github/" && (f.splitOn ".test.").length == 1 do
    if f.endsWith ".sh" then out := out ++ callsOfText f false 1 "" (← IO.FS.readFile s!"{root}/{f}")
    else if f.endsWith ".yml" || f.endsWith ".yaml" then
      let es := yaml (← IO.FS.readFile s!"{root}/{f}")
      for e in es do
        if (e.value.splitOn "leanprover/lean-action").length > 1 then out := out ++ ofAction f packages es e
        else if let some s := (runsOf [e]).head? then
          let dir := ((runsOf es).find? (·.line == s.line)).elim "" (·.dir)
          out := out ++ callsOfText f true s.line dir s.run
        else unless ["name", "description"].contains (e.path.headD "") do
          out := out ++ (callsOfText f true e.line "" e.value).map fun c =>
            if (e.value.splitOn ".lake/build/bin/").length > 1 then { c with text := none } else c
  return out

structure Files where
  all : Std.HashSet String
  /-- Scripts by the last part of their path. -/
  scripts : Std.HashMap String (List String)

def Files.of (fs : List String) : Files where
  all := Std.HashSet.ofList fs
  scripts := (fs.filter scriptFile).foldl (init := ∅) fun m f =>
    let base := (f.splitOn "/").getLast!
    m.insert base (f :: m.getD base [])

/-- The tracked files that a path in `file` can mean: from the root, from its own folder, or each script with that end. More
than one means that nobody knows which. Then all of them count, since any of them can be the one that runs. -/
def Files.find (fs : Files) (file path : String) (part : Bool) : List String :=
  let own := join ("/".intercalate (file.splitOn "/").dropLast) path
  if !part && fs.all.contains (clean path) && !path.startsWith "/" then [clean path]
  else if (part || path.contains '/') && fs.all.contains own then [own]
  else if part && fs.all.contains (clean path) then [clean path]
  else if scriptFile path then
    (fs.scripts.getD (path.splitOn "/").getLast! []).filter fun s => s == clean path || s.endsWith ("/" ++ clean path)
  else []

structure Scripts where
  /-- Each script that was followed, with the first place that names it. -/
  found : List (String × Spot) := []
  /-- The files that each script names. -/
  names : Std.HashMap String (List (String × Nat)) := {}
  /-- Commands that cannot be read, with the text. -/
  unread : List (Spot × String) := []
  /-- `lake` commands of scripts outside of `.github/`. -/
  uses : List Call := []
  /-- The commands with which a workflow starts a script, whole, to run from the root of the repository. -/
  starts : List (String × Spot × String) := []

/-- Variables that the script sets to a program of Lake. That line is read where it stands. -/
private def ofLake (text : String) : List String :=
  (scriptLines text).filterMap fun (_, l) => match l.trimAsciiStart.copy.splitOn "=" with
    | v :: _ :: _ => if (commandsOf l).isEmpty then none else some ("$" ++ v)
    | _ => none

/-- What a command is called, if a part of that is in a variable and it does not end in the name of a script. -/
private def hidden (fs : Files) (file : String) (vars : List String) (c : ShellCommand) : Option String :=
  let loose (w : String) (anywhere : Bool := true) :=
    -- The shell reads no variable in single quotes, and `shell` leaves the first of them in the word.
    let open_ := (w.takeWhile (· != '\'')).copy
    (open_.startsWith "$" || anywhere && open_.contains '$') && !vars.contains w &&
    -- The script itself, or what its caller gives it, which is written where it is called.
    !(w.startsWith "$@" || w.startsWith "$*" || (w.length == 2 && (w.drop 1).all Char.isDigit)) &&
    !(pathsIn w).any fun (p, part) => (fs.find file p part).any scriptFile
  match started c.words with
  | [] => none
  | w :: ws =>
    let show_ := some (((" ".intercalate (w :: ws)).splitOn "\n").headD "")
    let given := ws.any fun a => a == "-" || a == "-c"
    let args := ws.filter (!·.startsWith "-")
    if loose w then show_
    else if ["bash", "sh", "eval", "source", ".", "python3", "lake"].contains w && !(w == "python3" && given) &&
      -- The text of a command can have a variable in it. Only its beginning says what runs.
      args.head?.any (loose · (anywhere := !given && w != "eval")) then show_
    else none

/-- The same for a command that runs in the folder `dir`. -/
private def Files.from_ (fs : Files) (dir file path : String) (part : Bool) : List String :=
  if dir != "" && !part && !path.startsWith "/" && fs.all.contains (join dir path) then [join dir path] else fs.find file path part

/-- The scripts that a step starts. One with a value that only CI knows is not whole. -/
private def Files.starts (fs : Files) (file : String) (step : Step) : List (String × Spot × String) := Id.run do
  let mut dir := step.dir
  let mut out : List (String × Spot × String) := []
  for (n, l) in scriptLines step.run do
    let (ps, next) := pieces dir l
    dir := next
    for p in ps.filter (·.sure) do
      let words : List String := p.words.dropWhile fun w => before w && !assigned w
      let script? := match words.dropWhile before with
        | w :: ws => if ["bash", "sh", "python3", "python"].contains w then ws.find? (fun (a : String) => !a.startsWith "-") else some w
        | [] => none
      let text := " ".intercalate words
      if let some [f] := (script?.bind fun w => (pathsIn w).head?).map fun (q, part) => fs.from_ p.dir file q part then
        let text := if p.dir == "" then text else s!"cd {p.dir} && {text}"
        if scriptFile f && !ciOnly text then out := out ++ [(f, ⟨file, step.line + n - 1⟩, text)]
  return out

/-- Follow every script, from these places on. -/
partial def follow (root : String) (fs : Files) (starts : List (String × Spot)) (workflows : List String) : IO Scripts := do
  let mut out : Scripts := {}
  let mut todo := starts
  -- A workflow gives its scripts, a script gives itself.
  let look (file : String) (offset : Nat) (dir text : String) (out : Scripts) : Scripts × List (String × Spot) := Id.run do
    let mut out := out
    let mut named := #[]
    for (n, l) in scriptLines text do
      for (p, part) in pathsIn l do
        for f in fs.from_ dir file p part do if f != file then named := named.push (f, n + offset)
    if !file.startsWith ".github/" && shellFile file then out := { out with uses := out.uses ++ callsOfText file false 1 "" text }
    if !file.endsWith ".py" then
      let vars := ofLake text
      for c in shell text do
        if let some t := hidden fs file vars c then out := { out with unread := out.unread ++ [(⟨file, c.line + offset⟩, t)] }
    else
      for (n, l) in scriptLines text do
        if ["\"lake\"", "'lake'", "\"lake ", "'lake "].any fun q => (l.splitOn q).length > 1 then
          out := { out with unread := out.unread ++ [(⟨file, n⟩, l.trimAscii.copy)] }
    out := { out with names := out.names.insert file (out.names.getD file [] ++ named.toList) }
    return (out, (named.toList.filter fun (f, _) => scriptFile f).map fun (f, n) => (f, ⟨file, n⟩))
  for w in workflows do
    let es := yaml (← IO.FS.readFile s!"{root}/{w}")
    out := { out with unread := out.unread ++ (es.filter (·.closed)).map fun e => (⟨w, e.line⟩, e.value) }
    for step in runsOf es do
      let (o, more) := look w (step.line - 1) step.dir step.run out
      out := { o with starts := o.starts ++ fs.starts w step }
      todo := todo ++ more
  let rec go (todo : List (String × Spot)) (seen : Std.HashSet String) (out : Scripts) : IO Scripts := do
    match todo with
    | [] => return out
    | (f, at_) :: rest =>
      if seen.contains f then go rest seen out else
      let out := { out with found := out.found ++ [(f, at_)] }
      if testFile f then go rest (seen.insert f) out else
      let (out, more) := look f 0 "" (← IO.FS.readFile s!"{root}/{f}") out
      go (rest ++ more) (seen.insert f) out
  go todo ∅ out

def ofCi (f : String) : Bool := f.startsWith ".github/" && (f.endsWith ".yml" || f.endsWith ".yaml")

/-- All files that a script names, also through others, each with the place that names it. -/
partial def Scripts.reach (s : Scripts) (from_ : List String) : List (String × Spot) :=
  go from_ (Std.HashSet.ofList from_) #[]
where
  go (todo : List String) (seen : Std.HashSet String) (out : Array (String × Spot)) : List (String × Spot) :=
    match todo with
    | [] => out.toList
    | f :: rest =>
      let new := (s.names.getD f []).filter (!seen.contains ·.1)
      let new := new.foldl (init := ([] : List (String × Nat))) (fun a x => if a.any (·.1 == x.1) then a else x :: a) |>.reverse
      go (rest ++ new.map (·.1)) (seen.insertMany (new.map (·.1))) (out ++ (new.map fun (g, n) => (g, ⟨f, n⟩)).toArray)

end Cli
