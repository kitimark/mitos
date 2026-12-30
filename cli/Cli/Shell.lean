module

public import Cli.Lex
meta import Cli.Lex

public section

/-!
# The commands of a shell script

`Cli.Lex` cuts the text into signs, and here they become commands. What nobody can read without running it is given too, so that
an answer can open: a sign with no end, and what comes after a `case` in a `$( )`.
-/

namespace Cli

/-- One command, with its words as they are written and without quotes. -/
structure ShellCommand where
  line : Nat
  words : List String
  deriving BEq, Repr, Inhabited

/-- A command list that is open: the script itself, a `( )`, a `$( )` or the elements of an array. -/
private structure Frame where
  list : Bool := false
  words : Array String := #[]
  word : String := ""
  /-- Whether a word has begun. An empty one in quotes is a word too. -/
  begun : Bool := false
  test : Bool := false
  drop : Bool := false
  line : Nat := 0
  /-- How many `case` have no `esac` yet. -/
  cases : Nat := 0
  /-- What it stands for in the word around it. None if it is no part of a word, as in `( )`. -/
  shows : Option String := none
  deriving Inhabited

private def keywords : List String := ["if", "then", "elif", "else", "fi", "while", "until", "do", "done", "!", "{", "}", "time"]

private def assigns (w : String) : Bool :=
  match w.splitOn "=" with
  | n :: _ :: _ => n != "" && n.all fun (c : Char) => c.isAlphanum || "_[]+".contains c
  | _ => false

/-- `sort < a.txt` reads that file as `sort a.txt` does, so its words are `sort`, `<` and `a.txt`. -/
private def Frame.reads (f : Frame) : Bool := f.words.back? == some "<"

/-- Without a `<` at the end that no name came after, as in `read x < <(a b)`. -/
private def Frame.shut (f : Frame) : Frame := if f.reads then { f with words := f.words.pop } else f

private def Frame.push (f : Frame) (line : Nat) : Frame :=
  if !f.begun then f else
  let g := { f with word := "", begun := false, drop := false }
  if f.drop || f.list then g
  else if f.test then { g with test := f.word != "]]", words := f.words.push f.word }
  else if f.words.isEmpty then
    if f.word == "[[" then { g with test := true, words := #["[["], line }
    else if f.word == "esac" then { g with cases := f.cases - 1 }
    -- The next word is the name of what it defines.
    else if f.word == "function" then { g with drop := true }
    else if keywords.contains f.word || assigns f.word then g
    else { g with words := #[f.word], line }
  else { g with words := f.words.push f.word }

private def Frame.add (f : Frame) (s : String) : Frame := { f with word := f.word ++ s, begun := true }

/-- Programs that start the command after them, with their options that take a value. -/
private def starters : List (String × List String) := [("exec", ["-a"]), ("command", []), ("builtin", []), ("nohup", []), ("setsid", []),
  ("env", ["-u", "-C"]), ("sudo", ["-u", "-g"]), ("nice", ["-n"]), ("stdbuf", ["-i", "-o", "-e"]), ("timeout", ["-k", "-s"]),
  ("xargs", ["-a", "-d", "-E", "-I", "-L", "-n", "-P", "-s"])]

/-- The words of the command that really runs, without `timeout 60`, `env -i A=1` or `elan run v4.1.0` before it. `command -v` runs none. -/
def started (words : List String) : List String :=
  go words.length words
where
  go : Nat → List String → List String
    | n + 1, w :: ws => match starters.lookup w with
      | none =>
        -- The first word that is no option is the version.
        if (w == "elan" || w == "rustup") && ws.head? == some "run" then go n ((ws.drop 1).dropWhile (·.startsWith "-") |>.drop 1) else w :: ws
      | some valued =>
        if w == "command" && (ws.head? == some "-v" || ws.head? == some "-V") then [] else
        let rest := options valued ws
        go n (if w == "timeout" then rest.drop 1 else rest)
    | _, ws => ws
  options (valued : List String) : List String → List String
    | [] => []
    | [w] => if w.startsWith "-" || assigns w then [] else [w]
    | w :: v :: ws =>
      if valued.contains w then options valued ws
      else if w.startsWith "-" || assigns w then options valued (v :: ws) else w :: v :: ws

#guard started ["timeout", "-k", "5", "$limit", "$self", "one"] == ["$self", "one"]
#guard started ["env", "-i", "-u", "X", "A=1", "nice", "$X", "run"] == ["$X", "run"]
#guard started ["elan", "run", "--install", "v4.1.0", "lean", "T.lean"] == ["lean", "T.lean"] && started ["elan", "which", "lean"] == ["elan", "which", "lean"]
#guard started ["command", "-v", "$x"] == [] && started ["exec"] == [] && started ["lake", "build"] == ["lake", "build"]

/-- The text that a shell gets as an argument, as in `bash -ec "…"`, `eval "…"` and `trap "…" EXIT`. -/
def ShellCommand.text? (c : ShellCommand) : Option String := match started c.words with
  | "eval" :: ws => if ws.isEmpty then none else some (" ".intercalate (ws.map bare))
  -- `trap - EXIT` and `trap "" INT` take one back.
  | "trap" :: t :: _ :: _ => if t.startsWith "-" || t == "" || t == "'" then none else some (bare t)
  | w :: ws => if !shells.contains ((w.splitOn "/").getLast!) then none else
    match ws.dropWhile fun a => !(a.startsWith "-" && !a.startsWith "--" && a.endsWith "c") with
    | _ :: t :: _ => some (bare t)
    | _ => none
  | [] => none
where
  shells : List String := ["bash", "sh", "zsh", "dash", "ksh"]
  /-- A word in single quotes still has the first of them. -/
  bare (t : String) : String := ((t.dropPrefix? "'").map (·.copy)).getD t

#guard (ShellCommand.mk 1 ["bash", "-euo", "pipefail", "-c", "a b", "x"]).text? == some "a b" && (ShellCommand.mk 1 ["sh", "a.sh", "b"]).text? == none

private structure Reading where
  line : Nat := 1
  f : Frame := {}
  /-- What is around it, with the line where each began. -/
  up : List (Frame × Nat) := []
  out : Array ShellCommand := #[]
  /-- What nobody can read, with its line. -/
  lost : Array (Nat × String) := #[]
  /-- Words with a `|` after them, inside of a `case`. They are its patterns if a `)` comes, and else commands. -/
  held : Array ShellCommand := #[]
  /-- The last command, if it is a shell that gets its script from a here-document. -/
  script : Bool := false

private def firstLine (s : String) : String := (((s.splitOn "\n").find? (!·.trimAscii.isEmpty)).getD "").trimAscii.copy

/-- The command that is open ends here. -/
private def Reading.flush (r : Reading) : Reading :=
  let f := (r.f.push r.line).shut
  if f.test then { r with f } else
  if f.words.isEmpty then { r with f := { f with drop := false } } else
  let words := f.words.toList
  let script := match started words with
    | w :: ws => ["bash", "sh"].contains w && ws.all fun a => a.startsWith "-" && a != "-c"
    | [] => false
  { r with out := (r.out ++ r.held).push ⟨f.line, words⟩, held := #[], script, f := { f with words := #[], drop := false, cases := if words.head? == some "case" then f.cases + 1 else f.cases } }

private def Reading.enter (r : Reading) (f up : Frame) : Reading := { r with f, up := (up, r.line) :: r.up }

private def Reading.leave (r : Reading) : Reading :=
  match r.up with
  | [] => { r with f := { cases := r.f.cases }, held := #[] } -- the end of a pattern of `case`
  | (up, line) :: rest =>
    let r := r.flush
    -- The `)` was the end of a pattern, and what comes after it is read as if it were behind the `( )`.
    let lost := if r.f.cases > 0 then r.lost.push (line, "case … in ( )") else r.lost
    { r with lost, up := rest, f := match r.f.shows with | some s => up.add s | none => up }

/-- One sign. `inner` reads a text of its own, from this line on. -/
private def Reading.step (inner : Lex.State → Nat → String → Array ShellCommand × Array (Nat × String)) (r : Reading) (t : Lex.Token) : Reading :=
  let raw := String.ofList t.raw
  let within := t.inside.head?
  let r' : Reading := match t.kind with
    | .text => if raw == "\\\n" then r else { r with f := r.f.add (if raw.startsWith "\\" then (raw.drop 1).copy else raw) }
    | .single => { r with f := r.f.add ((if raw.startsWith "$" then (raw.drop 1).copy else raw).dropEnd 1).copy }
    | .comment => r
    | .blank => { r with f := r.f.push r.line }
    | .sep =>
      let f := r.f.push r.line
      if raw == "|" && f.cases > 0 && r.up.isEmpty && !f.test && f.words.size == 1 then
        { r with held := r.held.push ⟨f.line, f.words.toList⟩, f := { f with words := #[], drop := false } }
      else r.flush
    | .opens .quote => { r with f := { r.f with begun := true } }
    | .opens .brace => { r with f := r.f.add "${" }
    | .opens .subst | .opens .tick => r.enter { shows := some "$()" } r.f
    -- Its words are nothing to run, but a `$( )` in it is.
    | .opens .arith => r.enter { list := true, shows := if raw.startsWith "$" then some "$0" else none } r.f
    | .opens .group | .opens .body => r
    | .opens .paren =>
      if r.f.test then { r with f := r.f.add "(" }
      else if r.f.word.endsWith "=" then r.enter { list := true, shows := some "()" } r.f
      -- `<( )` stands for the name of a file.
      else if r.f.drop || r.f.reads then r.enter { shows := some "" } { r.f.shut with drop := true }
      else r.enter {} { r.f.push r.line with words := #[], drop := false }
    | .closes => match within with
      | some .quote | some .group | some .body => r
      | some .brace => { r with f := r.f.add "}" }
      | _ => if r.f.test then { r with f := r.f.add ")" } else r.leave
    | .redirect =>
      if r.f.test then { r with f := r.f.add raw } else
      -- A number before it is the number of a stream.
      let f := if r.f.word.all Char.isDigit then { r.f with word := "", begun := false } else r.f.push r.line
      -- The name of a here-document is a part of the sign.
      if raw == "<" && !f.words.isEmpty && !f.list then { r with f := { f.shut with words := f.shut.words.push "<" } }
      else { r with f := { f.shut with drop := !(raw.startsWith "<<" && !raw.startsWith "<<<") } }
    | .here h =>
      let r := r.flush
      let body := (raw.drop 1).copy
      let (out, lost) := if r.script then inner {} (r.line + 1) body
        else if h.expands then inner { opened := [.body] } (r.line + 1) body else (#[], #[])
      { r with out := r.out ++ out, lost := r.lost ++ lost }
    | .lost => { r with lost := r.lost.push (r.line, firstLine raw) }
  { r' with line := r.line + t.raw.count '\n' }

/-- `depth` is how many here-documents can be in each other. -/
private def readShell (depth : Nat) (s : Lex.State) (line : Nat) (text : String) : Array ShellCommand × Array (Nat × String) :=
  match depth with
  | 0 => (#[], #[(line, firstLine text)])
  | depth + 1 =>
    let (ts, e) := Lex.lex s false #[] text.toList
    -- The text of a here-document is no command itself.
    let r : Reading := { line, f := { list := !s.opened.isEmpty } }
    let r := (ts.foldl (Reading.step (readShell depth)) r).flush
    let open_ := if e.opened == s.opened then [] else [(((r.up.head?.map (·.2)).getD line), "what has no end")]
    (r.out ++ r.held, r.lost ++ open_.toArray ++ (e.waits.map fun h => (r.line, s!"<<{h.stop}")).toArray)

/-- The commands of a script, and what nobody can read in it, with its line. -/
def shellAll (text : String) : List ShellCommand × List (Nat × String) :=
  let (out, lost) := readShell 8 {} 1 text
  (out.toList, lost.toList)

def shell (text : String) : List ShellCommand := (shellAll text).1

/-- These commands, and those in the text that one of them gives to a shell. `depth` is how many texts can be in each other. -/
def withTexts (depth : Nat) (cs : List ShellCommand) : List ShellCommand :=
  match depth with
  | 0 => cs
  | depth + 1 => cs.flatMap fun c => c :: match c.text? with
    | some t => (withTexts depth (shell t)).map ({ · with line := c.line })
    | none => []

/-- What nobody can read in these texts. -/
def lostTexts (depth : Nat) (cs : List ShellCommand) : List (Nat × String) :=
  cs.flatMap fun c => match c.text?, depth with
    | none, _ => []
    | some t, 0 => [(c.line, firstLine t)]
    | some t, depth + 1 => let (inner, lost) := shellAll t; (lost ++ lostTexts depth inner).map fun (_, t) => (c.line, t)

/-- Whether a text runs no command at all: it is empty, a comment, or only sets a variable. The same for `bash -c ''`. -/
def runsNothing (text : String) : Bool := go 8 text
where
  go : Nat → String → Bool
    | 0, _ => false
    | n + 1, text =>
      let (cs, lost) := shellAll text
      -- `(( … ))` has no words of a command, and it can fail.
      lost.isEmpty && (text.splitOn "((").length == 1 && cs.all fun c => c.text?.any (go n)

#guard ["", " \n", "# lake build", "A=1", "bash -c ''", "eval '# x'", "\n# a\n\n# b\n"].all runsNothing
#guard ["true", ":", "lake build # x", "a=$(lake build)", "((0))", "bash -c 'a'", "'", "bash a.sh", "(a)", "! a", "[[ a ]]"].all (!runsNothing ·)

/-- The functions that a script defines. -/
def functionsOf (text : String) : List String :=
  let last (s : String) := ((((s.splitOn "\n").getLast!).splitOn " ").filter (· != "")).getLast?
  ((text.splitOn "()").dropLast.filterMap last) ++ ((text.splitOn "function ").drop 1).map fun s => (s.takeWhile fun (c : Char) => !c.isWhitespace && c != '(').copy

#guard functionsOf "f() { a; }\nfunction g { b; }\n  h () {\n c\n}" == ["f", "h", "g"]
#guard (withTexts 3 (shell "trap 'a b' EXIT; trap - EXIT; trap '' INT; trap f INT TERM")).map (·.words.headD "") == ["trap", "a", "trap", "trap", "trap", "f"]
#guard lostTexts 3 (shell "bash -c 'a $(case b in b) c ;; esac)'") != [] && lostTexts 3 (shell "bash -c 'a b'") == []

/-- None of them gets lost. -/
theorem withTexts_all {c : ShellCommand} : ∀ {depth : Nat} {cs : List ShellCommand}, c ∈ cs → c ∈ withTexts depth cs
  | 0, _, h => h
  | _ + 1, _, h => List.mem_flatMap.2 ⟨c, h, List.mem_cons_self⟩

#guard (withTexts 3 (shell "bash -c \"sh -c 'a b' && c\"")).map (·.words.headD "") == ["bash", "sh", "a", "c"]

#guard shell "a b; c \"d e\" # f\nX=1 g $(h i) > j 2>&1" == [⟨1, ["a", "b"]⟩, ⟨1, ["c", "d e"]⟩, ⟨2, ["h", "i"]⟩, ⟨2, ["g", "$()"]⟩]
#guard shell "if [[ $a == \"$b\" && $c ]]; then \"$d/e\" f; fi" == [⟨1, ["[[", "$a", "==", "$b", "$c", "]]"]⟩, ⟨1, ["$d/e", "f"]⟩]
#guard shell "cat <<'E' | a\n$x y\nE\n$z" == [⟨1, ["cat"]⟩, ⟨1, ["a"]⟩, ⟨4, ["$z"]⟩]
#guard shell "sort < a.txt | b 2> c < \"$d\"\nwhile read l; do e; done < f\ng < $(h)" ==
  [⟨1, ["sort", "<", "a.txt"]⟩, ⟨1, ["b", "<", "$d"]⟩, ⟨2, ["read", "l"]⟩, ⟨2, ["e"]⟩, ⟨3, ["h"]⟩, ⟨3, ["g", "<", "$()"]⟩]
#guard shell "read x < <(a b)\nc d" == [⟨1, ["a", "b"]⟩, ⟨1, ["read", "x"]⟩, ⟨2, ["c", "d"]⟩]
#guard shell "case $a in\n  \"$b\") c ;;\nesac" == [⟨1, ["case", "$a", "in"]⟩, ⟨2, ["c"]⟩]
#guard shell "case $a in\n  b | c) d | e ;;\n  f|g|h) i;;\nesac" == [⟨1, ["case", "$a", "in"]⟩, ⟨2, ["d"]⟩, ⟨2, ["e"]⟩, ⟨3, ["i"]⟩]
#guard shell "x=(\"$a\" b)\nf() { g \\\n  h; }\ni" == [⟨2, ["g", "h"]⟩, ⟨4, ["i"]⟩]
#guard shell "awk '$1 { print }' f\necho $((a + 1)) ${b:-c d}" == [⟨1, ["awk", "'$1 { print }", "f"]⟩, ⟨2, ["echo", "$0", "${b:-c d}"]⟩]
#guard shell "function f { $X run; }" == [⟨1, ["$X", "run"]⟩]
#guard shell "echo \"$(a \"$b\")\" && ${c}" == [⟨1, ["a", "$b"]⟩, ⟨1, ["echo", "$()"]⟩, ⟨1, ["${c}"]⟩]
-- Each of these once hid the command that comes last.
#guard ["a=${b#\"{\"}\n$X run", "a=$'it\\'s'\n$X run", "`$X run`", "a \"${b:-$($X run)}\"", "a $(( $($X run) + (1 + 2) ))", "cat <<E\n'$($X run)\"\nE",
  "bash -s <<'E'\n$X run\nE", "cat <<-E\n\tx\n\tE\n$X run", "a \"${b:-it's}\"\n$X run", "a &> b\n$X run"].all fun t =>
    (shell t).any (·.words == ["$X", "run"]) && (shellAll t).2 == []
-- And here nobody knows.
#guard ["a=$((b; c) | d)\n$X run", "a $(case b in b) $X run ;; esac)", "a 'b", "a \"b", "cat <<E\nx", "a $(b"].all fun t => !(shellAll t).2.isEmpty

end Cli
