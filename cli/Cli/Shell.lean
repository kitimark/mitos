module

public import Init.Data.String

public section

/-!
# The commands of a shell script

Only as much of the language as it takes to see where a command starts: quotes, `$( )`, here-documents, tests and
`case`. A command whose name is in a variable is a place that nobody can read without running it.
-/

namespace Cli

/-- One command, with its words as they are written and without quotes. -/
structure ShellCommand where
  line : Nat
  words : List String
  deriving BEq, Repr, Inhabited

/-- A command list that is open: the script itself, a `( )`, a `$( )` or the elements of an array. -/
private structure Frame where
  subst : Bool := false
  list : Bool := false
  words : Array String := #[]
  word : String := ""
  /-- Whether a word has begun. An empty one in quotes is a word too. -/
  begun : Bool := false
  quoted : Bool := false
  test : Bool := false
  drop : Bool := false
  line : Nat := 0
  deriving Inhabited

private def keywords : List String := ["if", "then", "elif", "else", "fi", "while", "until", "do", "done", "!", "{", "}", "esac", "time"]

private def assigns (w : String) : Bool :=
  match w.splitOn "=" with
  | n :: _ :: _ => n != "" && n.all fun (c : Char) => c.isAlphanum || "_[]+".contains c
  | _ => false

private def Frame.push (f : Frame) (line : Nat) : Frame :=
  if !f.begun then f else
  let g := { f with word := "", begun := false, drop := false }
  if f.drop || f.list then g
  else if f.test then { g with test := f.word != "]]" }
  else if f.words.isEmpty then
    if f.word == "[[" then { g with test := true }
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

/-- The words of the command that really runs, without `timeout 60` or `env -i A=1` before it. `command -v` runs none. -/
def started (words : List String) : List String :=
  go words.length words
where
  go : Nat → List String → List String
    | n + 1, w :: ws => match starters.lookup w with
      | none => w :: ws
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
#guard started ["command", "-v", "$x"] == [] && started ["exec"] == [] && started ["lake", "build"] == ["lake", "build"]

def shell (text : String) : List ShellCommand := Id.run do
  let cs := text.toList.toArray
  let at_ (i : Nat) : Char := cs.getD i '\n'
  let mut out : Array ShellCommand := #[]
  let mut stack : List Frame := []
  let mut f : Frame := {}
  let mut i := 0
  let mut line := 1
  let mut here : List String := []
  for _ in [0:cs.size] do
    if i ≥ cs.size then break
    let c := at_ i
    let next := at_ (i + 1)
    if c == '\\' then
      if next == '\n' then line := line + 1 else f := f.add (String.singleton next)
      i := i + 2
    else if c == '$' && next == '(' && at_ (i + 2) == '(' then
      -- Arithmetic runs nothing.
      let mut j := i + 3
      for _ in [j:cs.size] do
        if at_ j == ')' && at_ (j + 1) == ')' then break
        if at_ j == '\n' then line := line + 1
        j := j + 1
      f := f.add "$0"
      i := j + 2
    else if c == '$' && next == '(' then
      stack := f :: stack
      f := { subst := true }
      i := i + 2
    else if c == '$' && next == '{' then
      let mut j := i + 2
      let mut depth := 1
      let mut s := "${"
      for _ in [j:cs.size] do
        if depth == 0 then break
        let d := at_ j
        if d == '{' then depth := depth + 1
        if d == '}' then depth := depth - 1
        if d == '\n' then line := line + 1
        s := s.push d
        j := j + 1
      f := f.add s
      i := j
    else if c == '"' then
      f := { f with quoted := !f.quoted, begun := true }
      i := i + 1
    else if f.quoted then
      if c == '\n' then line := line + 1
      f := f.add (String.singleton c)
      i := i + 1
    else if c == '\'' then
      let mut j := i + 1
      let mut s := "'"
      for _ in [j:cs.size] do
        if at_ j == '\'' then break
        if at_ j == '\n' then line := line + 1
        s := s.push (at_ j)
        j := j + 1
      f := f.add s
      i := j + 1
    else if c == '#' && !f.begun then
      let mut j := i
      for _ in [j:cs.size] do
        if at_ j == '\n' then break
        j := j + 1
      i := j
    else if c == '(' && f.word.endsWith "=" then
      stack := { f with word := f.word ++ "()" } :: stack
      f := { list := true }
      i := i + 1
    else if c == '(' && next == '(' then
      let mut j := i + 2
      for _ in [j:cs.size] do
        if at_ j == ')' && at_ (j + 1) == ')' then break
        if at_ j == '\n' then line := line + 1
        j := j + 1
      i := j + 2
    else if c == '(' && !f.test then
      stack := { (f.push line) with words := #[], drop := false } :: stack
      f := {}
      i := i + 1
    else if c == ')' && !f.test then
      match stack with
      | up :: rest =>
        f := f.push line
        if !f.words.isEmpty then out := out.push ⟨f.line, f.words.toList⟩
        stack := rest
        f := if f.subst then up.add "$()" else up
      | [] => f := {} -- the end of a pattern of `case`
      i := i + 1
    else if c == '\n' || c == ';' || c == '|' || (c == '&' && at_ (i - 1) != '>' && next != '>') then
      f := f.push line
      if !f.test then
        if !f.words.isEmpty then out := out.push ⟨f.line, f.words.toList⟩
        f := { f with words := #[] }
      i := i + 1
      f := { f with drop := false }
      if c == '\n' then
        line := line + 1
        for stop in here do
          for _ in [i:cs.size] do
            let mut j := i
            let mut l := ""
            for _ in [j:cs.size] do
              if at_ j == '\n' then break
              l := l.push (at_ j)
              j := j + 1
            i := j + 1
            line := line + 1
            if l.trimAscii == stop || i ≥ cs.size then break
        here := []
    else if c == '<' && next == '<' && at_ (i + 2) != '<' && !f.test then
      let mut j := i + 2
      let mut s := ""
      for _ in [j:cs.size] do
        if at_ j == '-' || at_ j == ' ' then j := j + 1 else break
      for _ in [j:cs.size] do
        let d := at_ j
        if d.isWhitespace || ";|&)<>".contains d then break
        unless "'\"\\".contains d do s := s.push d
        j := j + 1
      f := f.push line
      here := here ++ [s]
      i := j
    else if (c == '<' || c == '>') && !f.test then
      -- A number before it is the number of a stream.
      f := if f.word.all Char.isDigit then { f with word := "", begun := false } else f.push line
      f := { f with drop := true }
      let mut j := i + 1
      for _ in [j:cs.size] do
        if ">&<|".contains (at_ j) then j := j + 1 else break
      i := j
    else if c.isWhitespace then
      f := f.push line
      i := i + 1
    else
      f := f.add (String.singleton c)
      i := i + 1
  f := f.push line
  if !f.words.isEmpty then out := out.push ⟨f.line, f.words.toList⟩
  return out.toList

#guard shell "a b; c \"d e\" # f\nX=1 g $(h i) > j 2>&1" == [⟨1, ["a", "b"]⟩, ⟨1, ["c", "d e"]⟩, ⟨2, ["h", "i"]⟩, ⟨2, ["g", "$()"]⟩]
#guard shell "if [[ $a == \"$b\" && $c ]]; then \"$d/e\" f; fi" == [⟨1, ["$d/e", "f"]⟩]
#guard shell "cat <<'E' | a\n$x y\nE\n$z" == [⟨1, ["cat"]⟩, ⟨1, ["a"]⟩, ⟨4, ["$z"]⟩]
#guard shell "read x < <(a b)\nc d" == [⟨1, ["a", "b"]⟩, ⟨2, ["c", "d"]⟩]
#guard shell "case $a in\n  \"$b\") c ;;\nesac" == [⟨1, ["case", "$a", "in"]⟩, ⟨2, ["c"]⟩]
#guard shell "x=(\"$a\" b)\nf() { g \\\n  h; }\ni" == [⟨2, ["g", "h"]⟩, ⟨4, ["i"]⟩]
#guard shell "awk '$1 { print }' f\necho $((a + 1)) ${b:-c d}" == [⟨1, ["awk", "'$1 { print }", "f"]⟩, ⟨2, ["echo", "$0", "${b:-c d}"]⟩]
#guard shell "function f { $X run; }" == [⟨1, ["$X", "run"]⟩]
#guard shell "echo \"$(a \"$b\")\" && ${c}" == [⟨1, ["a", "$b"]⟩, ⟨1, ["echo", "$()"]⟩, ⟨1, ["${c}"]⟩]

end Cli
