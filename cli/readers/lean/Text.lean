import Lean

/-! # The text of a source: its comments, its commands and its words -/

set_option autoImplicit false

open Lean

/-- A source without its comments, with everything that is left at its place. Each `"` that is left starts or ends a text. A name
in `«»` can have any of these signs in it. The code in `s!"{x}"` is read as code. Without the `!` nothing says whether a text has code
in it. If a comment starts in a line behind such a text, it could be a part of a text, so its words stay. -/
def bare (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let at_ (i : Nat) := cs.getD i ' '
  let mut out : Array Char := #[]
  let mut depth := 0
  -- In a text: the number of `#` that end it, or none if a backslash can hide its end. The second part says whether it has code.
  let mut quoted : Option (Option Nat × Bool) := none
  -- The texts around the code that is read, each with the brackets that are open in it.
  let mut around : List Nat := []
  let mut doubt := false
  let mut keep := false
  let mut i := 0
  while i < cs.size do
    let c := at_ i
    let next := at_ (i + 1)
    let mut step := 1
    -- What is left of the signs from `i` on. The rest of `step` is space.
    let mut left : Array Char := #[]
    if c == '\n' then
      left := #[c]
      if depth == 0 then (doubt, keep) := (false, false)
    else if depth > 0 then
      if c == '-' && next == '/' then (depth, step) := (depth - 1, 2)
      else if c == '/' && next == '-' then (depth, step) := (depth + 1, 2)
      else if keep && c != '"' then left := #[c]
    else match quoted with
      | some (none, code) =>
        if c == '\\' && next != '\n' then step := 2
        else if code && c == '{' then
          left := #[c]
          around := 0 :: around
          quoted := none
        else
          left := #[c]
          if c == '{' then doubt := true
          if c == '"' then quoted := none
      | some (some n, _) =>
        if c == '"' then
          if (List.range n).all fun k => at_ (i + 1 + k) == '#' then
            left := #[c]
            quoted := none
            step := n + 1
        else left := #[c]
      | none =>
        if c == '«' then
          while i + step < cs.size && at_ (i + step) != '»' && at_ (i + step) != '\n' do step := step + 1
          left := (cs.extract i (i + step)).map fun c => if c == '"' then ' ' else c
        else if c == '/' && next == '-' then
          (depth, step, keep) := (1, 2, doubt)
        else if c == '-' && next == '-' then
          while i + step < cs.size && at_ (i + step) != '\n' do step := step + 1
          if doubt then left := (cs.extract i (i + step)).map fun c => if c == '"' || c == '-' then ' ' else c
        else if c == '\'' && !(i > 0 && isIdRest (at_ (i - 1))) && (next == '\\' || at_ (i + 2) == '\'') then
          -- A letter such as `'{'` or `'\u{41}'`. In `f'` the sign is a part of the name.
          step := 3
          while i + step ≤ cs.size && step < 12 && at_ (i + step - 1) != '\'' do step := step + 1
        else
          left := #[c]
          match around with
          | open_ :: more =>
            if c == '{' then around := (open_ + 1) :: more
            if c == '}' then
              if open_ == 0 then
                around := more
                quoted := some (none, true)
              else around := (open_ - 1) :: more
          | [] => pure ()
          if c == '"' then
            let mut n := 0
            while n < i && at_ (i - 1 - n) == '#' do n := n + 1
            let raw := i > n && at_ (i - 1 - n) == 'r' && !(i > n + 1 && ((at_ (i - 2 - n)).isAlphanum || at_ (i - 2 - n) == '_'))
            quoted := some (if raw then some n else none, i > 1 && at_ (i - 1) == '!' && (at_ (i - 2)).isAlphanum)
    for c in left do out := out.push c
    for _ in [left.size:step] do out := out.push ' '
    i := i + step
  return String.ofList out.toList

/-- A command without its texts. If one of them has a `{`, all count, because it can have code in it, as in `s!"{x}"`. -/
def codeOf (command : String) : String :=
  let parts := (command.splitOn "\"").zipIdx
  let code := parts.any fun (t, i) => i % 2 == 1 && t.contains '{'
  " ".intercalate ((parts.filter fun (_, i) => code || i % 2 == 0).map (·.1))

/-- The parts of each name in a command, without the dots. -/
def wordsOf (command : String) : List String :=
  let text := codeOf command
  -- `!` and `'` can be in a name and cannot start one: `!done` is `done` after a sign.
  ((text.split fun c => !isIdRest c).toList.map fun w => (w.dropWhile fun c => !isIdFirst c && !c.isDigit).copy).filter (· != "")

/-- Whether a source without its comments has an `example`, or a command such as `#guard`, at any place outside of a text.
`#[1]` is an array. -/
def checksOnly (source : String) : Bool :=
  let code := " ".intercalate (((source.splitOn "\"").zipIdx.filter (·.2 % 2 == 0)).map (·.1))
  (code.split fun c => !isIdRest c && c != '.').toList.any (·.copy == "example") ||
    ((code.splitOn "#").drop 1).any fun t => (t.take 1).copy.any Char.isAlpha

/-- Each command with the number of its first line. A line at the margin starts one. -/
def commandsOf (lines : Array String) : Array (Nat × String) := Id.run do
  let mut out := #[]
  let mut block := #[]
  let mut start := 1
  let mut quoted := false
  for (l, i) in (lines.push "end").zipIdx 1 do
    if (!l.isEmpty && !l.startsWith " " && !quoted) || i > lines.size then
      if !block.isEmpty then out := out.push (start, "\n".intercalate block.toList)
      block := #[]
      start := i
    block := block.push l
    if (l.splitOn "\"").length % 2 == 0 then quoted := !quoted
  return out

/-- What a declaration quotes: a name such as `` `f ``, or each word of a syntax, which can be anything. -/
def quotedIn (command : String) : List String := Id.run do
  if !command.contains '`' && (command.splitOn "q(").length == 1 then return []
  -- With code in a text, all of it counts, and the quotes say where a text ends.
  let texts := (command.splitOn "\"").zipIdx.filter (·.2 % 2 == 1)
  let cs := ((if texts.any (·.1.contains '{') then command else codeOf command).replace "q(" "`(").toList.toArray
  let mut out := []
  for i in [0:cs.size] do
    if cs[i]! == '`' then
      let mut inside := ""
      if cs[i + 1]? == some '(' then
        -- Up to the bracket that ends it. One in a text does not count.
        let mut depth := 0
        let mut inText := false
        for j in [i + 1:cs.size] do
          let c := cs[j]!
          if c == '"' then inText := !inText
          if !inText then depth := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
          inside := inside.push c
          if depth == 0 then break
      else
        for j in [i + 1:cs.size] do
          unless isIdRest cs[j]! || cs[j]! == '.' do break
          inside := inside.push cs[j]!
      out := wordsOf inside ++ out
  return out

/-- The words of the commands of a source without its comments. -/
def wordsIn (code : String) (which : String → Bool := fun _ => true) : List String :=
  (((commandsOf (code.splitOn "\n").toArray).toList.map (·.2)).filter which).flatMap wordsOf

/-- The first word of a declaration behind its attributes and modifiers, such as `theorem`. -/
def keywordOf (text : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  let mut before := ' '
  for c in text.toList do
    if depth > 0 then depth := if c == '[' then depth + 1 else if c == ']' then depth - 1 else depth
    else if c == '[' && before == '@' then (depth, out) := (1, (out.dropEnd 1).copy)
    else out := out.push c
    before := c
  let words := (out.split Char.isWhitespace).toList.map (·.copy)
  return (words.dropWhile ["", "private", "protected", "public", "meta", "noncomputable", "partial", "unsafe", "nonrec"].contains).headD ""

/-- The parts of a command that can start another one: its lines, and what stands behind `open A in`. -/
def startsIn (command : String) : List String :=
  (command.splitOn "\n").flatMap fun l => l :: (l.splitOn " in ").drop 1

def firstWord (text : String) : String := (text.trimAscii.copy.split Char.isWhitespace).toList.head?.elim "" (·.copy)

def has (s part : String) : Bool := (s.splitOn part).length > 1
