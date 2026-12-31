module

public import Cli.Word

public section

/-!
# The commands of one line, with their words as they are written
-/

namespace Cli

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
structure Piece where
  dir : String
  words : List String
  /-- Whether it is a command for sure. A text in quotes can be one, or only speak of one. -/
  sure : Bool := true

/-- `cd` in one command holds for those after it, up to the end of its `( )`. The last folder is given too. A file that
a command writes to is left out, since only CI wants it. -/
partial def pieces (dir line : String) (sure : Bool := true) : List Piece × String := Id.run do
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
      let ws := words.toList.dropWhile fun w => w != "cd" && w != "pushd"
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
  if let [_, d] := words.toList.dropWhile (fun w => w != "cd" && w != "pushd") then dir := folder dir d
  -- A command can stand in quotes, as in `bash -c "lake build"`.
  return ((out.toList ++ inner.toList.flatMap fun (i, runs) => (pieces dir i runs).1).filter (!·.words.isEmpty), dir)

/-- The folders after a line that ends in `next`. The first is where the next line runs, and `popd` goes back to the one behind it. -/
def after (dirs : List String) (line next : String) : List String :=
  let has (w : String) := (((line.replace ";" " ").replace "&" " ").splitOn " ").contains w
  match has "pushd", has "popd", dirs with
  | true, false, _ => next :: dirs
  | false, true, _ :: d :: ds => d :: ds
  | true, true, _ => dirs
  | _, _, _ :: ds => next :: ds
  | _, _, [] => [next]

end Cli
