module

public import Cli.Word
meta import Cli.Word

public section

/-!
# As much of YAML as a workflow uses
-/

namespace Cli

/-- A value of a YAML file. -/
structure Entry where
  /-- Where its text starts. -/
  line : Nat
  /-- The keys to it, the inner one first. An item of a list has a key of its own, such as `-6`. -/
  path : List String
  value : String
  deriving BEq, Repr, Inhabited

/-- A value on the line of its key or below it, without its quotes and without a comment behind it. -/
private def scalar (s : String) : String :=
  match s.toList with
  | '"' :: cs => (double [] cs).getD s
  | '\'' :: cs => (single [] cs).getD s
  | _ => (s.splitOn " #").headD "" |>.trimAscii.copy
where
  ends (out cs : List Char) : Option String :=
    let rest := (String.ofList cs).trimAscii.copy
    if rest == "" || rest.startsWith "#" then some (String.ofList out.reverse) else none
  double (out : List Char) : List Char → Option String
    | '\\' :: c :: cs => double ((if c == 'n' then '\n' else if c == 't' then '\t' else c) :: out) cs
    | '"' :: cs => ends out cs
    | c :: cs => double (c :: out) cs
    | [] => none
  single (out : List Char) : List Char → Option String
    | '\'' :: '\'' :: cs => single ('\'' :: out) cs
    | '\'' :: cs => ends out cs
    | c :: cs => single (c :: out) cs
    | [] => none

/-- The lines of a `>` or of a plain value as one. An empty line is a line end, and in a `>` a line that is deeper than the first
one stays a line. -/
private def fold (block : Bool) (text : String) : String :=
  let ls := (text.splitOn "\n").dropWhile (·.trimAscii.isEmpty)
  let indent (l : String) := l.length - l.trimAsciiStart.copy.length
  let base := (ls.head?.map indent).getD 0
  let apart (l : String) := l.trimAscii.isEmpty || block && indent l > base
  let (out, _) := ls.foldl (init := ("", none)) fun (out, last) l =>
    let now := l.trimAscii.copy
    match last with
    | none => (now, some l)
    | some p => (out ++ (if now == "" then "" else if apart l || apart p then "\n" else " ") ++ now, some l)
  out

/-- Only as much of YAML as a workflow uses. A value in `{ }` stays one text. -/
def yaml (text : String) : List Entry := Id.run do
  let indent (l : String) := l.length - l.trimAsciiStart.copy.length
  let mut out := #[]
  let mut keys : List (Nat × String) := []
  -- A value that goes on in the lines below its key. Those of `>` and of a plain one are one line.
  let mut open_ : Option (Nat × Bool × Bool × Entry) := none
  let done (folded plain : Bool) (e : Entry) : Entry :=
    let value := if folded then fold (!plain) e.value else e.value
    { e with value := if plain then scalar value else value }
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

#guard (yaml "a: b  # c\nd: \"e \\\"f\\\"\" # g\nh: 'it''s'\ni: >\n  j\n  k\n\n  l\n    m\n").map (·.value) == ["b", "e \"f\"", "it's", "j k\nl\nm"]

end Cli
