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

end Cli
