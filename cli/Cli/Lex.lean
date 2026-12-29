module

public import Init.Data.String
public import Init.Data.List.Count
import all Init.Data.List.Count

public section

/-!
# The signs of a shell script

`rule` only says how long the next sign is, what it is, and what is open after it. `lex` cuts the text. So `lex_raw` holds for each
set of rules: a rule that is wrong or missing gives a wrong sign, and never loses one. A sign without an end is `lost`, and nobody
knows what comes after it.
-/

namespace Cli.Lex

/-- What is open. The text inside of `$( )`, of backticks and of `( )` is code. -/
inductive Open where
  | quote | subst | paren | brace | tick
  /-- Arithmetic, and a `( )` in it. -/
  | arith | group
  /-- The text of a here-document that expands. A double quote in it is one like any other. -/
  | body
  deriving DecidableEq, Repr

/-- A here-document: how it ends, whether tabs before that count for nothing, and whether its text expands. -/
structure Here where
  stop : String
  tabs : Bool
  expands : Bool
  deriving BEq, Repr

inductive Kind where
  | text | blank | sep | opens (o : Open) | closes | redirect | comment | single
  /-- The text of a here-document, with the line end before it. -/
  | here (h : Here)
  | lost
  deriving BEq, Repr

structure State where
  opened : List Open := []
  /-- Here-documents that begin at the next line. -/
  waits : List Here := []

structure Rule where
  /-- One less than the number of characters, so no rule can stand still. -/
  more : Nat := 0
  kind : Kind
  next : State

/-- The length of a text up to `stop`, and whether it was found. -/
def upTo (stop : Char) (escapes : Bool) (n : Nat := 0) : List Char → Nat × Bool
  | [] => (n, false)
  | [c] => (n + 1, c == stop)
  | c :: d :: cs => if c == stop then (n + 1, true) else if escapes && c == '\\' then upTo stop escapes (n + 2) cs else upTo stop escapes (n + 1) (d :: cs)

/-- The length of the lines of a here-document, with the last one. -/
def hereLines (h : Here) (cs : List Char) : Nat × Bool :=
  go ((String.ofList cs).splitOn "\n") 0
where
  ends (l : String) : Bool := (if h.tabs then (l.dropWhile (· == '\t')).copy else l) == h.stop
  go : List String → Nat → Nat × Bool
    | [], n => (n, false)
    | [l], n => (n + l.length, ends l)
    -- The line end behind it is the next sign.
    | l :: ls, n => if ends l then (n + l.length, true) else go ls (n + l.length + 1)

/-- What is after `<<`, and its length. -/
def hereName (cs : List Char) : Nat × Here :=
  let pre := (cs.takeWhile fun c => c == '-' || c == ' ').length
  let w := (cs.drop pre).takeWhile fun c => !c.isWhitespace && !";|&)<>".contains c
  (pre + w.length, ⟨String.ofList (w.filter (!"'\"\\".contains ·)), cs.head? == some '-', !w.any ("'\"\\".contains ·)⟩)

/-- `begun` is whether a word has begun, since `#` opens a comment only at its start. -/
def rule (s : State) (begun : Bool) (c : Char) (cs : List Char) : Rule :=
  let open_ (o : Open) (more : Nat) : Rule := ⟨more, .opens o, { s with opened := o :: s.opened }⟩
  let close (more : Nat := 0) : Rule := ⟨more, .closes, { s with opened := s.opened.drop 1 }⟩
  let put (k : Kind) (more : Nat := 0) : Rule := ⟨more, k, s⟩
  let ended (k : Kind) (r : Nat × Bool) (more : Nat := 0) : Rule := put (if r.2 then k else .lost) (r.1 + more)
  let top := s.opened.head?
  match c, cs with
  | '\\', [] => put .lost
  | '\\', _ :: _ => put .text 1
  | '$', '(' :: '(' :: _ => open_ .arith 2
  | '$', '(' :: _ => open_ .subst 1
  | '$', '{' :: _ => open_ .brace 1
  | '`', _ => if top == some .tick then close else open_ .tick 0
  | _, _ =>
    if top == some .body then put .text else
    if c == '"' then if top == some .quote then close else open_ .quote 0 else
    if top == some .quote then put .text else
    if c == '$' && cs.head? == some '\'' then ended .single (upTo '\'' true 0 (cs.drop 1)) 1 else
    if c == '\'' then
      -- In `"${a:-it's}"` it is one like any other.
      if top == some .brace && s.opened.contains .quote && !(cs.takeWhile (· != '}')).contains '\'' then put .text
      else ended .single (upTo '\'' false 0 cs) else
    if top == some .brace then if c == '}' then close else put .text else
    if top == some .group then if c == ')' then close else if c == '(' then open_ .group 0 else put .text else
    if top == some .arith then
      -- `$((a; b) | c)` is a `( )` in a `$( )`. The shell goes back to find that out.
      if c == ')' then if cs.head? == some ')' then close 1 else put .lost else if c == '(' then open_ .group 0 else put .text
    else if c == '(' then if cs.head? == some '(' && !begun then open_ .arith 1 else open_ .paren 0
    else if c == ')' then close
    else if c == '#' && !begun then put .comment (cs.takeWhile (· != '\n')).length
    else if c == '\n' then match s.waits with
      | [] => put .sep
      | h :: rest =>
        let r := hereLines h cs
        ⟨r.1, if r.2 then .here h else .lost, { s with waits := rest }⟩
    else if c == '&' && cs.head? == some '>' then put .redirect (cs.takeWhile (">&<|".contains ·)).length
    else if ";|&".contains c then put .sep
    else if c == '<' && cs.head? == some '<' && cs[1]? != some '<' then
      let (n, h) := hereName (cs.drop 1)
      ⟨n + 1, .redirect, { s with waits := s.waits ++ [h] }⟩
    else if c == '<' || c == '>' then put .redirect (cs.takeWhile (">&<|".contains ·)).length
    else if c.isWhitespace then put .blank else put .text

structure Token where
  kind : Kind
  raw : List Char
  /-- What was open before it. -/
  inside : List Open

def begins (k : Kind) : Bool := match k with
  | .blank | .sep | .redirect | .comment | .here _ => false
  | .opens o => o == .quote || o == .brace
  | _ => true

/-- The signs of a text, behind those of `out`, and what is open at its end. -/
def lex (s : State) (begun : Bool) (out : Array Token) : List Char → Array Token × State
  | [] => (out, s)
  | c :: cs =>
    let r := rule s begun c cs
    lex r.next (begins r.kind) (out.push ⟨r.kind, c :: cs.take r.more, s.opened⟩) (cs.drop r.more)
termination_by cs => cs.length
decreasing_by simp; omega

/-- **Nothing is lost.** The signs together are the text, for each set of rules. -/
theorem lex_raw (s : State) (begun : Bool) (out : Array Token) (cs : List Char) :
    (lex s begun out cs).1.toList.flatMap (·.raw) = out.toList.flatMap (·.raw) ++ cs := by
  fun_induction lex s begun out cs with
  | case1 => simp
  | case2 s begun out c cs r ih => simp [ih]

/-- So the line of a sign is the number of line ends in the signs before it. -/
theorem lex_lines (s : State) (begun : Bool) (cs : List Char) :
    ((lex s begun #[] cs).1.toList.map (·.raw.count '\n')).sum = cs.count '\n' := by
  have h := lex_raw s begun #[] cs
  simp only [List.flatMap_nil, List.nil_append] at h
  conv => rhs; rw [← h]
  simp [List.count_flatMap]; rfl

end Cli.Lex
