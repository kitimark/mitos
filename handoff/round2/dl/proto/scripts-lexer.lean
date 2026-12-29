module
public import Cli.Shell
meta import Cli.Shell

public section

/-!
# Prototype: a shell lexer that cannot lose text

`rule` only says how many characters the next sign has, what it is, and what is open after it. `lex` cuts the text. So the two
theorems hold for each set of rules, and a rule that is wrong or missing gives a wrong sign and never a lost one.
-/

namespace Cli.Lexer

/-- What is open. The text inside `$( )`, a backtick and `( )` is code. -/
inductive Open where
  | quote | subst | paren | brace | arith | tick
  deriving DecidableEq, Repr

inductive Kind where
  | text | blank | sep | opens (o : Open) | closes | redirect | comment | single
  /-- The body of a here-document, and whether the shell looks for `$( )` in it. -/
  | here (expands : Bool)
  /-- It has no end, or no rule fits. Nobody knows what comes after it. -/
  | lost
  deriving DecidableEq, Repr

structure State where
  opened : List Open := []
  /-- Here-documents that begin at the next line: how they end, and whether they expand. -/
  here : List (String × Bool) := []

structure Rule where
  /-- One less than the number of characters, so no rule can stand still. -/
  more : Nat := 0
  kind : Kind
  next : State

/-- The length of a text up to `stop`, and whether it was found. -/
def upTo (stop : Char) (escapes : Bool) : List Char → Nat × Bool
  | [] => (0, false)
  | '\\' :: c :: cs => if escapes then let (n, b) := upTo stop escapes cs; (n + 2, b) else
      if stop == '\\' then (1, true) else let (n, b) := upTo stop escapes (c :: cs); (n + 1, b)
  | c :: cs => if c == stop then (1, true) else let (n, b) := upTo stop escapes cs; (n + 1, b)

/-- The length of the lines of a here-document, with the last one. -/
def hereLines (stop : String) (cs : List Char) : Nat × Bool :=
  go ((String.ofList cs).splitOn "\n") 0
where
  go : List String → Nat → Nat × Bool
    | [], n => (n, false)
    | [l], n => (n + l.length, l == stop)
    | l :: ls, n => if l == stop then (n + l.length + 1, true) else go ls (n + l.length + 1)

/-- The name after `<<`: its length, the name, and whether it had quotes. -/
def hereName (cs : List Char) : Nat × String × Bool :=
  let pre := (cs.takeWhile fun c => c == '-' || c == ' ').length
  let w := (cs.drop pre).takeWhile fun c => !c.isWhitespace && !";|&)<>".contains c
  (pre + w.length, String.ofList (w.filter (!"'\"\\".contains ·)), w.any ("'\"\\".contains ·))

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
  | '"', _ => if top == some .quote then close else open_ .quote 0
  | _, _ =>
    if top == some .quote then put .text else
    if c == '$' && cs.head? == some '\'' then ended .single (upTo '\'' true (cs.drop 1)) 1 else
    if c == '\'' then ended .single (upTo '\'' false cs) else
    if top == some .brace then if c == '}' then close else put .text else
    if top == some .arith then
      -- `$((a; b) | c)` is a `( )` in a `$( )`. The shell goes back to find that out.
      if c == ')' then if cs.head? == some ')' then close 1 else put .lost else if c == '(' then open_ .paren 0 else put .text
    else if c == '(' then if cs.head? == some '(' && !begun then open_ .arith 1 else open_ .paren 0
    else if c == ')' then close
    else if c == '#' && !begun then put .comment (cs.takeWhile (· != '\n')).length
    else if c == '\n' then match s.here with
      | [] => put .sep
      | (stop, expands) :: rest =>
        -- One at a time. The next one begins right behind it.
        let r := hereLines stop cs
        ⟨r.1, if r.2 then .here expands else .lost, { s with here := rest }⟩
    else if ";|&".contains c then put .sep
    else if c == '<' && cs.head? == some '<' && cs[1]? != some '<' then
      let (n, name, quotes) := hereName (cs.drop 1)
      ⟨n + 1, .redirect, { s with here := s.here ++ [(name, !quotes)] }⟩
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

/-- The signs of a text, and what is open at its end. -/
def lex (s : State) (begun : Bool) : List Char → List Token × State
  | [] => ([], s)
  | c :: cs =>
    let r := rule s begun c cs
    let (ts, e) := lex r.next (begins r.kind) (cs.drop r.more)
    (⟨r.kind, c :: cs.take r.more, s.opened⟩ :: ts, e)
termination_by cs => cs.length
decreasing_by simp; omega

/-- **Nothing is lost.** The signs together are the text, for each rule. -/
theorem lex_raw (s : State) (begun : Bool) (cs : List Char) : (lex s begun cs).1.flatMap (·.raw) = cs := by
  fun_induction lex s begun cs with
  | case1 => rfl
  | case2 s begun c cs r ts e h ih => rw [h] at ih; simp [ih]

/-- So the line of a sign is the number of line ends before it. -/
theorem lex_lines (s : State) (begun : Bool) (cs : List Char) :
    ((lex s begun cs).1.map (·.raw.count '\n')).sum = cs.count '\n' := by
  conv => rhs; rw [← lex_raw s begun cs]
  simp [List.count_flatMap]; rfl

/-! What a script hides: a sign that nobody can read, and what is open at the end. -/

def unread (text : String) : List String :=
  let (ts, e) := lex {} false text.toList
  (ts.filter (·.kind == .lost)).map (fun t => String.ofList (t.raw.take 60)) ++
    e.opened.map (fun o => s!"no end of {repr o}") ++ e.here.map fun h => s!"no text for <<{h.1}"

/-- All that is code: outside of quotes and in each `$( )`, also in `"${a:-$(b)}"` and in arithmetic. -/
def codeOf (text : String) : String :=
  String.ofList ((lex {} false text.toList).1.flatMap fun t => match t.kind, t.inside.head? with
    | .text, some .quote | .text, some .brace | .text, some .arith | .single, _ | .comment, _ | .here _, _ => []
    | _, _ => t.raw)

-- What `Cli.shell` drops without a word.
#guard shell "a ${x#'{'}\n$z b" == [⟨1, ["a", "${x#'{'}\n$z b"]⟩]
#guard codeOf "a ${x#'{'}\n$z b" == "a ${}\n$z b" && unread "a ${x#'{'}\n$z b" == []
#guard shell "echo $'it\\'s'\n$z b" == [⟨1, ["echo", "$'it\\s'\n$z b"]⟩]
#guard codeOf "echo $'it\\'s'\n$z b" == "echo \n$z b" && unread "echo $'it\\'s'\n$z b" == []
#guard shell "x=$((a; b) | c)\n$z b" == []
#guard unread "x=$((a; b) | c)\n$z b" != []
#guard codeOf "echo \"${y:-$($x run)}\" $(( $($x run) + 1 ))" == "echo \"${$($x run)}\" $(($($x run)))"
#guard unread "echo 'no end" == ["'no end"]
#guard unread "cat <<E\n  E\nit's\nE\n$z b" == [] && codeOf "cat <<E\n  E\nit's\nE\n$z b" == "cat <<E$z b"

#print axioms lex_raw

end Cli.Lexer
