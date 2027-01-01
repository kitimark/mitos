module

public import Cli.Declared
meta import Cli.Declared

public section

/-!
# The first line of a declaration: its signature, its kind and what its comment begins with

An experiment. It looks at the text alone, so a file that does not compile has one too. What a compiler would say of a type that is left out is not here.
-/

namespace Cli

structure Head where
  /-- The line where the code begins, after the comment. -/
  line : Nat
  kind : String
  /-- On one line, without the code. -/
  text : String
  comment : String := ""
  deriving Repr, BEq

namespace Head

inductive Tongue where | go | ts | lean | c deriving BEq

def tongue (file : String) : Tongue := if [".c", ".h", ".cc", ".cpp", ".cxx", ".hpp", ".hh", ".hxx"].any (file.endsWith ·) then .c else if file.endsWith ".go" then .go else if file.endsWith ".lean" then .lean else .ts

private def idChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c == '\'' || c.toNat > 127

/-- Up to the end of a comment. The first list has what is in it. -/
private partial def block (ends : List Char) (deep : Bool) (out : List Char) (depth : Nat) : List Char → List Char × List Char
  | [] => (out.reverse, [])
  | '/' :: '-' :: cs => if deep then block ends deep ('-' :: '/' :: out) (depth + 1) cs else block ends deep ('/' :: out) depth ('-' :: cs)
  | a :: b :: cs => if [a, b] == ends then (if depth == 0 then (out.reverse, cs) else block ends deep (b :: a :: out) (depth - 1) cs) else block ends deep (a :: out) depth (b :: cs)
  | [c] => ((c :: out).reverse, [])

private def toLineEnd (cs : List Char) : List Char × List Char := cs.span (· != '\n')

/-- A bracket with all in it. -/
private partial def group (depth : Nat) : List Char → List Char
  | [] => []
  | c :: cs => if "([{".contains c then group (depth + 1) cs else if ")]}".contains c then (if depth ≤ 1 then cs else group (depth - 1) cs) else group depth cs

/-- The comments and attributes before the code: what the comments say, and the rest. -/
private partial def skip (t : Tongue) (said : List (List Char)) : List Char → List (List Char) × List Char
  | [] => (said, [])
  | c :: cs =>
    if c.isWhitespace then skip t said cs else match t, c :: cs with
    | .lean, '-' :: '-' :: r => let (a, r) := toLineEnd r; skip t (said ++ [a]) r
    | .lean, '/' :: '-' :: r => let (a, r) := block ['-', '/'] true [] 0 r; skip t (said ++ [a]) r
    | .lean, '@' :: '[' :: r => skip t said (group 1 r)
    | .lean, r => (said, r)
    | _, '/' :: '/' :: r => let (a, r) := toLineEnd r; skip t (said ++ [a]) r
    | _, '/' :: '*' :: r => let (a, r) := block ['*', '/'] false [] 0 r; skip t (said ++ [a]) r
    | .ts, '@' :: r =>
      let r := r.dropWhile fun c => idChar c || c == '.'
      skip t said (match r with | '(' :: r => group 1 r | r => r)
    | _, r => (said, r)

private partial def quoted (e : Char) (out : List Char) : List Char → List Char × List Char
  | [] => (out, [])
  | '\\' :: c :: cs => if e == '`' then quoted e (c :: '\\' :: out) cs else quoted e (c :: '\\' :: out) cs
  | c :: cs => if c == e then (c :: out, cs) else quoted e ((if c == '\n' then ' ' else c) :: out) cs

private def lastWord (out : List Char) : String := .ofList ((out.dropWhile Char.isWhitespace).takeWhile idChar).reverse

private def startsWord (w : String) (cs : List Char) : Bool := w.toList.isPrefixOf cs && !((cs.drop w.length).head?.any idChar)

/-- The head, from the last sign to the first. `code` says if it is a function, a method or a value, and no type. -/
private partial def take (t : Tongue) (code : Bool) (depth : Nat) (out : List Char) : List Char → List Char
  | [] => out
  | c :: cs =>
    let before := (out.dropWhile Char.isWhitespace).head?
    let on (c : Char) (cs : List Char) := take t code depth (c :: out) cs
    match t, c :: cs with
    | .lean, '-' :: '-' :: r => take t code depth out (toLineEnd r).2
    | .lean, '/' :: '-' :: r => take t code depth out (block ['-', '/'] true [] 0 r).2
    | _, _ =>
    if t != .lean && c == '/' && cs.head? == some '/' then take t code depth out (toLineEnd cs).2
    else if t != .lean && c == '/' && cs.head? == some '*' then take t code depth out (block ['*', '/'] false [] 0 (cs.drop 1)).2
    else if c == '"' || t != .lean && (c == '\'' || c == '`') then let (o, r) := quoted c (c :: out) cs; take t code depth o r
    else if "([⟨".contains c then take t code (depth + 1) (c :: out) cs
    else if ")]⟩".contains c then take t code (depth - 1) (c :: out) cs
    else if c == '}' then (if depth == 0 then out else take t code (depth - 1) (c :: out) cs)
    else if c == '{' then
      let isType := depth > 0 || match t with
        | .lean => true
        | .c => false
        | .go => code && ["interface", "struct"].contains (lastWord out)
        | .ts => code && (before.any (":|&<,".contains ·) || ["extends", "keyof"].contains (lastWord out))
      if isType then take t code (depth + 1) (c :: out) cs else out
    else if depth > 0 then on (if c == '\n' then ' ' else c) cs
    else if t == .lean then
      if c == ':' && cs.head? == some '=' then out
      else if out.head?.any Char.isWhitespace && (startsWord "where" (c :: cs) || startsWord "deriving" (c :: cs)) then out
      else if c == '\n' then if (cs.dropWhile Char.isWhitespace).head? == some '|' then out else on ' ' cs
      else on c cs
    else if c == ';' then out
    else if c == '\n' then
      let next := (cs.dropWhile Char.isWhitespace).head?
      if t == .c then on ' ' cs
      else if t == .go then (if before.any ("=,|".contains ·) then on ' ' cs else out)
      else if before.any ("=|&:,>".contains ·) || next.any ("|&.?:=".contains ·) then on ' ' cs else out
    else on c cs

private def oneLine (s : List Char) : String := ((" ".intercalate ((String.ofList s).split Char.isWhitespace |>.toList.map (·.copy) |>.filter (· != ""))).replace "( " "(").replace ", )" ")"

/-- What a comment begins with: its first line that says something, to the end of a sentence. -/
def begins (said : List (List Char)) (most : Nat := 100) : String :=
  let said := said.map fun c => ((String.ofList c).replace "**" "").toList
  let ls := said.flatMap fun c => (String.ofList c).splitOn "\n"
  let bare := ls.map fun l => ((String.ofList (l.trimAscii.copy.toList.dropWhile fun c => "/*-!# ".toList.contains c)).trimAscii).copy
  let l := (bare.find? fun l => l.any Char.isAlphanum && !l.startsWith "eslint" && !l.startsWith "go:").getD ""
  let l := match l.splitOn ". " with | a :: _ :: _ => if a.length > 8 then a ++ "." else l | _ => l
  if l.length > most then (l.take most).copy ++ " …" else l

def modifiers : List String := ["private", "protected", "public", "meta", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local", "export", "default", "declare", "abstract", "async", "static", "readonly", "override", "inline", "extern", "constexpr", "virtual"]

def kindOf (t : Tongue) (text : String) (part : Bool) : String :=
  let ws := ((text.split fun c => c == ' ' || c == '<' || c == '{').toList.map (·.copy)).filter (· != "") |>.dropWhile modifiers.contains
  let w := (ws.headD "")
  match t with
  | .go => if w == "func" then (if (ws.getD 1 "").startsWith "(" then "method" else "func")
    else if w == "type" then (if ws.contains "struct" then "struct" else if ws.contains "interface" then "interface" else "type")
    else if ["const", "var", "import"].contains w then w else if part then "member" else ""
  | .lean => w
  | .c =>
    let named := ["struct", "class", "union", "enum"]
    if w == "#define" then "macro" else if w == "typedef" || w == "using" then "type"
    else if ((text.splitOn "=").headD "").contains '(' then "func"
    else if named.contains w || w == "template" && ws.any named.contains then (ws.find? named.contains).getD w
    else if part then "member" else "var"
  | .ts => if ["function", "class", "interface", "type", "enum", "const", "let", "var", "namespace", "module"].contains w then w else if part then "member" else "method"

/-- The head of what these lines have. -/
def of (file : String) (part : Bool) (first : Nat) (ls : List String) (most : Nat := 240) : Head :=
  let t := tongue file
  let all := ("\n".intercalate ls).toList
  let (said, rest) := skip t [] all
  let line := first + ((all.take (all.length - rest.length)).filter (· == '\n')).length
  let whole := (String.ofList rest).trimAscii.copy
  let word := (oneLine (rest.take 200))
  let kind := kindOf t word part
  let isType := t == .c || ["type", "interface", "class", "enum", "struct", "namespace", "module"].contains kind
  -- A short one is its own head, with its value.
  let text := if whole.length ≤ 110 && !whole.contains '\n' then whole
    else if kind == "macro" then ((((whole.splitOn "\n").headD "").dropEndWhile fun c => c == '\\' || c.isWhitespace)).copy
    -- The name of `typedef struct { … } name;` is behind the brackets.
    else if word.startsWith "typedef" && whole.contains '{' then s!"{oneLine (take t false 0 [] rest).reverse} … {oneLine ((whole.splitOn "}").getLastD "").toList}"
    else oneLine (take t (!isType) 0 [] rest).reverse
  let kind := kindOf t text part
  let text := if text.length > most then (text.take most).copy ++ " …" else text
  { line, kind, text, comment := begins said }

private def go (ls : List String) := (of "a.go" false 1 ls).text
private def ts (ls : List String) := (of "a.ts" false 1 ls).text
private def lean (ls : List String) := (of "a.lean" false 1 ls).text

#guard of "a.go" false 10 ["// Get finds it. And more.", "//", "func (s *Server[T]) Get(", "\tctx context.Context, f func() struct{ A int },", ") (x interface{}, err error) {", "\treturn nil, nil // { a long line so that it is not taken whole }", "}"] ==
  ⟨12, "method", "func (s *Server[T]) Get(ctx context.Context, f func() struct{ A int }) (x interface{}, err error)", "Get finds it."⟩
#guard go ["type Server struct {", "\ta int", "}"] == "type Server struct" && go ["const many = 10"] == "const many = 10" && go ["var x = map[string]int{", "1:2}"] == "var x = map[string]int"
#guard ts ["export async function f<T extends { a: 1 }>(x: { b: T }): Promise<{ c: T }> {", "  return 1;", "}"] == "export async function f<T extends { a: 1 }>(x: { b: T }): Promise<{ c: T }>"
#guard ts ["export const f = (a: A): B => {", "  x", "}"] == "export const f = (a: A): B =>" && ts ["interface A extends B {", " a: 1", "}"] == "interface A extends B" && ts ["function g(a: A): { b: B } {", "}"] == "function g(a: A): { b: B }"
#guard lean ["/-- Doc. -/", "@[simp, grind =]", "theorem foo {a : Nat} -- why", "    (h : a = 1) : a ≤ 1 := by", "  omega"] == "theorem foo {a : Nat} (h : a = 1) : a ≤ 1"
#guard lean ["private def f : Nat → Nat", "  | 0 => 1", "  | n => n"] == "private def f : Nat → Nat" && lean ["structure A extends B where", "  a : Nat"] == "structure A extends B"

private def c (ls : List String) := let h := of "a.cpp" false 1 ls; (h.kind, h.text)
#guard c ["/* Gets it. */", "template <class T>", "static struct s *get(int a, // why", "    T b) {", "  return 0;", "}"] == ("func", "template <class T> static struct s *get(int a, T b)")
#guard c ["#define MAX(a, b) \\", "  ((a) > (b) ? (a) : (b))"] == ("macro", "#define MAX(a, b)") && c ["typedef struct {", "  int a;", "} pair;"] == ("type", "typedef struct … pair;")
#guard c ["class A : public B {", "  int a;", "}"] == ("class", "class A : public B") && c ["int f(void);"] == ("func", "int f(void);") && c ["static const int x[] = {", "  1", "}"] == ("var", "static const int x[] =")

end Head
end Cli
