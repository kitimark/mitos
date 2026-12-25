module

public import Mitos.Core
public import Std.Data.HashMap
public import Std.Data.HashSet
public import Models.GoGrpcClient

public section

/-!
# The gRPC client calls of a Go file

The model reads a file as a list of tokens and answers each question by walking that list from its
start, for each position. This plugin gives the same answers in one pass over the text and a few
over the tokens:

1. `lexed` reads the tokens into an array, with loops that keep no stack.
2. `index` walks the array a fixed number of times. It finds where the block at each position ends,
   what follows each name, and which names an import cannot have.
3. `callersLoop` follows the variable of each `New…Client` once, from use to use, and notes the
   methods called on it. A method that two constructors reach has no caller.
4. `emitLoop` writes what stands at each position, from the last to the first.

`run_eq` says that `run` is the model's list (`spec`), entry by entry and in order. The three
obligations follow from it.

The walk of `callersLoop` stops at the first use that does more than read the variable. In code that
Go accepts, a second `x :=` in the same block is such a use, so the walks do not overlap.
-/

namespace GoGrpcClient

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcClient

/-! ## A lexer with loops

The model's lexer recurses once for each character of a comment or a string, and reads to the end of
the line at each quote that no other closes. The one here keeps what it read in an accumulator, and
remembers up to where a quote is known to have no partner. -/

/-- `n` and the bytes of `cs`. -/
def bytes : List Char → Nat → Nat
  | [], n => n
  | c :: cs, n => bytes cs (n + c.utf8Size)

def lineLoop : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | c :: rest, acc => if c != '\n' then lineLoop rest (c :: acc) else (acc.reverse, c :: rest)

def identLoop : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | c :: rest, acc => if isIdentChar c then identLoop rest (c :: acc) else (acc.reverse, c :: rest)

def blockLoop : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '*' :: '/' :: rest, acc => (('/' :: '*' :: acc).reverse, rest)
  | c :: rest, acc => blockLoop rest (c :: acc)

def rawLoop : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | c :: rest, acc => if c = '`' then some ((c :: acc).reverse, rest) else rawLoop rest (c :: acc)

def digitsLoop (exps : List Char) : Char → List Char → List Char → List Char × List Char
  | _, [], acc => (acc.reverse, [])
  | prev, c :: rest, acc =>
    if isIdentChar c || c == '.' || ((c == '+' || c == '-') && exps.contains prev) then
      digitsLoop exps c rest (c :: acc)
    else (acc.reverse, c :: rest)

def quotedLoop (q : Char) : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '\\' :: c :: rest, acc => quotedLoop q rest (c :: '\\' :: acc)
  | c :: rest, acc =>
    if c = q then some ((c :: acc).reverse, rest)
    else if c = '\n' then none
    else quotedLoop q rest (c :: acc)

/-- The byte offset where the search for the closing `q` gives up, from offset `o` on. -/
def giveUp (q : Char) : List Char → Nat → Nat
  | [], o => o
  | '\\' :: c :: rest, o => giveUp q rest (o + '\\'.utf8Size + c.utf8Size)
  | c :: rest, o =>
    if c = q then o else if c = '\n' then o else giveUp q rest (o + c.utf8Size)

/-- `step` after a quote. No `q` before byte `dead` closes. -/
def quoteStep (kind : Kind) (q : Char) (rest : List Char) (start dead : Nat) :
    (Option Kind × List Char × List Char) × Nat :=
  if start < dead then ((some .bad, [q], rest), dead)
  else match quotedLoop q rest [q] with
    | some r => ((some kind, r.1, r.2), dead)
    | none => ((some .bad, [q], rest), giveUp q rest (start + q.utf8Size))

/-- `step` where no interpreted string and no rune starts. -/
def plainStep : List Char → Option Kind × List Char × List Char
  | [] => (none, [], [])
  | '/' :: '/' :: rest => (some .comment, lineLoop rest ['/', '/'])
  | '/' :: '*' :: rest => (some .comment, blockLoop rest ['*', '/'])
  | '"' :: rest => step ('"' :: rest)
  | '\'' :: rest => step ('\'' :: rest)
  | '`' :: rest =>
    match rawLoop rest ['`'] with
    | some r => (some .raw, r)
    | none => (some .bad, ['`'], rest)
  | c :: rest =>
    if isSpace c then (none, [c], rest)
    else if isLetter c then (some .ident, identLoop rest [c])
    else if c.isDigit || (c == '.' && rest.head?.any Char.isDigit) then
      let exps := if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X')
        then ['p', 'P'] else ['e', 'E']
      (some .number, digitsLoop exps c rest [c])
    else (some .punct, [c], rest)

/-- The token at the front, and the bytes before which no `"` and no `'` closes. -/
def fastStep (cs : List Char) (start dq sq : Nat) :
    (Option Kind × List Char × List Char) × Nat × Nat :=
  match cs with
  | '"' :: rest => let r := quoteStep .interpreted '"' rest start dq; (r.1, r.2, sq)
  | '\'' :: rest => let r := quoteStep .rune '\'' rest start sq; (r.1, dq, r.2)
  | cs => (plainStep cs, dq, sq)

def lexLoop : Nat → List Char → Nat → Nat → Nat → Array Token → Array Token
  | 0, _, _, _, _, out => out
  | _ + 1, [], _, _, _, out => out
  | n + 1, c :: cs, start, dq, sq, out =>
    match fastStep (c :: cs) start dq sq with
    | ((none, text, rest), dq, sq) => lexLoop n rest (bytes text start) dq sq out
    | ((some kind, text, rest), dq, sq) =>
      lexLoop n rest (bytes text start) dq sq
        (if kind != .comment then out.push ⟨kind, start, text⟩ else out)

def lexed (cs : List Char) : Array Token := lexLoop (cs.length + 1) cs 0 0 0 Array.empty

/-! ## What one pass over the tokens finds -/

/-- What the model looks up by walking the tokens. -/
structure Index where
  toks : Array Token
  /-- `close` at each position. -/
  closes : Array (Option Nat)
  /-- The first comma of the list at each position. -/
  commas : Array (Option Nat)
  /-- For each position, the last end of the interface bodies that start before it. -/
  bodies : Array Nat
  /-- The end of each `func (…` outside of brackets, with the first position that has it. -/
  receivers : Std.HashMap Nat Nat
  /-- The end of each `const (…`, with the first position that has it. -/
  groups : Std.HashMap Nat Nat
  /-- The names that stand where the name of an imported package does not. -/
  taken : Std.HashSet (List Char)
  /-- For each position, the next one with the same text and no dot before it. -/
  nexts : Array (Option Nat)

/-- `At`. -/
def rowAt (a : Array Token) : Nat → List Pat → Bool
  | _, [] => true
  | i, p :: ps => (match a[i]? with | some t => p.fits t | none => false) && rowAt a (i + 1) ps

def afterAt (a : Array Token) (i : Nat) (p : Pat) : Bool := decide (0 < i) && rowAt a (i - 1) [p]

def selectedAt (a : Array Token) (j : Nat) : Bool :=
  rowAt a (j + 1) [.punct '.'] && !rowAt a (j + 2) [.punct '.']

def touchesAt (a : Array Token) (i : Nat) : Bool :=
  match a[i]?, a[i + 1]? with
  | some t, some u => u.start == bytes t.text t.start
  | _, _ => false

def calledAt (a : Array Token) (i : Nat) : Bool :=
  rowAt a (i + 1) [.punct '('] && touchesAt a i

def namedAt (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => "New".toList.isPrefixOf t.text && "Client".toList.isSuffixOf t.text &&
    decide ("New".toList.length + "Client".toList.length < t.text.length)
  | none => false

def stretchAt (a : Array Token) (i : Nat) : Option Stretch :=
  match a[i]? with
  | some t => some (t.start, t.text)
  | none => none

/-- From the last token to the first: `close` and the first comma at the position after, the same
two after each bracket that closes one of a position before, and the values so far. -/
def closesLoop (a : Array Token) : Nat → Option Nat → Option Nat → List (Option Nat × Option Nat) →
    List (Option Nat) → List (Option Nat) → List (Option Nat) × List (Option Nat)
  | 0, _, _, _, cls, cms => (cls, cms)
  | i + 1, cl, cm, st, cls, cms =>
    match a[i]? with
    | none => (cls, cms)
    | some t =>
      if isOpen t then
        match st with
        | [] => closesLoop a i none none [] (none :: cls) (none :: cms)
        | (x, y) :: st => closesLoop a i x y st (x :: cls) (y :: cms)
      else if isClose t then
        closesLoop a i (some i) none ((cl, cm) :: st) (some i :: cls) (none :: cms)
      else
        let cl := if t.isWord "case" || t.isWord "default" then some i else cl
        let cm := if t.isPunct ',' then some i else cm
        closesLoop a i cl cm st (cl :: cls) (cm :: cms)

def bodiesLoop (a : Array Token) (cl : Array (Option Nat)) :
    List Token → Nat → Nat → Array Nat → Array Nat
  | [], _, _, out => out
  | _ :: rest, i, z, out =>
    bodiesLoop a cl rest (i + 1)
      (if rowAt a i [.word "interface", .punct '{'] then max z (cl[i + 2]?.join.getD 0) else z)
      (out.push z)

/-- Keep the first position for each end. -/
def noteFirst (m : Std.HashMap Nat Nat) (z : Option Nat) (i : Nat) : Std.HashMap Nat Nat :=
  match z with
  | some z => m.insertIfNew z i
  | none => m

def receiversLoop (a : Array Token) (cl : Array (Option Nat)) :
    List Token → Nat → Int → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | [], _, _, m => m
  | t :: rest, i, d, m =>
    receiversLoop a cl rest (i + 1) (if isOpen t then d + 1 else if isClose t then d - 1 else d)
      (if rowAt a i [.word "func", .punct '('] && d == 0 then noteFirst m cl[i + 2]?.join i else m)

def groupsLoop (a : Array Token) (cl : Array (Option Nat)) :
    List Token → Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | [], _, m => m
  | _ :: rest, i, m =>
    groupsLoop a cl rest (i + 1)
      (if rowAt a i [.word "const", .punct '('] then noteFirst m cl[i + 2]?.join i else m)

def takenLoop (a : Array Token) : List Token → Nat → Std.HashSet (List Char) →
    Std.HashSet (List Char)
  | [], _, s => s
  | t :: rest, i, s =>
    takenLoop a rest (i + 1)
      (if afterAt a i (.punct '.') || selectedAt a i || rowAt a (i + 1) [.string] then s
        else s.insert t.text)

/-- The lookup comes before the insert, so that no second reference to the map makes the insert copy
it. -/
def nextsLoop (a : Array Token) : Nat → Std.HashMap (List Char) Nat → List (Option Nat) →
    List (Option Nat)
  | 0, _, out => out
  | i + 1, m, out =>
    match a[i]? with
    | none => out
    | some t =>
      match m[t.text]? with
      | some j =>
        nextsLoop a i (if afterAt a i (.punct '.') then m else m.insert t.text i) (some j :: out)
      | none =>
        nextsLoop a i (if afterAt a i (.punct '.') then m else m.insert t.text i) (none :: out)

def index (a : Array Token) : Index :=
  let cs := closesLoop a a.size none none [] [] []
  let cl := cs.1.toArray
  let ts := a.toList
  { toks := a
    closes := cl
    commas := cs.2.toArray
    bodies := bodiesLoop a cl ts 0 0 Array.empty
    receivers := receiversLoop a cl ts 0 0 Std.HashMap.emptyWithCapacity
    groups := groupsLoop a cl ts 0 Std.HashMap.emptyWithCapacity
    taken := takenLoop a ts 0 Std.HashSet.emptyWithCapacity
    nexts := (nextsLoop a a.size Std.HashMap.emptyWithCapacity []).toArray }

/-! ## The model's questions, asked of the index -/

namespace Index

def closeAt (x : Index) (i : Nat) : Option Nat := x.closes[i]?.join

def argumentAt (x : Index) (i : Nat) : Nat → Option Nat
  | 0 => match x.toks[i]? with
    | some t => if isClose t then none else some i
    | none => some i
  | k + 1 => match x.commas[i]?.join with
    | some a => argumentAt x (a + 1) k
    | none => none

def declaredAt (x : Index) (n : Nat) : Bool :=
  afterAt x.toks n (.word "func") ||
    (afterAt x.toks n (.punct ')') && (x.receivers[n - 1]?).any (· < n)) ||
    (x.bodies[n]?).any (n < ·)

def inConst (x : Index) (j : Nat) : Bool :=
  match x.closeAt j with
  | some z => (x.groups[z]?).any (· < j)
  | none => false

def readsAt (x : Index) (j : Nat) : Bool :=
  afterAt x.toks j (.punct '.') || (!afterAt x.toks j (.punct '&') && (selectedAt x.toks j ||
    (rowAt x.toks (j + 1) [.punct ')'] && !x.inConst j &&
      (!afterAt x.toks j (.punct '(') ||
        (afterAt x.toks (j - 1) .ident && touchesAt x.toks (j - 2) &&
          !(rowAt x.toks (j - 2) [.word "if"] || rowAt x.toks (j - 2) [.word "for"] ||
            rowAt x.toks (j - 2) [.word "switch"] || rowAt x.toks (j - 2) [.word "case"]))))))

def constructsAt (x : Index) (c : Nat) : Bool :=
  namedAt x.toks c && calledAt x.toks c && (x.argumentAt (c + 2) 0).isSome &&
    (x.argumentAt (c + 2) 1).isNone && !x.declaredAt c

def importedAt (x : Index) (q : Nat) : Bool :=
  match x.toks[q]? with
  | some t => !(t.kind == .ident && x.taken.contains t.text)
  | none => true

def buildsAt (x : Index) (c : Nat) : Option Nat :=
  if 2 ≤ c && x.constructsAt c && rowAt x.toks (c - 2) [.ident, .punct '.'] &&
      !afterAt x.toks (c - 2) (.punct '.') && x.importedAt (c - 2) then x.closeAt (c + 2)
  else none

def inHeaderAt (x : Index) (v : Nat) : Bool :=
  afterAt x.toks v (.word "if") || afterAt x.toks v (.word "for") ||
    afterAt x.toks v (.word "switch") || afterAt x.toks v (.punct ',')

def bindsAt (x : Index) (c : Nat) : Option Nat :=
  if 5 ≤ c && rowAt x.toks (c - 5) [.ident, .punct ':', .punct '='] && !x.inHeaderAt (c - 5) then
    match x.buildsAt c with
    | some e => if rowAt x.toks (e + 1) [.punct '.'] then none else some e
    | none => none
  else none

/-- The methods that may be called on a variable set before `e`, up to `z`: two tokens after each
use, or none when a use does more than read the variable. The loop follows the uses from `j` on. -/
def usesLoop (x : Index) (e z : Nat) : Nat → Option Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, none, out => out
  | n + 1, some j, out =>
    if z ≤ j then out
    else if e < j && !x.readsAt j then []
    else usesLoop x e z n x.nexts[j]?.join (if e < j + 2 && j + 2 < z then (j + 2) :: out else out)

/-- A use after `e` and before `z` calls no method. -/
def escapesLoop (x : Index) (e z : Nat) : Nat → Option Nat → Bool
  | 0, _ => false
  | _ + 1, none => false
  | n + 1, some j =>
    if z ≤ j then false
    else if e < j &&
        !(rowAt x.toks (j + 1) [.punct '.', .ident] && calledAt x.toks (j + 2)) then true
    else escapesLoop x e z n x.nexts[j]?.join

def escapesAt (x : Index) (c : Nat) : Bool :=
  match x.bindsAt c with
  | none => false
  | some e => match x.closeAt (e + 1) with
    | none => false
    | some z => escapesLoop x e z (x.toks.size + 1) x.nexts[c - 5]?.join

/-- The positions `m` with `callsBound c m`. -/
def boundTo (x : Index) (c : Nat) : List Nat :=
  match x.bindsAt c with
  | none => []
  | some e => match x.closeAt (e + 1) with
    | none => []
    | some z => usesLoop x e z (x.toks.size + 1) x.nexts[c - 5]?.join []

/-- The positions `m` with `callsBuilt c m` or `callsBound c m`. -/
def methodsOf (x : Index) (c : Nat) : List Nat :=
  match x.buildsAt c with
  | some e => (e + 2) :: x.boundTo c
  | none => x.boundTo c

end Index

/-- What is known of a method's constructor: nothing, the only one, or `none` for two of them. -/
abbrev Callers := Std.HashMap Nat (Option Nat)

def noteCaller (c m : Nat) (s : Callers) : Callers :=
  match s[m]? with
  | none => s.insert m (some c)
  | some (some c') => if c' = c then s else s.insert m none
  | some none => s

def noteCallers (c : Nat) : List Nat → Callers → Callers
  | [], s => s
  | m :: ms, s => noteCallers c ms (noteCaller c m s)

def callersLoop (x : Index) : Nat → Callers → Callers
  | 0, s => s
  | c + 1, s =>
    callersLoop x c (if namedAt x.toks c then noteCallers c (x.methodsOf c) s else s)

def callerAt (x : Index) (s : Callers) (m : Nat) : Option Nat :=
  if 1 ≤ m && rowAt x.toks (m - 1) [.punct '.', .ident] && calledAt x.toks m then s[m]?.join
  else none

/-- The constructors that some method has. -/
def servedLoop (x : Index) (s : Callers) : Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, out => out
  | m + 1, out =>
    servedLoop x s m (match callerAt x s m with | some c => out.insert c | none => out)

def callFast (x : Index) (s : Callers) (m : Nat) : Option Entry :=
  match callerAt x s m with
  | none => none
  | some c =>
    match stretchAt x.toks (c - 2), stretchAt x.toks c, stretchAt x.toks m with
    | some q, some n, some t =>
      if (x.buildsAt c).any (· + 2 == m) then some (.call none q n t)
      else match stretchAt x.toks (c - 5), stretchAt x.toks (m - 2) with
        | some v, some r => some (.call (some (v, r)) q n t)
        | _, _ => none
    | _, _, _ => none

def looseAt (x : Index) (c : Nat) : Bool :=
  namedAt x.toks c && !calledAt x.toks c && !x.declaredAt c &&
    (afterAt x.toks c (.punct '.') || rowAt x.toks (c + 1) [.punct '('])

def gapFast (x : Index) (served : Std.HashSet Nat) (c : Nat) : Option Entry :=
  if namedAt x.toks c then
    if (x.constructsAt c && (!served.contains c || x.escapesAt c)) || looseAt x c then
      match stretchAt x.toks c with
      | some n => some (.gap n)
      | none => none
    else none
  else none

def rawFast (x : Index) (i : Nat) : Option Entry :=
  if afterAt x.toks i (.punct '.') &&
      ((rowAt x.toks i [.word "Invoke"] && calledAt x.toks i &&
          (x.argumentAt (i + 2) 3).isSome) ||
        (rowAt x.toks i [.word "NewStream"] && calledAt x.toks i &&
          (x.argumentAt (i + 2) 2).isSome)) then
    match stretchAt x.toks i with
    | some c =>
      some (.raw (if rowAt x.toks (i - 2) [.ident] then stretchAt x.toks (i - 2) else none) c)
    | none => none
  else none

/-! ## The observations -/

def fieldOf (name : String) (s : Stretch) : Mitos.Field :=
  { name := name, span := { start := s.1, len := bytes s.2 0 }, text := String.ofList s.2 }

def observe : Entry → Mitos.Observation
  | .call none q n m =>
    { type := "grpc.client-call"
      fields := [fieldOf "package" q, fieldOf "constructor" n, fieldOf "method" m] }
  | .call (some (x, r)) q n m =>
    { type := "grpc.client-call"
      fields := [fieldOf "client" x, fieldOf "package" q, fieldOf "constructor" n,
        fieldOf "receiver" r, fieldOf "method" m] }
  | .gap n => { type := "grpc.client-gap", fields := [fieldOf "constructor" n] }
  | .raw none c => { type := "grpc.raw-call", fields := [fieldOf "call" c] }
  | .raw (some r) c =>
    { type := "grpc.raw-call", fields := [fieldOf "receiver" r, fieldOf "call" c] }

def push (e : Option Entry) (out : List Mitos.Observation) : List Mitos.Observation :=
  match e with
  | some e => observe e :: out
  | none => out

/-- From the last position to the first. -/
def emitLoop (x : Index) (s : Callers) (served : Std.HashSet Nat) :
    Nat → List Mitos.Observation → List Mitos.Observation
  | 0, out => out
  | i + 1, out =>
    emitLoop x s served i
      (push (callFast x s i) (push (gapFast x served i) (push (rawFast x i) out)))

def run (s : String) : List Mitos.Observation :=
  let x := index (lexed s.toList)
  let callers := callersLoop x x.toks.size Std.HashMap.emptyWithCapacity
  let served := servedLoop x callers x.toks.size Std.HashSet.emptyWithCapacity
  emitLoop x callers served x.toks.size []

/-! ## The lexer reads the model's tokens -/

theorem bytes_eq (cs : List Char) (n : Nat) : bytes cs n = n + String.utf8Len cs := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih => simp only [bytes, ih, String.utf8Len_cons]; omega

theorem lineLoop_eq (cs acc : List Char) :
    lineLoop cs acc = (acc.reverse ++ cs.takeWhile (· != '\n'), cs.dropWhile (· != '\n')) := by
  induction cs generalizing acc with
  | nil => simp [lineLoop]
  | cons c cs ih =>
    unfold lineLoop
    split <;> simp_all

theorem identLoop_eq (cs acc : List Char) :
    identLoop cs acc = (acc.reverse ++ cs.takeWhile isIdentChar, cs.dropWhile isIdentChar) := by
  induction cs generalizing acc with
  | nil => simp [identLoop]
  | cons c cs ih =>
    unfold identLoop
    split <;> simp_all

theorem blockLoop_eq (cs acc : List Char) :
    blockLoop cs acc = (acc.reverse ++ (blockComment cs).1, (blockComment cs).2) := by
  induction cs generalizing acc with
  | nil => simp [blockLoop, blockComment]
  | cons c cs ih =>
    unfold blockLoop blockComment
    split <;> simp_all

theorem rawLoop_eq (cs acc : List Char) :
    rawLoop cs acc = (rawString cs).map fun r => (acc.reverse ++ r.1, r.2) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    unfold rawLoop rawString
    split
    · simp
    · simp [ih, Function.comp_def]

theorem digitsLoop_eq (exps : List Char) (prev : Char) (cs acc : List Char) :
    digitsLoop exps prev cs acc =
      (acc.reverse ++ (digitsTail exps prev cs).1, (digitsTail exps prev cs).2) := by
  induction cs generalizing acc prev with
  | nil => simp [digitsLoop, digitsTail]
  | cons c cs ih =>
    unfold digitsLoop digitsTail
    split <;> simp_all

/-- No `q` of `cs`, which starts at byte `start`, closes when it stands before byte `e`. -/
def Dead (q : Char) (cs : List Char) (start e : Nat) : Prop :=
  ∀ pre rest, cs = pre ++ q :: rest → start + String.utf8Len pre < e → quoted q rest = none

/-- The three cases of `quoted`, by what the search reads first. -/
theorem quoted_cases (cs : List Char) : cs = [] ∨ (∃ c rest, cs = '\\' :: c :: rest) ∨
    ∃ c rest, cs = c :: rest ∧ ∀ d r, c = '\\' → rest = d :: r → False := by
  match cs with
  | [] => exact .inl rfl
  | [c] => exact .inr (.inr ⟨c, [], rfl, fun _ _ _ h => by cases h⟩)
  | c :: d :: rest =>
    by_cases hc : c = '\\'
    · exact .inr (.inl ⟨d, rest, by rw [hc]⟩)
    · exact .inr (.inr ⟨c, d :: rest, rfl, fun _ _ h _ => hc h⟩)

theorem quotedLoop_eq (q : Char) (cs acc : List Char) :
    quotedLoop q cs acc = (quoted q cs).map fun r => (acc.reverse ++ r.1, r.2) := by
  suffices ∀ n (cs : List Char), cs.length < n → ∀ acc,
      quotedLoop q cs acc = (quoted q cs).map fun r => (acc.reverse ++ r.1, r.2) from
    this _ cs (Nat.lt_succ_self _) acc
  intro n
  induction n with
  | zero => intro cs hl; omega
  | succ n ih =>
    intro cs hl acc
    rcases quoted_cases cs with rfl | ⟨c, rest, rfl⟩ | ⟨c, rest, rfl, hne⟩
    · rfl
    · simp only [List.length_cons] at hl
      rw [quotedLoop, quoted, ih rest (by omega)]
      simp [Function.comp_def]
    · simp only [List.length_cons] at hl
      rw [quotedLoop, quoted, ih rest (by omega)]
      split
      · simp
      · split <;> simp [Function.comp_def]
      all_goals exact hne

/-- Where the search for a closing quote gives up, every quote it passed was escaped, and a search
from there takes the same steps. -/
theorem dead_giveUp {q : Char} (hq : q ≠ '\\') {cs : List Char} (h : quoted q cs = none)
    (o : Nat) : Dead q cs o (giveUp q cs o) := by
  suffices ∀ n (cs : List Char), cs.length < n → quoted q cs = none → ∀ o,
      Dead q cs o (giveUp q cs o) from this _ cs (Nat.lt_succ_self _) h o
  intro n
  induction n with
  | zero => intro cs hl; omega
  | succ n ih =>
    intro cs hl h o pre rest hcs hlt
    rcases quoted_cases cs with rfl | ⟨c, cs', rfl⟩ | ⟨c, cs', rfl, hne⟩
    · simp at hcs
    · simp only [List.length_cons] at hl
      rw [quoted] at h
      rw [giveUp] at hlt
      have h' : quoted q cs' = none := by simpa using h
      match pre, hcs with
      | [], hcs => exact absurd (List.cons.inj hcs).1.symm hq
      | [_], hcs =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcs
        rw [← hcs.2.2]; exact h'
      | a :: b :: pre, hcs =>
        simp only [List.cons_append, List.cons.injEq] at hcs
        obtain ⟨rfl, rfl, hcs⟩ := hcs
        refine ih _ (by omega) h' (o + '\\'.utf8Size + c.utf8Size) pre rest hcs ?_
        simp only [String.utf8Len_cons] at hlt
        omega
    · simp only [List.length_cons] at hl
      rw [quoted.eq_3 _ _ _ hne] at h
      rw [giveUp.eq_3 _ _ _ _ hne] at hlt
      split at h
      · cases h
      · rename_i hcq
        rw [ite_eq_right hcq] at hlt
        split at h
        · rename_i hn
          rw [ite_eq_left hn] at hlt
          omega
        · rename_i hn
          rw [ite_eq_right hn] at hlt
          match pre, hcs with
          | [], hcs => exact absurd (List.cons.inj hcs).1 hcq
          | a :: pre, hcs =>
            simp only [List.cons_append, List.cons.injEq] at hcs
            obtain ⟨rfl, hcs⟩ := hcs
            refine ih _ (by omega) (by simpa using h) (o + c.utf8Size) pre rest hcs ?_
            simp only [String.utf8Len_cons] at hlt
            omega

theorem Dead.zero (q : Char) (cs : List Char) : Dead q cs 0 0 := fun _ _ _ h => by omega

theorem Dead.tail {q : Char} {a b : List Char} {start e : Nat} (h : Dead q (a ++ b) start e) :
    Dead q b (start + String.utf8Len a) e := fun pre rest hb hlt =>
  h (a ++ pre) rest (by rw [hb, List.append_assoc]) (by rw [String.utf8Len_append]; omega)

/-- What is known of the text after a quote holds with the quote, which has no partner either. -/
theorem Dead.cons {q : Char} {cs : List Char} {start e : Nat} (hn : quoted q cs = none)
    (h : Dead q cs (start + q.utf8Size) e) : Dead q (q :: cs) start e := by
  intro pre rest hcs hlt
  match pre, hcs with
  | [], hcs => rw [← (List.cons.inj hcs).2]; exact hn
  | a :: pre, hcs =>
    simp only [List.cons_append, List.cons.injEq] at hcs
    obtain ⟨rfl, hcs⟩ := hcs
    refine h pre rest hcs ?_
    simp only [String.utf8Len_cons] at hlt
    omega

theorem quoteStep_spec {kind : Kind} {q : Char} (hq : q ≠ '\\') {rest : List Char}
    {start dead : Nat} (h : Dead q (q :: rest) start dead) :
    (quoteStep kind q rest start dead).1 = (match quoted q rest with
      | some r => (some kind, q :: r.1, r.2)
      | none => (some .bad, [q], rest)) ∧
    Dead q (q :: rest) start (quoteStep kind q rest start dead).2 := by
  unfold quoteStep
  split
  · rename_i hlt
    rw [h [] rest rfl (by simpa using hlt)]
    exact ⟨rfl, h⟩
  · rw [quotedLoop_eq]
    cases hr : quoted q rest with
    | some r => exact ⟨rfl, h⟩
    | none => exact ⟨rfl, (dead_giveUp hq hr _).cons hr⟩

theorem plainStep_eq (cs : List Char) : plainStep cs = step cs := by
  unfold plainStep
  split
  · rfl
  · simp [step, lineLoop_eq]
  · simp [step, blockLoop_eq]
  · rfl
  · rfl
  · rw [rawLoop_eq, step]
    cases rawString _ <;> rfl
  · rename_i h1 h2 h3 h4 h5
    rw [step]
    · simp only [identLoop_eq, digitsLoop_eq, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
    all_goals assumption

theorem fastStep_spec {cs : List Char} {start dq sq : Nat} (hd : Dead '"' cs start dq)
    (hs : Dead '\'' cs start sq) :
    (fastStep cs start dq sq).1 = step cs ∧ Dead '"' cs start (fastStep cs start dq sq).2.1 ∧
      Dead '\'' cs start (fastStep cs start dq sq).2.2 := by
  unfold fastStep
  split
  · have := quoteStep_spec (kind := .interpreted) (by decide) hd
    exact ⟨this.1, this.2, hs⟩
  · have := quoteStep_spec (kind := .rune) (by decide) hs
    exact ⟨this.1, hd, this.2⟩
  · exact ⟨plainStep_eq _, hd, hs⟩

theorem lexLoop_eq (n : Nat) (cs : List Char) (start dq sq : Nat) (out : Array Token)
    (hd : Dead '"' cs start dq) (hs : Dead '\'' cs start sq) :
    (lexLoop n cs start dq sq out).toList =
      out.toList ++ (lex.go n cs start).filter fun t => t.kind != .comment := by
  induction n generalizing cs start dq sq out with
  | zero => simp [lexLoop, lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lexLoop, lex.go]
    | cons c cs =>
      obtain ⟨h1, h2, h3⟩ := fastStep_spec hd hs
      have hcat := (step_spec (c :: cs) (by simp)).1
      rw [lexLoop, lex.go]
      rcases hf : fastStep (c :: cs) start dq sq with ⟨⟨k, text, rest⟩, dq', sq'⟩
      rw [hf] at h1 h2 h3
      rw [← h1] at hcat ⊢
      simp only at hcat h2 h3
      rw [← hcat] at h2 h3
      cases k with
      | none => simp only [bytes_eq, ih _ _ _ _ _ h2.tail h3.tail]
      | some kind =>
        simp only [bytes_eq, ih _ _ _ _ _ h2.tail h3.tail, List.filter_cons]
        split <;> simp

theorem lexed_toList (cs : List Char) : (lexed cs).toList = tokens cs := by
  unfold lexed tokens lex
  rw [lexLoop_eq _ _ _ _ _ _ (Dead.zero _ _) (Dead.zero _ _)]
  rfl

/-! ## The index answers as the model does -/

theorem rowAt_eq (a : Array Token) (i : Nat) (ps : List Pat) : rowAt a i ps = At a.toList i ps := by
  induction ps generalizing i with
  | nil => simp [rowAt, At, Row]
  | cons p ps ih =>
    rw [rowAt, ih, ← Array.getElem?_toList]
    unfold At
    rcases Nat.lt_or_ge i a.toList.length with h | h
    · rw [List.getElem?_eq_getElem h, List.drop_eq_getElem_cons h, Row]
    · rw [List.getElem?_eq_none h, List.drop_eq_nil_of_le h, Row]
      rfl

theorem afterAt_eq (a : Array Token) (i : Nat) (p : Pat) : afterAt a i p = After a.toList i p := by
  rw [afterAt, After, rowAt_eq]

theorem selectedAt_eq (a : Array Token) (j : Nat) : selectedAt a j = selected a.toList j := by
  rw [selectedAt, selected, rowAt_eq, rowAt_eq]

theorem touchesAt_eq (a : Array Token) (i : Nat) :
    touchesAt a i = touches a.toList i := by
  unfold touches touchesAt
  rw [Array.getElem?_toList, Array.getElem?_toList]
  cases a[i]? <;> cases a[i + 1]? <;> simp [bytes_eq]

theorem calledAt_eq (a : Array Token) (i : Nat) : calledAt a i = called a.toList i := by
  rw [calledAt, called, rowAt_eq, touchesAt_eq]

theorem namedAt_eq (a : Array Token) (i : Nat) :
    namedAt a i = named a.toList i "New" "Client" := by
  unfold namedAt named
  rw [Array.getElem?_toList]
  cases a[i]? <;> rfl

theorem stretchAt_eq (a : Array Token) (i : Nat) : stretchAt a i = textAt a.toList i := by
  unfold stretchAt textAt
  rw [Array.getElem?_toList]
  cases a[i]? <;> rfl

/-- What `closesLoop` holds at position `i`. -/
structure Closing (ts : List Token) (i : Nat) (cl cm : Option Nat)
    (st : List (Option Nat × Option Nat)) : Prop where
  close : closeFrom (ts.drop i) i 0 = cl
  comma : commaFrom (ts.drop i) i 0 = cm
  outer : ∀ d, closeFrom (ts.drop i) i (d + 1) = st[d]?.bind (·.1) ∧
    commaFrom (ts.drop i) i (d + 1) = st[d]?.bind (·.2)

theorem values_cons {n i : Nat} (f : Nat → Option Nat) (h : i < n) :
    (List.range' i (n - i)).map f = f i :: (List.range' (i + 1) (n - (i + 1))).map f := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]

theorem values_get {n : Nat} (f : Nat → Option Nat) (i : Nat) (h : n ≤ i → f i = none) :
    ((List.range' 0 (n - 0)).map f).toArray[i]?.join = f i := by
  rw [List.getElem?_toArray, List.getElem?_map]
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [List.getElem?_range' (by omega)]
    simp
  · rw [List.getElem?_eq_none (by simp; omega), h hi]
    rfl

def commaAt (ts : List Token) (i : Nat) : Option Nat := commaFrom (ts.drop i) i 0

/-- `close` at each position from `i` on. -/
def closesFrom (ts : List Token) (i : Nat) : List (Option Nat) :=
  (List.range' i (ts.length - i)).map (close ts)

def commasFrom (ts : List Token) (i : Nat) : List (Option Nat) :=
  (List.range' i (ts.length - i)).map (commaAt ts)

theorem closesLoop_eq (a : Array Token) (i : Nat) (hi : i ≤ a.toList.length) (cl cm : Option Nat)
    (st : List (Option Nat × Option Nat)) (h : Closing a.toList i cl cm st) :
    closesLoop a i cl cm st (closesFrom a.toList i) (commasFrom a.toList i) =
      (closesFrom a.toList 0, commasFrom a.toList 0) := by
  induction i generalizing cl cm st with
  | zero => simp only [closesLoop]
  | succ i ih =>
    have hlt : i < a.toList.length := hi
    have hd := List.drop_eq_getElem_cons hlt
    obtain ⟨h1, h2, h3⟩ := h
    have hcl : closesFrom a.toList i = _ := values_cons (close a.toList) hlt
    have hcm : commasFrom a.toList i = _ := values_cons (commaAt a.toList) hlt
    rw [← closesFrom] at hcl
    rw [← commasFrom] at hcm
    rw [close, hd, closeFrom, h1] at hcl
    rw [commaAt, hd, commaFrom, h2] at hcm
    unfold closesLoop
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hlt]
    simp only
    generalize a.toList[i] = t at hd hcl hcm
    by_cases ho : isOpen t = true
    · simp only [ho, ite_true, (h3 0).1, (h3 0).2] at hcl hcm ⊢
      match st with
      | [] =>
        simp only [List.getElem?_nil, Option.bind_none] at hcl hcm ⊢
        rw [← hcl, ← hcm]
        refine ih (by omega) _ _ _ ⟨?_, ?_, fun d => ?_⟩
        · rw [hd, closeFrom, ite_eq_left ho, (h3 0).1]; rfl
        · rw [hd, commaFrom, ite_eq_left ho, (h3 0).2]; rfl
        · rw [hd, closeFrom, commaFrom, ite_eq_left ho, ite_eq_left ho, (h3 _).1, (h3 _).2]
          exact ⟨rfl, rfl⟩
      | (x, y) :: st =>
        simp only [List.getElem?_cons_zero, Option.bind_some] at hcl hcm ⊢
        rw [← hcl, ← hcm]
        refine ih (by omega) _ _ _ ⟨?_, ?_, fun d => ?_⟩
        · rw [hd, closeFrom, ite_eq_left ho, (h3 0).1]; rfl
        · rw [hd, commaFrom, ite_eq_left ho, (h3 0).2]; rfl
        · rw [hd, closeFrom, commaFrom, ite_eq_left ho, ite_eq_left ho, (h3 _).1, (h3 _).2]
          exact ⟨rfl, rfl⟩
    · by_cases hc : isClose t = true
      · simp only [ho, hc, ite_true, Bool.false_eq_true, ite_false] at hcl hcm ⊢
        rw [← hcl, ← hcm]
        refine ih (by omega) _ _ _ ⟨?_, ?_, fun d => ?_⟩
        · rw [hd, closeFrom, ite_eq_right ho, ite_eq_left hc, ite_eq_left rfl]
        · rw [hd, commaFrom, ite_eq_right ho, ite_eq_left hc, ite_eq_left rfl]
        · rw [hd, closeFrom, commaFrom, ite_eq_right ho, ite_eq_left hc, ite_eq_right ho,
            ite_eq_left hc, ite_eq_right (Nat.succ_ne_zero d), ite_eq_right (Nat.succ_ne_zero d)]
          cases d with
          | zero => exact ⟨h1, h2⟩
          | succ d => exact h3 d
      · simp only [ho, hc, Bool.false_eq_true, ite_false, decide_true, Bool.true_and] at hcl hcm ⊢
        rw [← hcl, ← hcm]
        refine ih (by omega) _ _ _ ⟨?_, ?_, fun d => ?_⟩
        · rw [hd, closeFrom, ite_eq_right ho, ite_eq_right hc, h1]
          simp
        · rw [hd, commaFrom, ite_eq_right ho, ite_eq_right hc, h2]
          simp
        · rw [hd, closeFrom, commaFrom, ite_eq_right ho, ite_eq_right hc, ite_eq_right ho,
            ite_eq_right hc, ite_eq_right (by simp), ite_eq_right (by simp)]
          exact h3 d

theorem closesLoop_all (a : Array Token) : closesLoop a a.size none none [] [] [] =
    (closesFrom a.toList 0, commasFrom a.toList 0) := by
  have h := closesLoop_eq a a.toList.length (Nat.le_refl _) none none []
    ⟨by rw [List.drop_length, closeFrom], by rw [List.drop_length, commaFrom],
      fun d => by rw [List.drop_length, closeFrom, commaFrom]; exact ⟨rfl, rfl⟩⟩
  simpa [closesFrom, commasFrom] using h

theorem close_end {ts : List Token} {i : Nat} (h : ts.length ≤ i) : close ts i = none := by
  rw [close, List.drop_eq_nil_of_le h, closeFrom]

theorem commaAt_end {ts : List Token} {i : Nat} (h : ts.length ≤ i) : commaAt ts i = none := by
  rw [commaAt, List.drop_eq_nil_of_le h, commaFrom]

/-- The rest of the tokens from `i` on, one token taken. -/
theorem drop_step {ts rest : List Token} {t : Token} {i : Nat} (h : ts.drop i = t :: rest) :
    ts[i]? = some t ∧ i < ts.length ∧ ts.drop (i + 1) = rest := by
  have hlt : i < ts.length := by
    rcases Nat.lt_or_ge i ts.length with hi | hi
    · exact hi
    · rw [List.drop_eq_nil_of_le hi] at h; cases h
  rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at h
  exact ⟨by rw [List.getElem?_eq_getElem hlt, h.1], hlt, h.2⟩

theorem drop_none {ts : List Token} {i : Nat} (h : ts.drop i = []) : ts.length ≤ i := by
  simpa using h

/-- `z` is above exactly what the end of some interface body that starts before `n` is above. -/
def Bodies (ts : List Token) (n z : Nat) : Prop :=
  ∀ k, k < z ↔ ∃ j < n, At ts j [.word "interface", .punct '{'] = true ∧
    ∃ w, close ts (j + 2) = some w ∧ k < w

theorem bodiesLoop_spec (a : Array Token) (cl : Array (Option Nat))
    (hcl : ∀ i, cl[i]?.join = close a.toList i) (rest : List Token) (i z : Nat) (out : Array Nat)
    (hr : a.toList.drop i = rest) (hz : Bodies a.toList i z) (hs : out.size = i)
    (ho : ∀ k < i, ∃ w, out[k]? = some w ∧ Bodies a.toList k w) :
    ∀ k < a.toList.length, ∃ w, (bodiesLoop a cl rest i z out)[k]? = some w ∧
      Bodies a.toList k w := by
  induction rest generalizing i z out with
  | nil => exact fun k hk => ho k (Nat.lt_of_lt_of_le hk (drop_none hr))
  | cons t rest ih =>
    obtain ⟨-, -, hr'⟩ := drop_step hr
    rw [bodiesLoop]
    refine ih _ _ _ hr' ?_ (by simp [hs]) fun k hk => ?_
    · rw [rowAt_eq, hcl]
      intro k
      split
      · rename_i hp
        rw [show ∀ w, k < max z w ↔ k < z ∨ k < w from fun w => by omega, hz k]
        constructor
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by omega, h⟩
          · cases hc : close a.toList (i + 2) with
            | none => rw [hc] at h; exact absurd h (Nat.not_lt_zero _)
            | some w => rw [hc] at h; exact ⟨i, by omega, hp, w, hc, h⟩
        · rintro ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact .inl ⟨j, hj, h⟩
          · obtain ⟨-, w, hw, hk⟩ := h
            exact .inr (by rw [hw]; exact hk)
      · rename_i hp
        rw [hz k]
        constructor
        · rintro ⟨j, hj, h⟩
          exact ⟨j, by omega, h⟩
        · rintro ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact ⟨j, hj, h⟩
          · exact absurd h.1 hp
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨w, hw, hb⟩ := ho k hk
        exact ⟨w, by rw [Array.getElem?_push, ite_eq_right (by omega), hw], hb⟩
      · exact ⟨z, by rw [Array.getElem?_push, ite_eq_left hs.symm], hz⟩

/-- The map holds for each end `r` the first of the positions below `n` that end there. -/
def First (E : Nat → Nat → Prop) (n : Nat) (m : Std.HashMap Nat Nat) : Prop :=
  ∀ r k, (m[r]?).any (· < k) = true ↔ ∃ j < n, j < k ∧ E j r

theorem First.empty (E : Nat → Nat → Prop) : First E 0 Std.HashMap.emptyWithCapacity := by
  intro r k
  simp

theorem First.skip {E : Nat → Nat → Prop} {n : Nat} {m : Std.HashMap Nat Nat} (h : First E n m)
    (hn : ∀ r, ¬E n r) : First E (n + 1) m := by
  intro r k
  rw [h r k]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, by omega, he⟩
  · rintro ⟨j, hj, he⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ⟨j, hj, he⟩
    · exact absurd he.2 (hn r)

theorem First.note {E : Nat → Nat → Prop} {n : Nat} {m : Std.HashMap Nat Nat} (h : First E n m)
    {z : Option Nat} (hz : ∀ r, E n r ↔ z = some r) : First E (n + 1) (noteFirst m z n) := by
  cases z with
  | none => exact h.skip fun r hr => by simpa using (hz r).1 hr
  | some z =>
    intro r k
    have hE : ∀ r, E n r ↔ z = r := fun r => by rw [hz r, Option.some.injEq]
    have split : (∃ j < n + 1, j < k ∧ E j r) ↔ (∃ j < n, j < k ∧ E j r) ∨ (n < k ∧ z = r) := by
      constructor
      · rintro ⟨j, hj, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl ⟨j, hj, he⟩
        · exact .inr ⟨he.1, (hE r).1 he.2⟩
      · rintro (⟨j, hj, he⟩ | ⟨hk, he⟩)
        · exact ⟨j, by omega, he⟩
        · exact ⟨n, by omega, hk, (hE r).2 he⟩
    rw [split, ← h r k, noteFirst, Std.HashMap.getElem?_insertIfNew]
    split
    · rename_i hc
      obtain ⟨hc, hm⟩ := hc
      have hc : z = r := by simpa using hc
      subst hc
      rw [Std.HashMap.getElem?_eq_none hm]
      simp
    · rename_i hc
      constructor
      · exact .inl
      · rintro (h' | ⟨hk, rfl⟩)
        · exact h'
        · have hm : z ∈ m := by simpa using hc
          have hv := Std.HashMap.getElem?_eq_some_getElem hm
          have := (h z (m[z] + 1)).1 (by rw [hv]; simp)
          obtain ⟨j, hj, -, hE'⟩ := this
          refine (h z k).2 ⟨j, hj, by omega, hE'⟩

theorem receiversLoop_spec (a : Array Token) (cl : Array (Option Nat))
    (hcl : ∀ i, cl[i]?.join = close a.toList i) (rest : List Token) (i : Nat) (d : Int)
    (m : Std.HashMap Nat Nat) (hr : a.toList.drop i = rest)
    (hd : (a.toList.take i).foldl
      (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0 = d)
    (hm : First (fun j r => At a.toList j [.word "func", .punct '('] = true ∧
      outside a.toList j = true ∧ close a.toList (j + 2) = some r) i m) :
    First (fun j r => At a.toList j [.word "func", .punct '('] = true ∧
      outside a.toList j = true ∧ close a.toList (j + 2) = some r) a.toList.length
      (receiversLoop a cl rest i d m) := by
  induction rest generalizing i d m with
  | nil =>
    intro r k
    rw [receiversLoop, hm r k]
    have := drop_none hr
    constructor
    · rintro ⟨j, hj, hk, h⟩
      refine ⟨j, ?_, hk, h⟩
      rcases Nat.lt_or_ge j a.toList.length with hj' | hj'
      · exact hj'
      · rw [close_end (by omega)] at h; simp at h
    · rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  | cons t rest ih =>
    obtain ⟨ht, hlt, hr'⟩ := drop_step hr
    rw [receiversLoop]
    refine ih _ _ _ hr' ?_ ?_
    · rw [List.take_add_one, ht, List.foldl_append, hd]
      rfl
    · have ho : outside a.toList i = (d == 0) := by rw [outside, hd]
      rw [rowAt_eq, hcl]
      split
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        exact hm.note fun r => by simp only [hp.1, ho, hp.2, true_and]
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        exact hm.skip fun r h => hp ⟨h.1, ho ▸ h.2.1⟩

theorem groupsLoop_spec (a : Array Token) (cl : Array (Option Nat))
    (hcl : ∀ i, cl[i]?.join = close a.toList i) (rest : List Token) (i : Nat)
    (m : Std.HashMap Nat Nat) (hr : a.toList.drop i = rest)
    (hm : First (fun j r => At a.toList j [.word "const", .punct '('] = true ∧
      close a.toList (j + 2) = some r) i m) :
    First (fun j r => At a.toList j [.word "const", .punct '('] = true ∧
      close a.toList (j + 2) = some r) a.toList.length (groupsLoop a cl rest i m) := by
  induction rest generalizing i m with
  | nil =>
    intro r k
    rw [groupsLoop, hm r k]
    have := drop_none hr
    constructor
    · rintro ⟨j, hj, hk, h⟩
      refine ⟨j, ?_, hk, h⟩
      rcases Nat.lt_or_ge j a.toList.length with hj' | hj'
      · exact hj'
      · rw [close_end (by omega)] at h; simp at h
    · rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  | cons t rest ih =>
    obtain ⟨-, -, hr'⟩ := drop_step hr
    rw [groupsLoop]
    refine ih _ _ hr' ?_
    rw [rowAt_eq, hcl]
    split
    · rename_i hp
      exact hm.note fun r => by simp only [hp, true_and]
    · rename_i hp
      exact hm.skip fun r h => hp h.1

/-- The token at `j` is not what the name of an imported package can be. -/
def Taken (ts : List Token) (j : Nat) (w : List Char) : Prop :=
  (∃ t, ts[j]? = some t ∧ t.text = w) ∧
    (After ts j (.punct '.') || selected ts j || At ts (j + 1) [.string]) = false

theorem takenLoop_spec (a : Array Token) (rest : List Token) (i : Nat)
    (s : Std.HashSet (List Char)) (hr : a.toList.drop i = rest)
    (hs : ∀ w, w ∈ s ↔ ∃ j < i, Taken a.toList j w) :
    ∀ w, w ∈ takenLoop a rest i s ↔ ∃ j < a.toList.length, Taken a.toList j w := by
  induction rest generalizing i s with
  | nil =>
    intro w
    rw [takenLoop, hs w]
    have := drop_none hr
    constructor
    · rintro ⟨j, -, h⟩
      obtain ⟨t, ht, -⟩ := h.1
      exact ⟨j, (List.getElem?_eq_some_iff.1 ht).1, h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  | cons t rest ih =>
    obtain ⟨ht, hlt, hr'⟩ := drop_step hr
    rw [takenLoop]
    refine ih _ _ hr' fun w => ?_
    rw [afterAt_eq, selectedAt_eq, rowAt_eq]
    have split : (∃ j < i + 1, Taken a.toList j w) ↔
        (∃ j < i, Taken a.toList j w) ∨ Taken a.toList i w := by
      constructor
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl ⟨j, hj, h⟩
        · exact .inr h
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, by omega, h⟩
        · exact ⟨i, by omega, h⟩
    rw [split, ← hs w]
    split
    · rename_i hp
      exact ⟨.inl, fun h => h.elim id fun h => by rw [h.2] at hp; cases hp⟩
    · rename_i hp
      rw [Std.HashSet.mem_insert]
      constructor
      · rintro (h | h)
        · exact .inr ⟨⟨t, ht, by simpa using h⟩, by simpa using hp⟩
        · exact .inl h
      · rintro (h | ⟨⟨u, hu, hw⟩, -⟩)
        · exact .inr h
        · rw [ht] at hu
          cases hu
          exact .inl (by simpa using hw)

/-- The text `w` stands at `j`, with no dot before it. -/
def Use (ts : List Token) (w : List Char) (j : Nat) : Prop :=
  (∃ t, ts[j]? = some t ∧ t.text = w) ∧ After ts j (.punct '.') = false

/-- The first use from `i` on. -/
def NextUse (ts : List Token) (w : List Char) (i : Nat) : Option Nat → Prop
  | none => ∀ j, i ≤ j → ¬Use ts w j
  | some j => i ≤ j ∧ Use ts w j ∧ ∀ k, i ≤ k → k < j → ¬Use ts w k

theorem NextUse.skip {ts : List Token} {w : List Char} {i : Nat} {o : Option Nat}
    (h : NextUse ts w (i + 1) o) (hi : ¬Use ts w i) : NextUse ts w i o := by
  have hk (k : Nat) (h1 : i ≤ k) : k = i ∨ i + 1 ≤ k := by omega
  cases o with
  | none =>
    intro j hj
    rcases hk j hj with rfl | hj
    · exact hi
    · exact h j hj
  | some j =>
    refine ⟨by have := h.1; omega, h.2.1, fun k h1 h2 => ?_⟩
    rcases hk k h1 with rfl | h1
    · exact hi
    · exact h.2.2 k h1 h2

theorem nextsLoop_spec (a : Array Token) (i : Nat) (hi : i ≤ a.toList.length)
    (m : Std.HashMap (List Char) Nat) (out : List (Option Nat))
    (hm : ∀ w, NextUse a.toList w i m[w]?)
    (ho : ∀ k t, i ≤ k → a.toList[k]? = some t →
      ∃ o, out[k - i]? = some o ∧ NextUse a.toList t.text (k + 1) o) :
    ∀ k t, a.toList[k]? = some t →
      ∃ o, (nextsLoop a i m out)[k]? = some o ∧ NextUse a.toList t.text (k + 1) o := by
  induction i generalizing m out with
  | zero => exact fun k t ht => ho k t (Nat.zero_le _) ht
  | succ i ih =>
    have hlt : i < a.toList.length := hi
    have hstep : nextsLoop a (i + 1) m out =
        nextsLoop a i (if afterAt a i (.punct '.') then m else m.insert a.toList[i].text i)
          (m[a.toList[i].text]? :: out) := by
      rw [nextsLoop, ← Array.getElem?_toList, List.getElem?_eq_getElem hlt]
      simp only
      split <;> simp_all
    rw [hstep, afterAt_eq]
    refine ih (by omega) _ _ (fun w => ?_) fun k t hk ht => ?_
    · split
      · rename_i hp
        exact (hm w).skip fun h => by rw [h.2] at hp; cases hp
      · rename_i hp
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i hw
          have hw : a.toList[i].text = w := by simpa using hw
          exact ⟨Nat.le_refl _, ⟨⟨_, List.getElem?_eq_getElem hlt, hw⟩, by simpa using hp⟩,
            fun k h1 h2 => by omega⟩
        · rename_i hw
          refine (hm w).skip fun h => hw ?_
          obtain ⟨⟨t, ht, rfl⟩, -⟩ := h
          rw [List.getElem?_eq_getElem hlt] at ht
          cases ht
          simp
    · rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · rw [List.getElem?_eq_getElem hlt] at ht
        cases ht
        exact ⟨_, by simp, hm _⟩
      · obtain ⟨o, h1, h2⟩ := ho k t hk ht
        exact ⟨o, by rw [show k - i = (k - (i + 1)) + 1 by omega]; simpa using h1, h2⟩

/-- What the index of `ts` holds. -/
structure Index.Ok (x : Index) (ts : List Token) : Prop where
  toks : x.toks.toList = ts
  closes : ∀ i, x.closes[i]?.join = close ts i
  commas : ∀ i, x.commas[i]?.join = commaAt ts i
  bodies : ∀ k < ts.length, ∃ w, x.bodies[k]? = some w ∧ Bodies ts k w
  receivers : First (fun j r => At ts j [.word "func", .punct '('] = true ∧
    outside ts j = true ∧ close ts (j + 2) = some r) ts.length x.receivers
  groups : First (fun j r => At ts j [.word "const", .punct '('] = true ∧
    close ts (j + 2) = some r) ts.length x.groups
  taken : ∀ w, w ∈ x.taken ↔ ∃ j < ts.length, Taken ts j w
  nexts : ∀ k t, ts[k]? = some t →
    ∃ o, x.nexts[k]? = some o ∧ NextUse ts t.text (k + 1) o

theorem index_ok (a : Array Token) : (index a).Ok a.toList := by
  have hcl (i : Nat) : (closesLoop a a.size none none [] [] []).1.toArray[i]?.join =
      close a.toList i := by
    rw [closesLoop_all]
    exact values_get _ _ close_end
  have hcm (i : Nat) : (closesLoop a a.size none none [] [] []).2.toArray[i]?.join =
      commaAt a.toList i := by
    rw [closesLoop_all]
    exact values_get _ _ commaAt_end
  have hn : a.size = a.toList.length := by simp
  refine ⟨rfl, hcl, hcm, ?_, ?_, ?_, ?_, ?_⟩
  · exact bodiesLoop_spec a _ hcl _ 0 0 _ rfl (fun k => by simp) rfl (fun k hk => by omega)
  · exact receiversLoop_spec a _ hcl _ 0 0 _ rfl rfl (First.empty _)
  · exact groupsLoop_spec a _ hcl _ 0 _ rfl (First.empty _)
  · exact takenLoop_spec a _ 0 _ rfl (fun w => by simp)
  · intro k t ht
    change ∃ o, (nextsLoop a a.size _ []).toArray[k]? = some o ∧ _
    rw [List.getElem?_toArray, hn]
    refine nextsLoop_spec a _ (Nat.le_refl _) _ _ (fun w => ?_) (fun k t hk ht => ?_) k t ht
    · rw [Std.HashMap.getElem?_emptyWithCapacity]
      intro j hj h
      obtain ⟨⟨t, ht, -⟩, -⟩ := h
      rw [List.getElem?_eq_none hj] at ht
      cases ht
    · rw [List.getElem?_eq_none hk] at ht
      cases ht

namespace Index

variable {x : Index} {ts : List Token}

theorem Ok.row_eq (h : x.Ok ts) (i : Nat) (ps : List Pat) : rowAt x.toks i ps = At ts i ps := by
  rw [rowAt_eq, h.toks]

theorem Ok.after_eq (h : x.Ok ts) (i : Nat) (p : Pat) : afterAt x.toks i p = After ts i p := by
  rw [afterAt_eq, h.toks]

theorem Ok.sel_eq (h : x.Ok ts) (i : Nat) : selectedAt x.toks i = selected ts i := by
  rw [selectedAt_eq, h.toks]

theorem Ok.touch_eq (h : x.Ok ts) (i : Nat) : touchesAt x.toks i = touches ts i := by
  rw [touchesAt_eq, h.toks]

theorem Ok.call_eq (h : x.Ok ts) (i : Nat) : calledAt x.toks i = called ts i := by
  rw [calledAt_eq, h.toks]

theorem Ok.name_eq (h : x.Ok ts) (i : Nat) : namedAt x.toks i = named ts i "New" "Client" := by
  rw [namedAt_eq, h.toks]

theorem Ok.stretch_eq (h : x.Ok ts) (i : Nat) : stretchAt x.toks i = textAt ts i := by
  rw [stretchAt_eq, h.toks]

theorem Ok.get_eq (h : x.Ok ts) (i : Nat) : x.toks[i]? = ts[i]? := by
  rw [← h.toks, Array.getElem?_toList]

theorem Ok.closeAt_eq (h : x.Ok ts) (i : Nat) : x.closeAt i = close ts i := h.closes i

theorem Ok.argument_eq (h : x.Ok ts) (i k : Nat) : x.argumentAt i k = argument ts i k := by
  induction k generalizing i with
  | zero =>
    rw [argumentAt, Models.GoScope.argument, h.get_eq]
    cases ts[i]? <;> rfl
  | succ k ih =>
    rw [argumentAt, Models.GoScope.argument, h.commas, commaAt]
    cases commaFrom (ts.drop i) i 0 with
    | none => rfl
    | some a => exact ih _

theorem someFrom_iff {p : Nat → Bool} {a b : Nat} :
    someFrom p a b = true ↔ ∃ j, a ≤ j ∧ j < b ∧ p j = true := by
  unfold someFrom
  rw [Bool.not_eq_true', ← Bool.not_eq_true, allFrom_iff]
  simp

theorem Ok.declared_eq (h : x.Ok ts) {n : Nat} (hn : n < ts.length) :
    x.declaredAt n = declared ts n := by
  unfold declaredAt Models.GoScope.declared
  rw [h.after_eq, h.after_eq]
  by_cases hp : After ts n (.punct ')') = true
  · have h0 : 0 < n := by
      unfold After at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1
    congr 1
    · congr 2
      rw [Bool.eq_iff_iff, h.receivers, someFrom_iff]
      constructor
      · rintro ⟨j, -, hj, h1, h2, h3⟩
        exact ⟨j, Nat.zero_le _, hj, by simp [h1, h2, h3]⟩
      · rintro ⟨j, -, hj, hk⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        exact ⟨j, by omega, hj, hk.1.1, hk.1.2, hk.2⟩
    · exact bodies_eq h hn
  · rw [Bool.not_eq_true] at hp
    rw [hp, Bool.false_and, Bool.false_and, bodies_eq h hn]
where
  bodies_eq (h : x.Ok ts) {n : Nat} (hn : n < ts.length) : (x.bodies[n]?).any (n < ·) =
      someFrom (fun j => At ts j [.word "interface", .punct '{'] &&
        (close ts (j + 2)).any (n < ·)) 0 n := by
    obtain ⟨w, hw, hb⟩ := h.bodies n hn
    rw [hw, Bool.eq_iff_iff, someFrom_iff]
    simp only [Option.any_some, decide_eq_true_eq, hb n, Bool.and_eq_true, Option.any_eq_true]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, Nat.zero_le _, hj, h1, h2⟩
    · rintro ⟨j, -, hj, h1, h2⟩
      exact ⟨j, hj, h1, h2⟩

theorem close_lt {ts : List Token} {i z : Nat} (h : close ts i = some z) : i < ts.length := by
  rcases Nat.lt_or_ge i ts.length with hi | hi
  · exact hi
  · rw [close_end hi] at h; cases h

theorem Ok.const_eq (h : x.Ok ts) (j : Nat) : x.inConst j = inGroup ts "const" '(' j := by
  unfold inConst inGroup
  rw [h.closeAt_eq, Bool.eq_iff_iff, someFrom_iff]
  cases hz : close ts j with
  | none => simp
  | some z =>
    simp only [h.groups z j]
    constructor
    · rintro ⟨k, -, hk, h1, h2⟩
      exact ⟨k, Nat.zero_le _, hk, by simp [h1, h2]⟩
    · rintro ⟨k, -, hk, h1⟩
      simp only [Bool.and_eq_true, Option.any_eq_true, Option.any_some, beq_iff_eq] at h1
      obtain ⟨h1, w, h2, rfl⟩ := h1
      exact ⟨k, by have := close_lt h2; omega, hk, h1, h2⟩

theorem Ok.reads_eq (h : x.Ok ts) (j : Nat) : x.readsAt j = reads ts j := by
  unfold readsAt Models.GoScope.reads isHeader
  simp only [h.after_eq, h.sel_eq, h.row_eq, h.touch_eq, h.const_eq]

theorem Ok.constructs_eq (h : x.Ok ts) (c : Nat) : x.constructsAt c = constructs ts c := by
  unfold constructsAt Models.GoGrpcClient.constructs
  simp only [h.name_eq, h.call_eq, h.argument_eq]
  cases hn : named ts c "New" "Client" with
  | false => rfl
  | true => rw [h.declared_eq (named_lt hn)]
where
  named_lt {ts : List Token} {c : Nat} (hn : named ts c "New" "Client" = true) :
      c < ts.length := by
    unfold named at hn
    obtain ⟨t, ht, -⟩ := (Option.any_eq_true _ _).1 hn
    exact (List.getElem?_eq_some_iff.1 ht).1

theorem Ok.imported_eq (h : x.Ok ts) (q : Nat) : x.importedAt q = imported ts q := by
  unfold importedAt Models.GoScope.imported
  rw [h.get_eq, Bool.eq_iff_iff, allFrom_iff]
  cases ht : ts[q]? with
  | none => simp [same, ht]
  | some t =>
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hk : (t.kind == .ident) = true
    · have hm : (x.taken.contains t.text = false) ↔ ¬∃ j < ts.length, Taken ts j t.text := by
        rw [← h.taken t.text, ← Std.HashSet.contains_iff_mem, Bool.not_eq_true]
      rw [hk, hm]
      simp only [Bool.true_eq_false, false_or]
      constructor
      · intro hn j _ hj
        by_cases hs : same ts q j = true
        · refine Classical.byContradiction fun hc => hn ⟨j, hj, ?_, ?_⟩
          · simp only [same, ht, hk, Option.any_some, Bool.true_and, Option.any_eq_true,
              beq_iff_eq] at hs
            exact hs.imp fun _ h => ⟨h.1, h.2.symm⟩
          · simp only [hs, Bool.not_true, Bool.false_or, Bool.not_eq_true] at hc
            exact hc
        · simp [hs]
      · rintro hn ⟨j, hj, ⟨u, hu, hw⟩, hb⟩
        have := hn j (Nat.zero_le _) hj
        simp only [same, ht, hu, hk, hw, Option.any_some, beq_self_eq_true, Bool.and_self,
          Bool.not_true, Bool.false_or] at this
        rw [this] at hb
        cases hb
    · simp only [Bool.not_eq_true] at hk
      simp [same, ht, hk]

theorem Ok.builds_eq (h : x.Ok ts) (c : Nat) : x.buildsAt c = builds ts c := by
  unfold buildsAt Models.GoGrpcClient.builds
  simp only [h.constructs_eq, h.row_eq, h.after_eq, h.imported_eq, h.closeAt_eq]

theorem Ok.binds_eq (h : x.Ok ts) (c : Nat) : x.bindsAt c = binds ts c := by
  unfold bindsAt Models.GoGrpcClient.binds inHeaderAt inHeader
  simp only [h.builds_eq, h.row_eq, h.after_eq]
  split
  · cases builds ts c with
    | none => rfl
    | some e =>
      simp only [Option.filter_some]
      split <;> simp_all
  · rfl

theorem closeFrom_ge {l : List Token} {i d z : Nat} (h : closeFrom l i d = some z) : i ≤ z := by
  induction l generalizing i d with
  | nil => cases h
  | cons t l ih =>
    unfold closeFrom at h
    split at h
    · exact Nat.le_of_succ_le (ih h)
    · split at h
      · split at h
        · cases h; exact Nat.le_refl _
        · exact Nat.le_of_succ_le (ih h)
      · split at h
        · cases h; exact Nat.le_refl _
        · exact Nat.le_of_succ_le (ih h)

theorem close_ge {ts : List Token} {i z : Nat} (h : close ts i = some z) : i ≤ z := closeFrom_ge h

theorem use_lt {ts : List Token} {w : List Char} {j : Nat} (h : Use ts w j) : j < ts.length := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 ht).1

theorem Ok.next_eq (h : x.Ok ts) {w : List Char} {j : Nat} (hj : Use ts w j) :
    NextUse ts w (j + 1) x.nexts[j]?.join := by
  obtain ⟨⟨t, ht, rfl⟩, -⟩ := hj
  obtain ⟨o, ho, hn⟩ := h.nexts j t ht
  rw [ho]
  exact hn

theorem usesLoop_spec (h : x.Ok ts) (w : List Char) (e z n lo : Nat) (o : Option Nat)
    (out : List Nat) (ho : NextUse ts w lo o) (hf : ts.length < n + lo) (m : Nat)
    (hn : 0 < n) :
    m ∈ x.usesLoop e z n o out ↔
      (∀ j, lo ≤ j → e < j → j < z → Use ts w j → reads ts j = true) ∧
        (m ∈ out ∨ ∃ j, lo ≤ j ∧ Use ts w j ∧ m = j + 2 ∧ e < j + 2 ∧ j + 2 < z) := by
  induction n generalizing lo o out with
  | zero => omega
  | succ n ih =>
    cases o with
    | none =>
      rw [usesLoop]
      constructor
      · exact fun hm => ⟨fun j hj _ _ hu => absurd hu (ho j hj), .inl hm⟩
      · rintro ⟨-, hm | ⟨j, hj, hu, -⟩⟩
        · exact hm
        · exact absurd hu (ho j hj)
    | some j =>
      obtain ⟨h1, h2, h3⟩ := ho
      have hjl := use_lt h2
      -- a use from `lo` on is `j` or comes after it
      have hc (k : Nat) (hk : lo ≤ k) (hu : Use ts w k) : k = j ∨ j + 1 ≤ k := by
        rcases Nat.lt_or_ge k j with hkj | hkj
        · exact absurd hu (h3 k hk hkj)
        · omega
      rw [usesLoop, h.reads_eq]
      split
      · rename_i hz
        constructor
        · refine fun hm => ⟨fun k hk _ hkz hu => ?_, .inl hm⟩
          have := hc k hk hu
          omega
        · rintro ⟨-, hm | ⟨k, hk, hu, -, -, hkz⟩⟩
          · exact hm
          · have := hc k hk hu
            omega
      · rename_i hz
        split
        · rename_i hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
          constructor
          · exact fun hm => absurd hm List.not_mem_nil
          · rintro ⟨hr, -⟩
            rw [hr j h1 hb.1 (by omega) h2] at hb
            cases hb.2
        · rename_i hb
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and,
            Bool.not_eq_false] at hb
          rw [ih (j + 1) _ _ (h.next_eq h2) (by omega) (by omega)]
          constructor
          · rintro ⟨hr, hm⟩
            refine ⟨fun k hk he hkz hu => ?_, ?_⟩
            · rcases hc k hk hu with rfl | hk
              · exact hb he
              · exact hr k hk he hkz hu
            · rcases hm with hm | ⟨k, hk, hm⟩
              · split at hm
                · rename_i hr
                  rcases List.mem_cons.1 hm with rfl | hm
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
                    exact .inr ⟨j, h1, h2, rfl, hr⟩
                  · exact .inl hm
                · exact .inl hm
              · exact .inr ⟨k, by omega, hm⟩
          · rintro ⟨hr, hm⟩
            refine ⟨fun k hk => hr k (by omega), ?_⟩
            rcases hm with hm | ⟨k, hk, hu, rfl, h4, h5⟩
            · left
              split
              · exact List.mem_cons_of_mem _ hm
              · exact hm
            · rcases hc k hk hu with rfl | hk
              · left
                rw [ite_eq_left (by simp [h4, h5])]
                exact List.mem_cons_self
              · exact .inr ⟨k, hk, hu, rfl, h4, h5⟩

theorem escapesLoop_spec (h : x.Ok ts) (w : List Char) (e z n lo : Nat) (o : Option Nat)
    (ho : NextUse ts w lo o) (hf : ts.length < n + lo) (hn : 0 < n) :
    x.escapesLoop e z n o = true ↔ ∃ j, lo ≤ j ∧ e < j ∧ j < z ∧ Use ts w j ∧
      (At ts (j + 1) [.punct '.', .ident] && called ts (j + 2)) = false := by
  induction n generalizing lo o with
  | zero => omega
  | succ n ih =>
    cases o with
    | none =>
      rw [escapesLoop]
      refine ⟨fun h => (by cases h), ?_⟩
      rintro ⟨j, hj, -, -, hu, -⟩
      exact absurd hu (ho j hj)
    | some j =>
      obtain ⟨h1, h2, h3⟩ := ho
      have hjl := use_lt h2
      have hc (k : Nat) (hk : lo ≤ k) (hu : Use ts w k) : k = j ∨ j + 1 ≤ k := by
        rcases Nat.lt_or_ge k j with hkj | hkj
        · exact absurd hu (h3 k hk hkj)
        · omega
      rw [escapesLoop, h.row_eq, h.call_eq]
      split
      · refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨k, hk, -, hkz, hu, -⟩
        have := hc k hk hu
        omega
      · rename_i hz
        split
        · rename_i hb
          rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
          exact ⟨fun _ => ⟨j, h1, hb.1, by omega, h2, hb.2⟩, fun _ => rfl⟩
        · rename_i hb
          rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
          rw [ih (j + 1) _ (h.next_eq h2) (by omega) (by omega)]
          constructor
          · rintro ⟨k, hk, hr⟩
            exact ⟨k, by omega, hr⟩
          · rintro ⟨k, hk, he, hkz, hu, hr⟩
            rcases hc k hk hu with rfl | hk
            · exact absurd ⟨he, hr⟩ hb
            · exact ⟨k, hk, he, hkz, hu, hr⟩

/-- Where a constructor binds, the variable is an identifier five tokens before. -/
theorem binds_parts {c e : Nat} (h : binds ts c = some e) :
    5 ≤ c ∧ c + 2 ≤ e ∧ ∃ t, ts[c - 5]? = some t ∧ (t.kind == .ident) = true := by
  unfold binds at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨hc.1.1, ?_, ?_⟩
    · have := (Option.filter_eq_some_iff.1 h).1
      unfold builds at this
      split at this
      · exact close_ge this
      · cases this
    · have ha := hc.1.2
      unfold At at ha
      rcases Nat.lt_or_ge (c - 5) ts.length with hl | hl
      · rw [List.drop_eq_getElem_cons hl, Row, Bool.and_eq_true] at ha
        exact ⟨_, List.getElem?_eq_getElem hl, ha.1⟩
      · rw [List.drop_eq_nil_of_le hl, Row] at ha
        cases ha
  · cases h

theorem same_use {i j : Nat} {t : Token} (ht : ts[i]? = some t) (hk : (t.kind == .ident) = true) :
    (same ts i j && !After ts j (.punct '.')) = true ↔ Use ts t.text j := by
  simp only [same, ht, hk, Use, Option.any_some, Bool.true_and, Bool.and_eq_true,
    Option.any_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨u, h1, h2⟩, h3⟩
    exact ⟨⟨u, h1, h2.symm⟩, h3⟩
  · rintro ⟨⟨u, h1, h2⟩, h3⟩
    exact ⟨⟨u, h1, h2.symm⟩, h3⟩

theorem Ok.first_eq (h : x.Ok ts) {i : Nat} {t : Token} (ht : ts[i]? = some t) :
    NextUse ts t.text (i + 1) x.nexts[i]?.join := by
  obtain ⟨o, ho, hn⟩ := h.nexts i t ht
  rw [ho]
  exact hn

theorem Ok.size_eq (h : x.Ok ts) : x.toks.size = ts.length := by
  rw [← h.toks, Array.length_toList]

theorem Ok.escapes_eq (h : x.Ok ts) (c : Nat) : x.escapesAt c = escapes ts c := by
  unfold escapesAt Models.GoGrpcClient.escapes
  rw [h.binds_eq]
  cases hb : binds ts c with
  | none => rfl
  | some e =>
    simp only [Option.any_some, h.closeAt_eq]
    cases close ts (e + 1) with
    | none => rfl
    | some z =>
      obtain ⟨h5, he, t, ht, hk⟩ := binds_parts hb
      simp only [Option.any_some]
      rw [Bool.eq_iff_iff, escapesLoop_spec h t.text e z _ (c - 5 + 1) _ (h.first_eq ht)
        (by rw [h.size_eq]; omega) (Nat.succ_pos _), someFrom_iff]
      constructor
      · rintro ⟨j, -, h1, h2, hu, hr⟩
        exact ⟨j, h1, h2, by rw [(same_use ht hk).2 hu, hr]; rfl⟩
      · rintro ⟨j, h1, h2, hr⟩
        rw [Bool.and_eq_true, same_use ht hk, Bool.not_eq_true'] at hr
        exact ⟨j, by omega, h1, h2, hr.1, hr.2⟩

theorem Ok.bound_eq (h : x.Ok ts) (c m : Nat) : m ∈ x.boundTo c ↔ callsBound ts c m = true := by
  unfold boundTo callsBound
  rw [h.binds_eq]
  cases hb : binds ts c with
  | none => simp
  | some e =>
    simp only [h.closeAt_eq, Option.any_some]
    cases close ts (e + 1) with
    | none => simp
    | some z =>
      obtain ⟨h5, he, t, ht, hk⟩ := binds_parts hb
      simp only [Option.any_some]
      rw [usesLoop_spec h t.text e z _ (c - 5 + 1) _ _ (h.first_eq ht) (by rw [h.size_eq]; omega) _
        (Nat.succ_pos _)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      have hkept : kept ts (c - 5) (e + 1) z = true ↔
          ∀ j, c - 5 + 1 ≤ j → e < j → j < z → Use ts t.text j → reads ts j = true := by
        unfold kept
        rw [allFrom_iff]
        constructor
        · intro hr j _ h1 h2 hu
          have := hr j h1 h2
          have hs := (same_use ht hk).2 hu
          rw [Bool.and_eq_true] at hs
          simpa [hs.1] using this
        · intro hr j h1 h2
          by_cases ha : After ts j (.punct '.') = true
          · simp [reads, ha]
          · by_cases hs : same ts (c - 5) j = true
            · rw [hr j (by omega) h1 h2 ((same_use ht hk).1 (by simp [hs, ha]))]
              simp
            · simp [hs]
      rw [hkept]
      constructor
      · rintro ⟨hr, hm | ⟨j, h1, hu, rfl, h3, h4⟩⟩
        · exact absurd hm List.not_mem_nil
        · have hs := (same_use ht hk).2 hu
          rw [Bool.and_eq_true] at hs
          exact ⟨by omega, hs.1, hs.2, h3, h4, hr⟩
      · rintro ⟨h1, h2, h3, h4, h6, hr⟩
        refine ⟨hr, .inr ⟨m - 2, by omega, (same_use ht hk).1 (by rw [h2, h3]; rfl), by omega,
          by omega, by omega⟩⟩

theorem Ok.methods_eq (h : x.Ok ts) (c m : Nat) :
    m ∈ x.methodsOf c ↔ (callsBuilt ts c m || callsBound ts c m) = true := by
  unfold methodsOf callsBuilt
  rw [h.builds_eq, Bool.or_eq_true, ← h.bound_eq]
  cases builds ts c with
  | none => simp
  | some e =>
    simp only [List.mem_cons, Option.any_some, beq_iff_eq]
    exact or_congr eq_comm Iff.rfl

end Index

/-! ## What the model states, in order -/

/-- What the model states, position by position. -/
def spec (s : List Char) : List Mitos.Observation :=
  ((List.range (tokens s).length).flatMap (entriesAt (tokens s))).map Entry.observation

theorem mem_spec {s : String} {o : Mitos.Observation} : o ∈ spec s.toList ↔ model.Holds s o := by
  simp only [spec, model, States, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]

theorem site_start {ts : List Token} {i : Nat} {e : Entry} (h : e ∈ entriesAt ts i) :
    ∃ t, ts[i]? = some t ∧ e.site.1 = t.start := by
  obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 (entriesAt_site h)
  exact ⟨t, ht, by rw [← h]⟩

theorem before_same {ts : List Token} {i : Nat} :
    (entriesAt ts i).Pairwise
      fun a b => Mitos.Before types a.observation b.observation := by
  have key : ∀ a ∈ entriesAt ts i, ∀ b ∈ entriesAt ts i, a.typeName ≠ b.typeName →
      Mitos.Before types a.observation b.observation := by
    intro a ha b hb ht x hx y hy
    obtain ⟨t, h1, h2⟩ := site_start ha
    obtain ⟨u, h3, h4⟩ := site_start hb
    rw [h1] at h3
    cases h3
    rw [site_observation, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    refine ⟨by simp [h2, h4], fun h => absurd h ?_⟩
    simpa only [observation_type] using ht
  refine List.Pairwise.imp_of_mem (R := fun a b => a.typeName ≠ b.typeName)
    (fun ha hb h => key _ ha _ hb h) ?_
  have hc : ∀ e ∈ (callAt ts i).toList, e.typeName = "grpc.client-call" := by
    intro e he
    obtain ⟨_, _, _, _, _, -, -, -, -, rfl, -⟩ := callAt_parts (Option.mem_toList.1 he)
    rfl
  have hg : ∀ e ∈ (gapAt ts i).toList, e.typeName = "grpc.client-gap" := by
    intro e he
    obtain ⟨_, -, rfl⟩ := gapAt_parts (Option.mem_toList.1 he)
    rfl
  have hr : ∀ e ∈ (rawAt ts i).toList, e.typeName = "grpc.raw-call" := by
    intro e he
    obtain ⟨_, _, -, rfl, -⟩ := rawAt_parts (Option.mem_toList.1 he)
    rfl
  have one (o : Option Entry) : o.toList.Pairwise fun a b => a.typeName ≠ b.typeName := by
    cases o <;> simp
  unfold entriesAt
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨one _, one _, ?_⟩, one _, ?_⟩
  · intro a ha b hb
    rw [hc a ha, hg b hb]
    decide
  · intro a ha b hb
    rw [hr b hb]
    rcases List.mem_append.1 ha with ha | ha
    · rw [hc a ha]; decide
    · rw [hg a ha]; decide

theorem before_later {cs : List Char} {i j : Nat} {a b : Entry} (hij : i < j)
    (ha : a ∈ entriesAt (tokens cs) i) (hb : b ∈ entriesAt (tokens cs) j) :
    Mitos.Before types a.observation b.observation := by
  obtain ⟨t, h1, h2⟩ := site_start ha
  obtain ⟨u, h3, h4⟩ := site_start hb
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 h3
  have := List.pairwise_iff_getElem.1 (tokens_sorted cs) i j li lj hij
  refine Mitos.Before.of_lt fun x hx y hy => ?_
  rw [site_observation, Option.mem_def, Option.some.injEq] at hx hy
  subst hx hy
  simpa only [h2, h4] using this

theorem spec_anchored (s : String) :
    (∀ o ∈ spec s.toList, Mitos.Conforms types o ∧ Mitos.FieldsRead s o) ∧
      (spec s.toList).Pairwise (Mitos.Before types) := by
  constructor
  · intro o ho
    obtain ⟨e, he, rfl⟩ := mem_spec.1 ho
    exact ⟨conforms e, states_read he⟩
  · unfold spec
    rw [List.pairwise_map, List.pairwise_flatMap]
    refine ⟨fun i _ => before_same, ?_⟩
    exact List.pairwise_lt_range.imp fun hij a ha b hb => before_later hij ha hb

/-! ## One constructor for each method -/

/-- What the map says of a method when `P` holds of its constructors: of none, one or more. -/
def Knows (P : Nat → Prop) : Option (Option Nat) → Prop
  | none => ∀ c, ¬P c
  | some (some c) => P c ∧ ∀ d, P d → d = c
  | some none => ∃ c d, c ≠ d ∧ P c ∧ P d

theorem Knows.congr {P Q : Nat → Prop} {o : Option (Option Nat)} (h : Knows P o)
    (hpq : ∀ c, P c ↔ Q c) : Knows Q o := by
  have : P = Q := funext fun c => propext (hpq c)
  exact this ▸ h

def Known (S : Nat → Nat → Prop) (s : Callers) : Prop := ∀ m, Knows (S m) s[m]?

theorem Known.congr {S T : Nat → Nat → Prop} {s : Callers} (h : Known S s)
    (hst : ∀ m c, S m c ↔ T m c) : Known T s := fun m => (h m).congr (hst m)

theorem Known.note {S : Nat → Nat → Prop} {s : Callers} (h : Known S s) (c m : Nat) :
    Known (fun n d => S n d ∨ (n = m ∧ d = c)) (noteCaller c m s) := by
  have hm := h m
  -- the other methods keep what they had
  have same (n : Nat) (hn : n ≠ m) : Knows (fun d => S n d ∨ (n = m ∧ d = c)) s[n]? :=
    (h n).congr fun d => by simp only [hn, false_and, or_false]
  have other (v : Option Nat) (n : Nat) (hn : n ≠ m) :
      Knows (fun d => S n d ∨ (n = m ∧ d = c)) (s.insert m v)[n]? := by
    rw [Std.HashMap.getElem?_insert, ite_eq_right (by simpa using fun h => hn h.symm)]
    exact same n hn
  unfold noteCaller
  split
  · rename_i hs
    rw [hs] at hm
    intro n
    by_cases hn : n = m
    · subst hn
      rw [Std.HashMap.getElem?_insert_self]
      exact ⟨.inr ⟨rfl, rfl⟩, fun d hd => hd.elim (fun hd => absurd hd (hm d)) (·.2)⟩
    · exact other _ n hn
  · rename_i b hs
    rw [hs] at hm
    split
    · rename_i hb
      subst hb
      refine h.congr fun n d => ⟨.inl, ?_⟩
      rintro (hd | ⟨rfl, rfl⟩)
      · exact hd
      · exact hm.1
    · rename_i hb
      intro n
      by_cases hn : n = m
      · subst hn
        rw [Std.HashMap.getElem?_insert_self]
        exact ⟨b, c, hb, .inl hm.1, .inr ⟨rfl, rfl⟩⟩
      · exact other _ n hn
  · rename_i hs
    intro n
    by_cases hn : n = m
    · subst hn
      rw [hs] at hm ⊢
      obtain ⟨b, d, hbd, h1, h2⟩ := hm
      exact ⟨b, d, hbd, .inl h1, .inl h2⟩
    · exact same n hn

theorem Known.notes {S : Nat → Nat → Prop} (c : Nat) (ms : List Nat) {s : Callers}
    (h : Known S s) : Known (fun n d => S n d ∨ (d = c ∧ n ∈ ms)) (noteCallers c ms s) := by
  induction ms generalizing S s with
  | nil => exact h.congr fun n d => by simp
  | cons m ms ih =>
    rw [noteCallers]
    refine (ih (h.note c m)).congr fun n d => ?_
    rw [List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨h2, .inl h1⟩
      · exact .inr ⟨h1, .inr h2⟩
    · rintro (h | ⟨h1, h2 | h2⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨h2, h1⟩)
      · exact .inr ⟨h1, h2⟩

/-- The model's test of a constructor `c` for a method `m`. -/
def Calls (ts : List Token) (m c : Nat) : Bool :=
  named ts c "New" "Client" && (callsBuilt ts c m || callsBound ts c m)

theorem callersLoop_spec {x : Index} {ts : List Token} (h : x.Ok ts) (n : Nat)
    {S : Nat → Nat → Prop} {s : Callers} (hs : Known S s) :
    Known (fun m c => S m c ∨ (c < n ∧ Calls ts m c = true)) (callersLoop x n s) := by
  induction n generalizing S s with
  | zero => exact hs.congr fun m c => by simp
  | succ n ih =>
    rw [callersLoop, h.name_eq]
    split
    · rename_i hn
      refine (ih (hs.notes n (x.methodsOf n))).congr fun m c => ?_
      rw [h.methods_eq]
      constructor
      · rintro ((h | ⟨rfl, h2⟩) | ⟨h1, h2⟩)
        · exact .inl h
        · exact .inr ⟨Nat.lt_succ_self _, by rw [Calls, hn, h2]; rfl⟩
        · exact .inr ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl (.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
          · exact .inr ⟨h1, h2⟩
          · rw [Calls, Bool.and_eq_true] at h2
            exact .inl (.inr ⟨rfl, h2.2⟩)
    · rename_i hn
      refine (ih hs).congr fun m c => ?_
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl h
        · exact .inr ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
          · exact .inr ⟨h1, h2⟩
          · rw [Calls, Bool.and_eq_true] at h2
            exact absurd h2.1 hn

/-- The callers of a file. -/
theorem callers_ok {x : Index} {ts : List Token} (h : x.Ok ts) :
    Known (fun m c => c < ts.length ∧ Calls ts m c = true)
      (callersLoop x x.toks.size Std.HashMap.emptyWithCapacity) := by
  rw [h.size_eq]
  refine (callersLoop_spec h ts.length (S := fun _ _ => False) fun m => ?_).congr fun m c => by simp
  rw [Std.HashMap.getElem?_emptyWithCapacity]
  exact fun _ h => h

theorem callerAt_eq {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) (m : Nat) :
    callerAt x s m = caller ts m := by
  unfold callerAt caller
  rw [h.row_eq, h.call_eq]
  split
  · refine Option.ext fun c => ?_
    rw [one_eq_some_iff]
    change _ ↔ c < ts.length ∧ Calls ts m c = true ∧ ∀ j < ts.length, Calls ts m j = true → j = c
    have := hs m
    unfold Knows at this
    split at this
    · rename_i hn
      rw [hn]
      exact ⟨fun h => (by cases h), fun h => absurd ⟨h.1, h.2.1⟩ (this c)⟩
    · rename_i b hn
      rw [hn]
      constructor
      · intro hc
        cases hc
        exact ⟨this.1.1, this.1.2, fun j h1 h2 => this.2 j ⟨h1, h2⟩⟩
      · intro hc
        rw [this.2 c ⟨hc.1, hc.2.1⟩]
        rfl
    · rename_i hn
      rw [hn]
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      obtain ⟨b, d, hbd, h1, h2⟩ := this
      exact absurd ((h.2.2 b h1.1 h1.2).trans (h.2.2 d h2.1 h2.2).symm) hbd
  · rfl

theorem servedLoop_spec {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) (n : Nat)
    (out : Std.HashSet Nat) (c : Nat) :
    c ∈ servedLoop x s n out ↔ c ∈ out ∨ ∃ m < n, caller ts m = some c := by
  induction n generalizing out with
  | zero => simp [servedLoop]
  | succ n ih =>
    rw [servedLoop, callerAt_eq h hs, ih]
    have split : (∃ m < n + 1, caller ts m = some c) ↔
        caller ts n = some c ∨ ∃ m < n, caller ts m = some c := by
      constructor
      · rintro ⟨m, hm, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact .inr ⟨m, hm, hc⟩
        · exact .inl hc
      · rintro (hc | ⟨m, hm, hc⟩)
        · exact ⟨n, by omega, hc⟩
        · exact ⟨m, by omega, hc⟩
    rw [split, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    cases caller ts n with
    | none => simp
    | some d => simp [Std.HashSet.mem_insert, or_comm]

theorem callFast_eq {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) (m : Nat) :
    callFast x s m = callAt ts m := by
  unfold callFast callAt callsBuilt
  rw [callerAt_eq h hs]
  cases caller ts m with
  | none => rfl
  | some c =>
    simp only [h.stretch_eq, h.builds_eq, Option.bind_eq_bind, Option.bind_some]
    cases textAt ts (c - 2) with
    | none => rfl
    | some q =>
      cases textAt ts c with
      | none => rfl
      | some n =>
        cases textAt ts m with
        | none => rfl
        | some t =>
          simp only [Option.bind_some]
          split
          · rfl
          · cases textAt ts (c - 5) with
            | none => rfl
            | some v => cases textAt ts (m - 2) <;> rfl

theorem gapFast_eq {x : Index} {ts : List Token} (h : x.Ok ts) {served : Std.HashSet Nat}
    (hs : ∀ c, c ∈ served ↔ ∃ m < ts.length, caller ts m = some c) (c : Nat) :
    gapFast x served c = gapAt ts c := by
  have hall : (!served.contains c) = allFrom (fun m => caller ts m != some c) 0 ts.length := by
    rw [Bool.eq_iff_iff, allFrom_iff, Bool.not_eq_true', ← Bool.not_eq_true,
      Std.HashSet.contains_iff_mem, hs]
    simp
  unfold gapFast gapAt
  rw [h.name_eq]
  split
  · rename_i hn
    have hl : looseAt x c = loose ts c := by
      unfold looseAt loose
      rw [h.name_eq, h.call_eq, h.after_eq, h.row_eq,
        h.declared_eq (Index.Ok.constructs_eq.named_lt hn)]
    rw [h.constructs_eq, h.escapes_eq, hall, hl, h.stretch_eq]
    cases textAt ts c <;> rfl
  · rename_i hn
    rw [Bool.not_eq_true] at hn
    simp [constructs, loose, hn]

theorem rawFast_eq {x : Index} {ts : List Token} (h : x.Ok ts) (i : Nat) :
    rawFast x i = rawAt ts i := by
  unfold rawFast rawAt
  simp only [h.after_eq, h.row_eq, h.call_eq, h.argument_eq, h.stretch_eq]
  cases textAt ts i <;> rfl

theorem fieldOf_eq (name : String) (s : Stretch) : fieldOf name s = field name s := by
  rw [fieldOf, field, bytes_eq, Nat.zero_add]

theorem observe_eq (e : Entry) : observe e = e.observation := by
  rcases e with ⟨_ | ⟨_, _⟩, _, _, _⟩ | _ | ⟨_ | _, _⟩ <;>
    simp only [observe, Entry.observation, fieldOf_eq]

theorem push_eq (e : Option Entry) (out : List Mitos.Observation) :
    push e out = e.toList.map Entry.observation ++ out := by
  cases e with
  | none => rfl
  | some e => rw [push, observe_eq]; rfl

theorem emitLoop_eq {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) {served : Std.HashSet Nat}
    (hv : ∀ c, c ∈ served ↔ ∃ m < ts.length, caller ts m = some c) (n : Nat)
    (out : List Mitos.Observation) :
    emitLoop x s served n out =
      ((List.range n).flatMap (entriesAt ts)).map Entry.observation ++ out := by
  induction n generalizing out with
  | zero => simp [emitLoop]
  | succ n ih =>
    rw [emitLoop, ih, callFast_eq h hs, gapFast_eq h hv, rawFast_eq h, push_eq, push_eq, push_eq]
    simp [List.range_succ, entriesAt]

theorem run_eq (s : String) : run s = spec s.toList := by
  have h := index_ok (lexed s.toList)
  rw [lexed_toList] at h
  have hc := callers_ok h
  unfold run spec
  simp only
  rw [h.size_eq] at hc ⊢
  rw [emitLoop_eq h hc (fun c => ?_), List.append_nil]
  rw [servedLoop_spec h hc]
  simp

def extractor : Mitos.Extractor := ⟨run⟩

theorem anchored : Mitos.Anchored model extractor := fun s => by
  change (∀ o ∈ run s, _) ∧ (run s).Pairwise _
  rw [run_eq]
  exact spec_anchored s

theorem sound : Mitos.SoundWrt model extractor := fun s o h => by
  change o ∈ run s at h
  rw [run_eq] at h
  exact mem_spec.1 h

theorem complete : Mitos.CompleteWrt model extractor := fun s o h => by
  change o ∈ run s
  rw [run_eq]
  exact mem_spec.2 h

end GoGrpcClient
