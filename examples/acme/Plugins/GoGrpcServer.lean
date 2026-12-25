module

public import Mitos.Core
public import Models.GoGrpcServer
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# The GoGrpcServer plugin

The model holds the tokens of a file in a list and asks questions about the whole file at each
position. `run` answers the same questions in time that grows with the size of the file:

1. `lexF` is the model's lexer with loops that need no stack. `closing` finds for each character
   whether a literal that opens before it closes, so an open quote is never scanned for its end.
2. `Base` holds, for each position, where its block and its argument end and whether a bracket is
   open there. Each comes from one pass (`stackGo`, `outGo`).
3. `Scopes` holds what the model finds with `someFrom` over the positions before one: the groups,
   the receivers and the interfaces around it (`groupGo`, `maxGo`), and where the function around it
   ends (`stopGo`).
4. `Names` holds the names of which some use in the file rules out an import, a function or a type
   of the package (`badGo`).
5. `Flow` follows each name through the file: `slotGo` keeps the settings of a variable that still
   hold, `goodGo` and `fwdGo` the parameters that a `RegisterService` method passes on.

`Flow.entries` then answers at each position with a few reads. `entries_model` says that the entries
are the model's, in the same order.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer

/-! ## Lexer -/

/-- Whether the literal with quote `q` that opened before `c` closes, given the answers `acc` for
the suffixes after `c`. -/
def closes (q c : Char) (acc : List Bool) : Bool :=
  if c = '\\' then
    match acc with
    | _ :: b :: _ => b
    | _ => false
  else if c = q then true
  else if c = '\n' then false
  else match acc with
    | b :: _ => b
    | _ => false

def closingGo (q : Char) : List Char → List Bool → List Bool
  | [], acc => acc
  | c :: rev, acc => closingGo q rev (closes q c acc :: acc)

/-- For each suffix of the reversed `rev`, whether a literal that opened before it closes. -/
def closing (q : Char) (rev : List Char) : Array Bool := (closingGo q rev [false]).toArray

def blockGo : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '*' :: '/' :: rest, acc => (('/' :: '*' :: acc).reverse, rest)
  | c :: rest, acc => blockGo rest (c :: acc)

def quotedGo (q : Char) : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '\\' :: c :: rest, acc => quotedGo q rest (c :: '\\' :: acc)
  | c :: rest, acc =>
    if c = q then some ((c :: acc).reverse, rest)
    else if c = '\n' then none
    else quotedGo q rest (c :: acc)

def rawGo : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | c :: rest, acc =>
    if c = '`' then some ((c :: acc).reverse, rest) else rawGo rest (c :: acc)

def digitsGo (exps : List Char) : Char → List Char → List Char → List Char × List Char
  | _, [], acc => (acc.reverse, [])
  | prev, c :: rest, acc =>
    if isIdentChar c || c == '.' || ((c == '+' || c == '-') && exps.contains prev) then
      digitsGo exps c rest (c :: acc)
    else (acc.reverse, c :: rest)

def identGo : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | c :: rest, acc =>
    if isIdentChar c then identGo rest (c :: acc) else (acc.reverse, c :: rest)

def lineGo : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | c :: rest, acc =>
    if c != '\n' then lineGo rest (c :: acc) else (acc.reverse, c :: rest)

/-- The model's `step`, for input whose first character has the answers `dq` and `sq` of
`closing` after it. -/
def stepF (dq sq : Bool) : List Char → Option Kind × List Char × List Char
  | [] => (none, [], [])
  | '/' :: '/' :: rest =>
    let r := lineGo rest []
    (some .comment, '/' :: '/' :: r.1, r.2)
  | '/' :: '*' :: rest =>
    let r := blockGo rest []
    (some .comment, '/' :: '*' :: r.1, r.2)
  | '"' :: rest =>
    if dq then
      match quotedGo '"' rest [] with
      | some r => (some .interpreted, '"' :: r.1, r.2)
      | none => (some .bad, ['"'], rest)
    else (some .bad, ['"'], rest)
  | '\'' :: rest =>
    if sq then
      match quotedGo '\'' rest [] with
      | some r => (some .rune, '\'' :: r.1, r.2)
      | none => (some .bad, ['\''], rest)
    else (some .bad, ['\''], rest)
  | '`' :: rest =>
    match rawGo rest [] with
    | some r => (some .raw, '`' :: r.1, r.2)
    | none => (some .bad, ['`'], rest)
  | c :: rest =>
    if isSpace c then (none, [c], rest)
    else if isLetter c then
      let r := identGo rest []
      (some .ident, c :: r.1, r.2)
    else if c.isDigit || (c == '.' && rest.head?.any Char.isDigit) then
      let exps := if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X')
        then ['p', 'P'] else ['e', 'E']
      let r := digitsGo exps c rest []
      (some .number, c :: r.1, r.2)
    else (some .punct, [c], rest)

/-- `o` and the byte length of the characters. -/
def bytesGo : List Char → Nat → Nat
  | [], o => o
  | c :: cs, o => bytesGo cs (o + c.utf8Size)

/-- `o` and the number of characters. -/
def charsGo : List Char → Nat → Nat
  | [], o => o
  | _ :: cs, o => charsGo cs (o + 1)

/-- The tokens of `cs`, which starts at character `i` and byte `start`, without comments. -/
def lexGo (dq sq : Array Bool) : Nat → List Char → Nat → Nat → Array Token → Array Token
  | 0, _, _, _, out => out
  | _ + 1, [], _, _, out => out
  | n + 1, c :: cs, i, start, out =>
    match stepF (dq.getD (i + 1) false) (sq.getD (i + 1) false) (c :: cs) with
    | (kind, text, rest) =>
      lexGo dq sq n rest (charsGo text i) (bytesGo text start)
        (match kind with
          | none | some .comment => out
          | some k => out.push ⟨k, start, text⟩)

def lexF (cs : List Char) : Array Token :=
  let rev := cs.reverse
  lexGo (closing '"' rev) (closing '\'' rev) (charsGo cs 1) cs 0 0 Array.empty

/-! ## Words -/

def wFunc : List Char := ['f', 'u', 'n', 'c']
def wType : List Char := ['t', 'y', 'p', 'e']
def wVar : List Char := ['v', 'a', 'r']
def wConst : List Char := ['c', 'o', 'n', 's', 't']
def wStruct : List Char := ['s', 't', 'r', 'u', 'c', 't']
def wInterface : List Char := ['i', 'n', 't', 'e', 'r', 'f', 'a', 'c', 'e']
def wCase : List Char := ['c', 'a', 's', 'e']
def wDefault : List Char := ['d', 'e', 'f', 'a', 'u', 'l', 't']
def wIf : List Char := ['i', 'f']
def wFor : List Char := ['f', 'o', 'r']
def wSwitch : List Char := ['s', 'w', 'i', 't', 'c', 'h']
def wChan : List Char := ['c', 'h', 'a', 'n']
def wError : List Char := ['e', 'r', 'r', 'o', 'r']
def wPackage : List Char := ['p', 'a', 'c', 'k', 'a', 'g', 'e']
def wService : List Char :=
  ['R', 'e', 'g', 'i', 's', 't', 'e', 'r', 'S', 'e', 'r', 'v', 'i', 'c', 'e']
def wRegister : List Char := ['R', 'e', 'g', 'i', 's', 't', 'e', 'r']
def wServer : List Char := ['S', 'e', 'r', 'v', 'e', 'r']

/-- The token at `i` is the word `w`. -/
def W (a : Array Token) (i : Nat) (w : List Char) : Bool :=
  match a[i]? with
  | some t => t.kind == .ident && t.text == w
  | none => false

/-- The token at `i` is the character `c`. -/
def P (a : Array Token) (i : Nat) (c : Char) : Bool :=
  match a[i]? with
  | some t => t.kind == .punct && t.text == [c]
  | none => false

/-- The token at `i` is an identifier. -/
def I (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => t.kind == .ident
  | none => false

/-- The token at `i` is a string literal. -/
def Q (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => t.kind == .interpreted || t.kind == .raw
  | none => false

def opens (t : Token) : Bool :=
  t.kind == .punct && (t.text == ['('] || t.text == ['['] || t.text == ['{'])

def shuts (t : Token) : Bool :=
  t.kind == .punct && (t.text == [')'] || t.text == [']'] || t.text == ['}'])

/-! ## Brackets -/

/-- The answers of `closeFrom` (or of `commaFrom`, when `comma`) at position `i`, for each depth
from 0 on, from those at `i + 1`. -/
def stackStep (comma : Bool) (t : Token) (i : Nat) (st : List (Option Nat)) : List (Option Nat) :=
  if opens t then st.tail
  else if shuts t then (if comma then none else some i) :: st
  else if (if comma then t.kind == .punct && t.text == [',']
      else t.kind == .ident && (t.text == wCase || t.text == wDefault)) then some i :: st.tail
  else st

def stackGo (comma : Bool) (a : Array Token) :
    Nat → List (Option Nat) → List (Option Nat) → List (Option Nat)
  | 0, _, out => out
  | i + 1, st, out =>
    let st := match a[i]? with
      | some t => stackStep comma t i st
      | none => st
    stackGo comma a i st (st.headD none :: out)

def outGo (a : Array Token) : Nat → Nat → Int → Array Bool → Array Bool
  | 0, _, d, out => out.push (d == 0)
  | k + 1, j, d, out =>
    outGo a k (j + 1)
      (match a[j]? with
        | some t => if opens t then d + 1 else if shuts t then d - 1 else d
        | none => d)
      (out.push (d == 0))

structure Base where
  a : Array Token
  /-- `close`. -/
  C : Array (Option Nat)
  /-- `commaFrom` at depth 0. -/
  M : Array (Option Nat)
  /-- `outside`. -/
  O : Array Bool

def Base.close (x : Base) (i : Nat) : Option Nat := x.C.getD i none
def Base.comma (x : Base) (i : Nat) : Option Nat := x.M.getD i none
def Base.out (x : Base) (i : Nat) : Bool := x.O.getD i false

def base (a : Array Token) : Base where
  a := a
  C := (stackGo false a a.size [] []).toArray
  M := (stackGo true a a.size [] []).toArray
  O := outGo a a.size 0 0 Array.empty

/-! ## What stands around a position -/

inductive Head where
  | iface
  | receiver
  | localType
  | constant
  | declares

/-- Where the bracket ends that the head at `k` opens. -/
def Base.head (x : Base) (w : Head) (k : Nat) : Option Nat :=
  if (match w with
    | .iface => W x.a k wInterface && P x.a (k + 1) '{'
    | .receiver => W x.a k wFunc && P x.a (k + 1) '(' && x.out k
    | .localType => W x.a k wType && P x.a (k + 1) '(' && !x.out k
    | .constant => W x.a k wConst && P x.a (k + 1) '('
    | .declares => ((W x.a k wVar || W x.a k wType || W x.a k wConst) && P x.a (k + 1) '(') ||
        (W x.a k wStruct && P x.a (k + 1) '{')) then x.close (k + 2)
  else none

/-- For each position the furthest end of a head before it. -/
def maxGo (x : Base) (w : Head) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, out => out
  | k + 1, j, m, out =>
    maxGo x w k (j + 1)
      (match x.head w j with
        | some z => max m z
        | none => m)
      (out.push m)

/-- What the end of a head has to be for the head to count at `j`. -/
def Base.key (x : Base) (w : Head) (j : Nat) : Option Nat :=
  match w with
  | .receiver => some (j - 1)
  | _ => x.close j

/-- For each position whether a head before it ends at its `key`. -/
def groupGo (x : Base) (w : Head) : Nat → Nat → Array Bool → Array Bool → Array Bool
  | 0, _, _, out => out
  | k + 1, j, mark, out =>
    let b := match x.key w j with
      | some z => mark.getD z false
      | none => false
    groupGo x w k (j + 1)
      (match x.head w j with
        | some z => mark.setIfInBounds z true
        | none => mark)
      (out.push b)

def Base.group (x : Base) (w : Head) : Array Bool :=
  groupGo x w x.a.size 0 (Array.replicate x.a.size false) Array.empty

def Base.far (x : Base) (w : Head) : Array Nat := maxGo x w x.a.size 0 0 Array.empty

/-- A function starts at `k`, or what follows a body. -/
def Base.stop (x : Base) (k : Nat) : Bool :=
  x.out k && (W x.a k wFunc || (decide (0 < k) && P x.a (k - 1) '}'))

/-- For each position the first `stop` from there on. -/
def stopGo (x : Base) : Nat → Nat → List Nat → List Nat
  | 0, _, out => out
  | i + 1, s, out =>
    let s := if x.stop i then i else s
    stopGo x i s (s :: out)

structure Scopes where
  b : Base
  /-- The end of the function around a position. -/
  S : Array Nat
  /-- In a group of `const (…)`. -/
  gC : Array Bool
  /-- In a group that declares. -/
  gD : Array Bool
  /-- After a receiver. -/
  gR : Array Bool
  mI : Array Nat
  mR : Array Nat
  mT : Array Nat

def scopes (b : Base) : Scopes where
  b := b
  S := (stopGo b b.a.size b.a.size []).toArray
  gC := b.group .constant
  gD := b.group .declares
  gR := b.group .receiver
  mI := b.far .iface
  mR := b.far .receiver
  mT := b.far .localType

def Scopes.stopAt (x : Scopes) (i : Nat) : Nat := x.S.getD i 0

/-- The token before `i` is the character `c`. -/
def PB (a : Array Token) (i : Nat) (c : Char) : Bool := decide (0 < i) && P a (i - 1) c

def WB (a : Array Token) (i : Nat) (w : List Char) : Bool := decide (0 < i) && W a (i - 1) w

def touchesF (a : Array Token) (i : Nat) : Bool :=
  match a[i]?, a[i + 1]? with
  | some t, some u => u.start == bytesGo t.text t.start
  | _, _ => false

def calledF (a : Array Token) (i : Nat) : Bool := P a (i + 1) '(' && touchesF a i

def selectedF (a : Array Token) (j : Nat) : Bool := P a (j + 1) '.' && !P a (j + 2) '.'

def isHeaderF (a : Array Token) (i : Nat) : Bool :=
  W a i wIf || W a i wFor || W a i wSwitch || W a i wCase

def Scopes.reads (x : Scopes) (j : Nat) : Bool :=
  let a := x.b.a
  PB a j '.' || (!PB a j '&' && (selectedF a j ||
    (P a (j + 1) ')' && !x.gC.getD j false &&
      (!PB a j '(' ||
        (decide (0 < j - 1) && I a (j - 1 - 1) && touchesF a (j - 2) && !isHeaderF a (j - 2))))))

def Scopes.declared (x : Scopes) (n : Nat) : Bool :=
  let a := x.b.a
  WB a n wFunc || (PB a n ')' && x.gR.getD n false) || decide (n < x.mI.getD n 0)

def Scopes.mayDeclare (x : Scopes) (j : Nat) : Bool :=
  let a := x.b.a
  WB a j wVar || WB a j wType || WB a j wConst || PB a j '(' || PB a j ',' || x.gD.getD j false

/-- The name at `x` is declared in a function as a type. -/
def Scopes.local (x : Scopes) (j : Nat) : Bool :=
  (WB x.b.a j wType && !x.b.out (j - 1)) || decide (j < x.mT.getD j 0)

def Scopes.mayBeParameter (x : Scopes) (j : Nat) : Bool :=
  let a := x.b.a
  (PB a j '[' && !P a (j + 1) ']' && !P a (j + 1) '.') ||
    (PB a j ',' && (I a (j + 1) || P a (j + 1) ',' || P a (j + 1) '~' || P a (j + 1) '*' ||
      P a (j + 1) '[' || P a (j + 1) '(' || P a (j + 1) '<')) ||
    (P a (j + 1) ']' && decide (j < x.mR.getD j 0))

/-! ## Names -/

inductive Ask where
  /-- Is the name an import? -/
  | package
  /-- Is it a function? -/
  | function
  /-- Is it a type of the package? -/
  | type

/-- The use at `j` says no. -/
def Scopes.bad (x : Scopes) (w : Ask) (j : Nat) : Bool :=
  let a := x.b.a
  match w with
  | .package => !(PB a j '.' || selectedF a j || Q a (j + 1))
  | .function => !(PB a j '.' || (calledF a j && !x.mayDeclare j) || P a (j + 1) ')')
  | .type => x.local j || x.mayBeParameter j

/-- The names with a use that says no, below the first argument. -/
def badGo (x : Scopes) (w : Ask) : Nat → Std.HashSet (List Char) → Std.HashSet (List Char)
  | 0, s => s
  | j + 1, s =>
    badGo x w j
      (match x.b.a[j]? with
        | some t => if t.kind == .ident && x.bad w j then s.insert t.text else s
        | none => s)

structure Names where
  s : Scopes
  packages : Std.HashSet (List Char)
  functions : Std.HashSet (List Char)
  types : Std.HashSet (List Char)

def names (x : Scopes) : Names where
  s := x
  packages := badGo x .package x.b.a.size ∅
  functions := badGo x .function x.b.a.size ∅
  types := badGo x .type x.b.a.size ∅

/-- No use of the name at `i` is in `s`. -/
def clean (a : Array Token) (s : Std.HashSet (List Char)) (i : Nat) : Bool :=
  match a[i]? with
  | some t => !(t.kind == .ident && s.contains t.text)
  | none => true

/-- `literal` at `p`: the position of the type and of the closing brace. -/
def Names.literal (x : Names) (p : Nat) : Option (Nat × Nat) :=
  let a := x.s.b.a
  let b := if P a p '&' then p + 1 else p
  if I a b then
    if P a (b + 1) '{' then
      if touchesF a b && clean a x.types b then (x.s.b.close (b + 2)).map (b, ·) else none
    else if P a (b + 1) '.' && I a (b + 2) && P a (b + 3) '{' && touchesF a (b + 2) &&
        clean a x.packages b then (x.s.b.close (b + 4)).map (b + 2, ·)
    else none
  else none

/-! ## Flow -/

/-- A variable has the type at `type` from `lo` to below `hi`, while its uses only read it. -/
structure Setting where
  type : Nat
  lo : Nat
  hi : Nat

/-- What the name at `v` is set to there. -/
def Names.setting (x : Names) (v : Nat) : Option Setting :=
  let a := x.s.b.a
  if P a (v + 1) ':' then
    if P a (v + 2) '=' &&
        !(WB a v wIf || WB a v wFor || WB a v wSwitch || PB a v ',') then
      match x.literal (v + 3) with
      | some (t, z) =>
        if I a (z + 1) then (x.s.b.close (z + 1)).map fun w => ⟨t, z + 1, w⟩ else none
      | none => none
    else none
  else if decide (2 ≤ v) && W a (v - 2) wFunc && P a (v - 1) '(' && x.s.b.out (v - 2) then
    let t := if P a (v + 1) '*' then v + 2 else v + 1
    if I a t && P a (t + 1) ')' && I a (t + 2) && P a (t + 3) '(' then
      some ⟨t, v + 1, x.s.stopAt v⟩
    else none
  else none

/-- The only type among the settings that hold at `p`, and `found`. -/
def onlyGo (p : Nat) : List Setting → Option Nat → Option Nat
  | [], found => found
  | s :: l, found =>
    if decide (s.lo ≤ p) && decide (p < s.hi) then
      match found with
      | none => onlyGo p l (some s.type)
      | some t => if t == s.type then onlyGo p l found else none
    else onlyGo p l found

/-- `l` without the settings at its front that end by `p`. -/
def frontGo (p : Nat) : List Setting → List Setting
  | [] => []
  | s :: l => if p < s.hi then s :: l else frontGo p l

/-- `l` without the settings that end by `p` and come before a second one that does not. Two that
hold are enough to know that no type is the only one, so no setting is read again and again. -/
def liveGo (p : Nat) (l : List Setting) : List Setting :=
  match frontGo p l with
  | [] => []
  | s :: l => s :: frontGo p l

def isLastF (a : Array Token) (z : Nat) : Bool :=
  P a (z + 1) ')' || (P a (z + 1) ',' && P a (z + 2) ')')

/-- `m` with the settings of `l`, each at its name. -/
def startGo : List (List Char × Setting) → Std.HashMap (List Char) (List Setting) →
    Std.HashMap (List Char) (List Setting)
  | [], m => m
  | (y, s) :: l, m => startGo l (m.insert y (s :: m.getD y []))

/-- For each position the type that its variable has there, when it is a last argument. `m` has the
settings that started and that every use since then only reads, and `later` those that start at a
position ahead. -/
def slotGo (x : Names) : Nat → Nat → Array (List (List Char × Setting)) →
    Std.HashMap (List Char) (List Setting) → Array (Option Nat) → Array (Option Nat)
  | 0, _, _, _, out => out
  | k + 1, j, later, m, out =>
    let m := startGo (later.getD j []) m
    match x.s.b.a[j]? with
    | none => slotGo x k (j + 1) later m (out.push none)
    | some t =>
      if t.kind == .ident then
        let later := match x.setting j with
          | some s => later.setIfInBounds s.lo ((t.text, s) :: later.getD s.lo [])
          | none => later
        match m.getD t.text [] with
        | [] => slotGo x k (j + 1) later m (out.push none)
        | l =>
          let last := isLastF x.s.b.a j
          let l := if last then liveGo j l else l
          let v := if last then onlyGo j l none else none
          slotGo x k (j + 1) later (m.insert t.text (if x.s.reads j then l else [])) (out.push v)
      else slotGo x k (j + 1) later m (out.push none)

/-- `RegisterService(d` at `j` is the head of a method. -/
def Base.service (x : Base) (j : Nat) : Bool :=
  W x.a j wService && P x.a (j + 1) '(' && I x.a (j + 2) && PB x.a j ')' && x.out j

/-- For each position whether it is the first parameter of a method `RegisterService` that only
reads it or passes it on. `m` has the next use of each name that does neither. -/
def goodGo (x : Scopes) : Nat → Std.HashMap (List Char) Nat → List Bool → List Bool
  | 0, _, out => out
  | j + 1, m, out =>
    match x.b.a[j]? with
    | none => goodGo x j m (false :: out)
    | some t =>
      if t.kind == .ident then
        let g := decide (2 ≤ j) && x.b.service (j - 2) &&
          decide (x.stopAt (j - 2) ≤ m.getD t.text x.b.a.size)
        goodGo x j
          (if x.reads j || (PB x.b.a j '(' && (decide (0 < j - 1) && W x.b.a (j - 1 - 1) wService))
            then m else m.insert t.text j)
          (g :: out)
      else goodGo x j m (false :: out)

/-- For each position whether it is a use of such a parameter in the method. -/
def fwdGo (x : Scopes) (good : Array Bool) :
    Nat → Nat → Std.HashMap (List Char) Nat → Array Bool → Array Bool
  | 0, _, _, out => out
  | k + 1, j, m, out =>
    match x.b.a[j]? with
    | none => fwdGo x good k (j + 1) m (out.push false)
    | some t =>
      if t.kind == .ident then
        let e := m.getD t.text 0
        fwdGo x good k (j + 1)
          (if good.getD j false then m.insert t.text (max e (x.stopAt (j - 2))) else m)
          (out.push (decide (j - 2 < e)))
      else fwdGo x good k (j + 1) m (out.push false)

structure Flow where
  n : Names
  /-- The type of the variable at a position. -/
  T : Array (Option Nat)
  /-- The position is a parameter that `RegisterService` passes on. -/
  F : Array Bool
  package : Option Stretch

def textF (a : Array Token) (i : Nat) : Option Stretch :=
  match a[i]? with
  | some t => some (t.start, t.text)
  | none => none

def flow (x : Names) : Flow :=
  let n := x.s.b.a.size
  { n := x
    T := slotGo x n 0 (Array.replicate n []) ∅ Array.empty
    F := fwdGo x.s (goodGo x.s n ∅ []).toArray n 0 ∅ Array.empty
    package := if W x.s.b.a 0 wPackage && I x.s.b.a 1 then textF x.s.b.a 1 else none }

/-! ## Entries -/

def namedF (a : Array Token) (r : Nat) : Bool :=
  match a[r]? with
  | some t => wRegister.isPrefixOf t.text && wServer.isSuffixOf t.text &&
      decide (14 < charsGo t.text 0)
  | none => false

def Flow.forwards (x : Flow) (r : Nat) : Bool :=
  let a := x.n.s.b.a
  P a (r + 1) '(' && I a (r + 2) && P a (r + 3) ',' && x.F.getD (r + 2) false

def Flow.qualified (x : Flow) (r : Nat) : Bool :=
  let a := x.n.s.b.a
  decide (2 ≤ r) && I a (r - 2) && !PB a (r - 2) '.' && clean a x.n.packages (r - 2)

/-- The entry for the call or the use of a `Register…Server` at `r`, which is not declared there. -/
def Flow.registration (x : Flow) (r : Nat) (n : Stretch) : Entry :=
  let a := x.n.s.b.a
  if calledF a r then
    if PB a r '.' then
      if x.qualified r then
        match textF a (r - 2) with
        | some q => .registration (some q) n
        | none => .registrationGap n
      else .registrationGap n
    else if clean a x.n.functions r then .registration none n
    else .registrationGap n
  else .registrationGap n

/-- The type of the last argument of the call at `r`. -/
def Flow.handles (x : Flow) (r : Nat) : Option Nat :=
  let a := x.n.s.b.a
  match x.n.s.b.comma (r + 2) with
  | some c =>
    match x.n.literal (c + 1) with
    | some (t, z) => if isLastF a z then some t else none
    | none => if isLastF a (c + 1) then x.T.getD (c + 1) none else none
  | none => none

def Flow.handler (x : Flow) (r : Nat) (n : Stretch) : Entry :=
  let a := x.n.s.b.a
  match x.handles r with
  | some t =>
    match textF a t with
    | some u => .handler n (if PB a t '.' then textF a (t - 2) else none) u
    | none => .handlerGap n
  | none => .handlerGap n

/-- The type before the bracket of a receiver at `t`. -/
def receiverF (a : Array Token) (t : Nat) : Bool :=
  I a t && P a (t + 1) ')' &&
    ((decide (4 ≤ t) && P a (t - 1) '*' && I a (t - 2) && P a (t - 3) '(' && W a (t - 4) wFunc) ||
      (decide (3 ≤ t) && I a (t - 1) && P a (t - 2) '(' && W a (t - 3) wFunc) ||
      (decide (3 ≤ t) && P a (t - 1) '*' && P a (t - 2) '(' && W a (t - 3) wFunc) ||
      (decide (2 ≤ t) && P a (t - 1) '(' && W a (t - 2) wFunc))

def exportedF (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => match t.text with
    | c :: _ => c.isUpper
    | [] => false
  | none => false

def startsResultF (a : Array Token) (i : Nat) : Bool := PB a i '(' || PB a i ','

def isErrorF (a : Array Token) (z : Nat) : Bool :=
  WB a z wError && (startsResultF a (z - 1) ||
    (decide (0 < z - 1) && I a (z - 1 - 1) && !W a (z - 1 - 1) wChan && startsResultF a (z - 2)))

def Base.failsLast (x : Base) (e : Nat) : Bool :=
  W x.a (e + 1) wError || (P x.a (e + 1) '(' &&
    match x.close (e + 2) with
    | some z => isErrorF x.a z || (PB x.a z ',' && isErrorF x.a (z - 1))
    | none => false)

def Flow.method (x : Flow) (m : Nat) (n : Stretch) : Option Entry :=
  let a := x.n.s.b.a
  if decide (2 ≤ m) && P a (m - 1) ')' && P a (m + 1) '(' && exportedF a m &&
      receiverF a (m - 2) then
    match x.n.s.b.close (m + 2) with
    | some e =>
      if x.n.s.b.failsLast e then
        match x.package, textF a (m - 2) with
        | some p, some t => some (.method p t n)
        | _, _ => none
      else none
    | none => none
  else none

def Flow.loose (x : Flow) (r : Nat) : Bool :=
  let a := x.n.s.b.a
  W a r wService && PB a r '.' && !(P a (r + 1) '(' && P a (r + 2) ')') && !x.forwards r

/-- The entries at `i`, before `l`. -/
def Flow.entries (x : Flow) (i : Nat) (l : List Entry) : List Entry :=
  let a := x.n.s.b.a
  match a[i]? with
  | none => l
  | some t =>
    let n : Stretch := (t.start, t.text)
    let l := match (if t.kind == .ident then x.method i n else none) with
      | some e => e :: l
      | none => l
    if namedF a i then
      if x.n.s.declared i then l
      else if calledF a i then x.registration i n :: x.handler i n :: l
      else x.registration i n :: l
    else if x.loose i then .registrationGap n :: l
    else l

def fieldF (name : String) (s : Stretch) : Mitos.Field :=
  { name := name, span := { start := s.1, len := bytesGo s.2 0 }, text := String.ofList s.2 }

def observationF : Entry → Mitos.Observation
  | .registration none r => { type := "grpc.registration", fields := [fieldF "register" r] }
  | .registration (some q) r =>
    { type := "grpc.registration", fields := [fieldF "package" q, fieldF "register" r] }
  | .registrationGap r =>
    { type := "grpc.registration-gap", fields := [fieldF "register" r] }
  | .handler r none t =>
    { type := "grpc.handler", fields := [fieldF "register" r, fieldF "type" t] }
  | .handler r (some q) t =>
    { type := "grpc.handler"
      fields := [fieldF "register" r, fieldF "package" q, fieldF "type" t] }
  | .handlerGap r => { type := "grpc.handler-gap", fields := [fieldF "register" r] }
  | .method p t m =>
    { type := "go.method", fields := [fieldF "package" p, fieldF "type" t, fieldF "method" m] }

def Flow.go (x : Flow) : Nat → List Entry → List Entry
  | 0, l => l
  | i + 1, l => x.go i (x.entries i l)

def entries (s : List Char) : List Entry :=
  let x := flow (names (scopes (base (lexF s))))
  x.go x.n.s.b.a.size []

def run (s : String) : List Mitos.Observation := (entries s.toList).map observationF

/-! ## The lexer is the model's -/

section LexProofs

/-- `closing`, as the model says it. -/
def oks (q : Char) : List Char → List Bool
  | [] => [false]
  | c :: cs => (quoted q (c :: cs)).isSome :: oks q cs

theorem oks_getD (q : Char) (cs : List Char) (i : Nat) :
    (oks q cs).getD i false = (quoted q (cs.drop i)).isSome := by
  induction cs generalizing i with
  | nil => cases i <;> simp [oks, quoted]
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [oks] using ih i

theorem quoted_other {q c : Char} {rest : List Char}
    (h : ∀ (d : Char) (r : List Char), c = '\\' → rest = d :: r → False) :
    quoted q (c :: rest) = if c = q then some ([c], rest) else if c = '\n' then none
      else (quoted q rest).map fun r => (c :: r.1, r.2) := by
  rw [quoted]
  exact h

theorem oks_cons (q : Char) (cs : List Char) :
    ∃ l, oks q cs = (quoted q cs).isSome :: l := by
  cases cs <;> simp [oks, quoted]

theorem closes_eq {q : Char} (hq : q ≠ '\\') (c : Char) (cs : List Char) :
    closes q c (oks q cs) = (quoted q (c :: cs)).isSome := by
  unfold closes
  split
  · rename_i hc
    subst hc
    cases cs with
    | nil => simp [oks, quoted, Ne.symm hq]
    | cons d r =>
      obtain ⟨l, hl⟩ := oks_cons q r
      simp [oks, hl, quoted]
  · rename_i hc
    obtain ⟨l, hl⟩ := oks_cons q cs
    rw [hl, quoted_other fun _ _ h => absurd h hc]
    split
    · simp
    · split <;> simp

theorem closingGo_eq {q : Char} (hq : q ≠ '\\') (rev cs : List Char) :
    closingGo q rev (oks q cs) = oks q (rev.reverse ++ cs) := by
  induction rev generalizing cs with
  | nil => rfl
  | cons c rev ih =>
    rw [closingGo, closes_eq hq, ← oks, ih]
    simp

theorem closing_eq {q : Char} (hq : q ≠ '\\') (cs : List Char) (i : Nat) :
    (closing q cs.reverse).getD i false = (quoted q (cs.drop i)).isSome := by
  have := closingGo_eq hq cs.reverse []
  simp only [oks, List.reverse_reverse, List.append_nil] at this
  rw [closing, this, ← oks_getD]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem blockGo_eq (cs acc : List Char) :
    blockGo cs acc = (acc.reverse ++ (blockComment cs).1, (blockComment cs).2) := by
  induction cs generalizing acc with
  | nil => simp [blockGo, blockComment]
  | cons c rest ih =>
    unfold blockGo blockComment
    split <;> simp_all

theorem quotedGo_eq (q : Char) (cs acc : List Char) :
    quotedGo q cs acc = (quoted q cs).map fun r => (acc.reverse ++ r.1, r.2) := by
  suffices ∀ n (cs : List Char), cs.length < n → ∀ acc,
      quotedGo q cs acc = (quoted q cs).map fun r => (acc.reverse ++ r.1, r.2) from
    this _ cs (Nat.lt_succ_self _) acc
  intro n
  induction n with
  | zero => intro cs h; omega
  | succ n ih =>
    intro cs h acc
    unfold quotedGo
    split
    · rfl
    · simp only [List.length_cons] at h
      rw [ih _ (by omega), quoted]
      simp [Function.comp_def]
    · rename_i hc
      rw [quoted_other hc]
      split
      · simp
      · split
        · rfl
        · simp only [List.length_cons] at h
          rw [ih _ (by omega)]
          simp [Function.comp_def]

theorem rawGo_eq (cs acc : List Char) :
    rawGo cs acc = (rawString cs).map fun r => (acc.reverse ++ r.1, r.2) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    unfold rawGo rawString
    split
    · simp
    · rw [ih]; simp [Function.comp_def]

theorem digitsGo_eq (exps : List Char) (prev : Char) (cs acc : List Char) :
    digitsGo exps prev cs acc =
      (acc.reverse ++ (digitsTail exps prev cs).1, (digitsTail exps prev cs).2) := by
  induction cs generalizing prev acc with
  | nil => simp [digitsGo, digitsTail]
  | cons c rest ih =>
    unfold digitsGo digitsTail
    split
    · rw [ih]; simp
    · simp

theorem identGo_eq (cs acc : List Char) :
    identGo cs acc = (acc.reverse ++ cs.takeWhile isIdentChar, cs.dropWhile isIdentChar) := by
  induction cs generalizing acc with
  | nil => simp [identGo]
  | cons c rest ih =>
    unfold identGo
    split
    · rename_i h; rw [ih]; simp [h]
    · rename_i h; simp [h]

theorem lineGo_eq (cs acc : List Char) :
    lineGo cs acc = (acc.reverse ++ cs.takeWhile (· != '\n'), cs.dropWhile (· != '\n')) := by
  induction cs generalizing acc with
  | nil => simp [lineGo]
  | cons c rest ih =>
    unfold lineGo
    split
    · rename_i h; rw [ih]; simp [h]
    · rename_i h; simp [h]

theorem stepF_eq (cs : List Char) :
    stepF (quoted '"' cs.tail).isSome (quoted '\'' cs.tail).isSome cs = step cs := by
  unfold stepF step
  split
  · rfl
  · simp [lineGo_eq]
  · simp [blockGo_eq]
  · rename_i rest
    simp only [quotedGo_eq, List.tail_cons]
    cases quoted '"' rest <;> simp
  · rename_i rest
    simp only [quotedGo_eq, List.tail_cons]
    cases quoted '\'' rest <;> simp
  · rename_i rest
    simp only [rawGo_eq]
    cases rawString rest <;> simp
  · simp [identGo_eq, digitsGo_eq]

theorem bytesGo_eq (cs : List Char) (o : Nat) : bytesGo cs o = o + String.utf8Len cs := by
  induction cs generalizing o with
  | nil => simp [bytesGo]
  | cons c cs ih => rw [bytesGo, ih, String.utf8Len_cons]; omega

theorem charsGo_eq (cs : List Char) (o : Nat) : charsGo cs o = o + cs.length := by
  induction cs generalizing o with
  | nil => simp [charsGo]
  | cons c cs ih => rw [charsGo, ih, List.length_cons]; omega

theorem lexGo_eq {cs : List Char} {dq sq : Array Bool}
    (hd : ∀ i, dq.getD i false = (quoted '"' (cs.drop i)).isSome)
    (hs : ∀ i, sq.getD i false = (quoted '\'' (cs.drop i)).isSome) (n : Nat) (rest : List Char)
    (i start : Nat) (out : Array Token) (h : cs.drop i = rest) :
    (lexGo dq sq n rest i start out).toList =
      out.toList ++ (lex.go n rest start).filter fun t => t.kind != .comment := by
  induction n generalizing rest i start out with
  | zero => simp [lexGo, lex.go]
  | succ n ih =>
    cases rest with
    | nil => simp [lexGo, lex.go]
    | cons c r =>
      have ht : cs.drop (i + 1) = (c :: r).tail := by
        rw [← h, List.tail_drop]
      have hstep := stepF_eq (c :: r)
      rw [← ht, ← hd, ← hs] at hstep
      have hsp := (step_spec (c :: r) (by simp)).1
      rw [lexGo, lex.go, hstep]
      rcases hst : step (c :: r) with ⟨k, text, r'⟩
      rw [hst] at hsp
      simp only at hsp ⊢
      rw [ih r' (charsGo text i) (bytesGo text start) _ (by
        rw [charsGo_eq, ← List.drop_drop, h, ← hsp, List.drop_left]), bytesGo_eq]
      rcases k with _ | k
      · rfl
      · cases k <;> simp

theorem lexF_eq (cs : List Char) : (lexF cs).toList = tokens cs := by
  unfold tokens lex
  change (lexGo (closing '"' cs.reverse) (closing '\'' cs.reverse) (charsGo cs 1) cs 0 0
    Array.empty).toList = _
  rw [lexGo_eq (cs := cs) (closing_eq (by decide) cs) (closing_eq (by decide) cs) _ cs 0 0 _ rfl,
    charsGo_eq, Nat.add_comm]
  simp [Array.empty]

/-! ### Which tokens are identifiers -/

def nameLike (t : Token) : Prop := t.kind = .ident ↔ t.text.head?.any isLetter = true

theorem step_nameLike (cs : List Char) {r : Option Kind × List Char × List Char}
    (hr : step cs = r) {k : Kind} (h : r.1 = some k) :
    k = .ident ↔ r.2.1.head?.any isLetter = true := by
  have h1 : isLetter '/' = false := by decide
  have h2 : isLetter '"' = false := by decide
  have h3 : isLetter '\'' = false := by decide
  have h4 : isLetter '`' = false := by decide
  unfold step at hr
  split at hr
  · subst hr; simp at h
  · subst hr; simp at h; subst h; simp [h1]
  · subst hr; simp at h; subst h; simp [h1]
  · split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [h2]
  · split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [h3]
  · split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [h4]
  · split at hr
    · subst hr; simp at h
    · split at hr
      · rename_i hl
        subst hr; simp at h; subst h; simp [hl]
      · rename_i hl
        split at hr <;> subst hr <;> simp at h <;> subst h <;> simp [hl]

theorem go_nameLike (n : Nat) (cs : List Char) (start : Nat) :
    ∀ t ∈ lex.go n cs start, nameLike t := by
  induction n generalizing cs start with
  | zero => simp [lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lex.go]
    | cons c cs =>
      rw [lex.go]
      rcases hst : step (c :: cs) with ⟨k, text, r⟩
      have hk := fun k => step_nameLike (c :: cs) hst (k := k)
      cases k with
      | none => exact ih _ _
      | some k =>
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hk k rfl
        · exact ih _ _ t ht

/-- A token with the text of an identifier is one. -/
theorem ident_of_text {cs : List Char} {t u : Token} (ht : t ∈ tokens cs) (hu : u ∈ tokens cs)
    (hk : t.kind = .ident) (h : t.text = u.text) : u.kind = .ident := by
  have h1 := go_nameLike _ _ _ t (List.mem_filter.1 ht).1
  have h2 := go_nameLike _ _ _ u (List.mem_filter.1 hu).1
  exact h2.2 (h ▸ h1.1 hk)

end LexProofs

/-! ## Words and rows -/

section BaseProofs

theorem getD_push {α : Type} (out : Array α) (v d : α) (i : Nat) :
    (out.push v).getD i d = if i = out.size then v else out.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem getD_toArray {α : Type} (l : List α) (d : α) (i : Nat) :
    l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

section Rows

variable (a : Array Token) (i : Nat)

theorem At_nil : At a.toList i [] = true := rfl

theorem At_cons (p : Pat) (ps : List Pat) :
    At a.toList i (p :: ps) = (a[i]?.any p.fits && At a.toList (i + 1) ps) := by
  unfold At
  rw [← Array.getElem?_toList]
  by_cases h : i < a.toList.length
  · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]; rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem fit_word (w : String) : a[i]?.any (Pat.word w).fits = W a i w.toList := by
  unfold W; cases a[i]? <;> rfl

theorem fit_punct (c : Char) : a[i]?.any (Pat.punct c).fits = P a i c := by
  unfold P; cases a[i]? <;> rfl

theorem fit_ident : a[i]?.any Pat.ident.fits = I a i := by
  unfold I; cases a[i]? <;> rfl

theorem fit_string : a[i]?.any Pat.string.fits = Q a i := by
  unfold Q; cases a[i]? <;> rfl

theorem After_word (w : String) : After a.toList i (.word w) = WB a i w.toList := by
  unfold After WB; rw [At_cons, At_nil, fit_word, Bool.and_true]

theorem After_punct (c : Char) : After a.toList i (.punct c) = PB a i c := by
  unfold After PB; rw [At_cons, At_nil, fit_punct, Bool.and_true]

theorem After_ident : After a.toList i .ident = (decide (0 < i) && I a (i - 1)) := by
  unfold After; rw [At_cons, At_nil, fit_ident, Bool.and_true]

end Rows

theorem s_func : "func".toList = wFunc := by decide
theorem s_type : "type".toList = wType := by decide
theorem s_var : "var".toList = wVar := by decide
theorem s_const : "const".toList = wConst := by decide
theorem s_struct : "struct".toList = wStruct := by decide
theorem s_interface : "interface".toList = wInterface := by decide
theorem s_case : "case".toList = wCase := by decide
theorem s_default : "default".toList = wDefault := by decide
theorem s_if : "if".toList = wIf := by decide
theorem s_for : "for".toList = wFor := by decide
theorem s_switch : "switch".toList = wSwitch := by decide
theorem s_chan : "chan".toList = wChan := by decide
theorem s_error : "error".toList = wError := by decide
theorem s_package : "package".toList = wPackage := by decide
theorem s_service : "RegisterService".toList = wService := by decide
theorem s_register : "Register".toList = wRegister := by decide
theorem s_server : "Server".toList = wServer := by decide

theorem textF_eq (a : Array Token) (i : Nat) : textF a i = textAt a.toList i := by
  unfold textF textAt
  rw [Array.getElem?_toList]
  cases a[i]? <;> rfl

theorem touchesF_eq (a : Array Token) (i : Nat) : touchesF a i = touches a.toList i := by
  unfold touchesF touches
  simp only [Array.getElem?_toList, bytesGo_eq]
  cases a[i]? <;> cases a[i + 1]? <;> rfl

theorem calledF_eq (a : Array Token) (i : Nat) : calledF a i = called a.toList i := by
  simp only [calledF, called, At_cons, At_nil, fit_punct, Bool.and_true, touchesF_eq]

theorem selectedF_eq (a : Array Token) (i : Nat) : selectedF a i = selected a.toList i := by
  simp only [selectedF, selected, At_cons, At_nil, fit_punct, Bool.and_true]

theorem isHeaderF_eq (a : Array Token) (i : Nat) : isHeaderF a i = isHeader a.toList i := by
  simp only [isHeaderF, isHeader, At_cons, At_nil, fit_word, Bool.and_true, s_if, s_for, s_switch,
    s_case]

theorem isLastF_eq (a : Array Token) (i : Nat) : isLastF a i = isLast a.toList i := by
  simp only [isLastF, isLast, At_cons, At_nil, fit_punct, Bool.and_true, Nat.add_assoc]

/-! ## Brackets -/

theorem opens_eq (t : Token) : opens t = isOpen t := by
  unfold opens isOpen Token.isPunct
  cases t.kind == .punct <;> simp

theorem shuts_eq (t : Token) : shuts t = isClose t := by
  unfold shuts isClose Token.isPunct
  cases t.kind == .punct <;> simp

/-- What `stackGo` computes at position `i` and depth `d`. -/
def ends (comma : Bool) (l : List Token) (i d : Nat) : Option Nat :=
  if comma then commaFrom l i d else closeFrom l i d

theorem getD_tail (st : List (Option Nat)) (d : Nat) :
    st.tail.getD d none = st.getD (d + 1) none := by
  cases st <;> simp

theorem stackStep_eq {comma : Bool} {t : Token} {l : List Token} {i : Nat}
    {st : List (Option Nat)} (h : ∀ d, st.getD d none = ends comma l (i + 1) d) (d : Nat) :
    (stackStep comma t i st).getD d none = ends comma (t :: l) i d := by
  unfold stackStep
  rw [opens_eq, shuts_eq]
  cases comma with
  | false =>
    simp only [ends, Bool.false_eq_true, ite_false] at h ⊢
    have e : (t.kind == .ident && (t.text == wCase || t.text == wDefault)) =
        (t.isWord "case" || t.isWord "default") := by
      simp only [Token.isWord, s_case, s_default]
      cases t.kind == .ident <;> simp
    rw [closeFrom, e]
    split
    · rw [getD_tail, h]
    · split
      · cases d with
        | zero => simp
        | succ d => simpa using h d
      · split
        · cases d with
          | zero => simp_all
          | succ d => simpa [getD_tail] using h (d + 1)
        · simp_all
  | true =>
    simp only [ends, ite_true] at h ⊢
    have e : (t.kind == .punct && t.text == [',']) = t.isPunct ',' := rfl
    rw [commaFrom, e]
    split
    · rw [getD_tail, h]
    · split
      · cases d with
        | zero => simp
        | succ d => simpa using h d
      · split
        · cases d with
          | zero => simp_all
          | succ d => simpa [getD_tail] using h (d + 1)
        · simp_all

theorem stackGo_eq {comma : Bool} {a : Array Token} (i : Nat) (st out : List (Option Nat))
    (hi : i ≤ a.size) (h : ∀ d, st.getD d none = ends comma (a.toList.drop i) i d)
    (ho : ∀ k, out.getD k none = ends comma (a.toList.drop (i + k)) (i + k) 0) (k : Nat) :
    (stackGo comma a i st out).getD k none = ends comma (a.toList.drop k) k 0 := by
  induction i generalizing st out with
  | zero => simpa [stackGo] using ho k
  | succ i ih =>
    have hl : i < a.size := by omega
    have hd : a.toList.drop i = a[i] :: a.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hl)]; simp
    rw [stackGo, Array.getElem?_eq_getElem hl]
    have hs := fun d => stackStep_eq (t := a[i]) h d
    rw [← hd] at hs
    refine ih _ _ (by omega) hs fun k => ?_
    cases k with
    | zero =>
      have := hs 0
      rw [Nat.add_zero, ← this]
      change (stackStep comma a[i] i st).headD none = _
      cases stackStep comma a[i] i st <;> rfl
    | succ k => simpa [Nat.add_assoc, Nat.add_comm 1] using ho k

theorem stack_eq (comma : Bool) (a : Array Token) (k : Nat) :
    (stackGo comma a a.size [] []).toArray.getD k none = ends comma (a.toList.drop k) k 0 := by
  have e : ∀ i d, ends comma [] i d = none := by intro i d; cases comma <;> rfl
  rw [getD_toArray]
  refine stackGo_eq _ _ _ (Nat.le_refl _) (fun d => ?_) (fun d => ?_) k
  · rw [List.drop_eq_nil_of_le (by simp), e]; simp
  · rw [List.drop_eq_nil_of_le (by simp), e]; simp

theorem outGo_eq {a : Array Token} (k j : Nat) (d : Int) (out : Array Bool) (hk : j + k = a.size)
    (hd : d = (a.toList.take j).foldl
      (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0)
    (hs : out.size = j) (ho : ∀ i < j, out.getD i false = outside a.toList i) (i : Nat)
    (hi : i ≤ a.size) : (outGo a k j d out).getD i false = outside a.toList i := by
  have push : ∀ i < j + 1, (out.push (d == 0)).getD i false = outside a.toList i := by
    intro i hi
    rw [getD_push]
    split
    · rw [hd]; subst hs; subst i; rfl
    · exact ho i (by omega)
  induction k generalizing j d out with
  | zero => exact push i (by omega)
  | succ k ih =>
    have hl : j < a.size := by omega
    have hd' : (match a[j]? with
        | some t => if opens t then d + 1 else if shuts t then d - 1 else d
        | none => d) = (a.toList.take (j + 1)).foldl
      (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0 := by
      rw [Array.getElem?_eq_getElem hl, List.take_succ_eq_append_getElem (by simpa using hl),
        List.foldl_append, ← hd]
      simp [opens_eq, shuts_eq]
    refine ih (j + 1) _ _ (by omega) hd' (by simp [hs]) push fun i hi => ?_
    rw [getD_push]
    split
    · rename_i e
      simp only [Array.size_push, hs] at e
      subst e
      exact congrArg (· == (0 : Int)) hd'
    · rename_i e
      simp only [Array.size_push, hs] at e
      exact push i (by omega)

theorem closeFrom_bounds {l : List Token} {i d z : Nat} (h : closeFrom l i d = some z) :
    i ≤ z ∧ z < i + l.length := by
  induction l generalizing i d with
  | nil => simp [closeFrom] at h
  | cons t l ih =>
    unfold closeFrom at h
    simp only [List.length_cons]
    split at h
    · have := ih h; omega
    · split at h
      · split at h
        · cases h; omega
        · have := ih h; omega
      · split at h
        · cases h; omega
        · have := ih h; omega

theorem close_bounds {ts : List Token} {i z : Nat} (h : close ts i = some z) :
    i ≤ z ∧ z < ts.length := by
  have := closeFrom_bounds h
  rw [List.length_drop] at this
  omega

/-- What the plugin holds is what the model finds in the tokens. -/
structure Base.Ok (x : Base) : Prop where
  close : ∀ i, x.close i = Models.GoScope.close x.a.toList i
  comma : ∀ i, x.comma i = commaFrom (x.a.toList.drop i) i 0
  out : ∀ i ≤ x.a.size, x.out i = outside x.a.toList i
  ident : ∀ {i j : Nat} {t u : Token}, x.a[i]? = some t → x.a[j]? = some u → t.kind = .ident →
    t.text = u.text → u.kind = .ident

theorem base_ok (cs : List Char) : (base (lexF cs)).Ok where
  close i := stack_eq false _ i
  comma i := stack_eq true _ i
  out i hi := outGo_eq (a := lexF cs) _ 0 0 Array.empty (by simp) rfl rfl (by simp) i hi
  ident := by
    intro i j t u hi hj
    refine ident_of_text (cs := cs) ?_ ?_ <;> rw [← lexF_eq, Array.mem_toList_iff]
    · exact Array.mem_of_getElem? hi
    · exact Array.mem_of_getElem? hj

/-! ## What stands around a position -/

theorem Base.head_lt {x : Base} (h : x.Ok) {w : Head} {k z : Nat} (hz : x.head w k = some z) :
    z < x.a.size := by
  have : x.close (k + 2) = some z := by
    cases w <;> simp only [Base.head] at hz <;> split at hz <;> first | exact hz | cases hz
  rw [h.close] at this
  simpa using (close_bounds this).2

theorem maxGo_spec (x : Base) (w : Head) (k j m : Nat) (out : Array Nat) (hk : j + k = x.a.size)
    (hm : ∀ v, v < m ↔ ∃ i < j, ∃ z, x.head w i = some z ∧ v < z) (hs : out.size = j)
    (ho : ∀ i < j, ∀ v, v < out.getD i 0 ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ v < z)
    (i : Nat) (hi : i < x.a.size) (v : Nat) :
    v < (maxGo x w k j m out).getD i 0 ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ v < z := by
  induction k generalizing j m out with
  | zero => exact ho i (by omega) v
  | succ k ih =>
    refine ih (j + 1) _ _ (by omega) (fun v => ?_) (by simp [hs]) fun i hi v => ?_
    · constructor
      · intro hv
        split at hv
        · rename_i z hz
          rcases Nat.lt_or_ge v m with h | h
          · obtain ⟨i, hi, h⟩ := (hm v).1 h
            exact ⟨i, by omega, h⟩
          · exact ⟨j, by omega, z, hz, by omega⟩
        · obtain ⟨i, hi, h⟩ := (hm v).1 hv
          exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, z, hz, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · have := (hm v).2 ⟨i, hi, z, hz, hv⟩
          split <;> omega
        · rw [hz]; simp only; omega
    · rw [getD_push]
      split
      · subst hs; subst i; exact hm v
      · exact ho i (by omega) v

theorem far_spec (x : Base) (w : Head) {i : Nat} (hi : i < x.a.size) (v : Nat) :
    v < (x.far w).getD i 0 ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ v < z :=
  maxGo_spec x w _ 0 0 _ (by simp) (by simp) rfl (by simp) i hi v

theorem getD_set {m : Array Bool} {z i : Nat} (hz : z < m.size) :
    (m.setIfInBounds z true).getD i false = true ↔ m.getD i false = true ∨ i = z := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : z = i
  · subst h; simp [hz]
  · simp [h, Ne.symm h]

theorem groupGo_spec {x : Base} (h : x.Ok) (w : Head) (k j : Nat) (mark out : Array Bool)
    (hk : j + k = x.a.size) (hl : mark.size = x.a.size)
    (hm : ∀ z, mark.getD z false = true ↔ ∃ i < j, x.head w i = some z) (hs : out.size = j)
    (ho : ∀ i < j, out.getD i false = true ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ x.key w i = some z)
    (i : Nat) (hi : i < x.a.size) :
    (groupGo x w k j mark out).getD i false = true ↔
      ∃ k < i, ∃ z, x.head w k = some z ∧ x.key w i = some z := by
  induction k generalizing j mark out with
  | zero => exact ho i (by omega)
  | succ k ih =>
    refine ih (j + 1) _ _ (by omega) ?_ (fun z => ?_) (by simp [hs]) fun i hi => ?_
    · split <;> simp [hl]
    · split
      · rename_i z' hz
        rw [getD_set (by rw [hl]; exact Base.head_lt h hz), hm]
        constructor
        · rintro (⟨i, hi, h⟩ | rfl)
          · exact ⟨i, by omega, h⟩
          · exact ⟨j, by omega, hz⟩
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact .inl ⟨i, hi, h⟩
          · exact .inr (Option.some.inj (h.symm.trans hz))
      · rename_i hz
        rw [hm]
        constructor
        · rintro ⟨i, hi, h⟩
          exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact ⟨i, hi, h⟩
          · rw [hz] at h; cases h
    · rw [getD_push]
      split
      · subst hs; subst i
        split
        · rename_i z hz
          rw [hm, hz]
          constructor
          · rintro ⟨i, hi, h⟩; exact ⟨i, hi, z, h, rfl⟩
          · rintro ⟨i, hi, z', h, e⟩; cases e; exact ⟨i, hi, h⟩
        · rename_i hz
          simp [hz]
      · exact ho i (by omega)

theorem group_spec {x : Base} (h : x.Ok) (w : Head) {i : Nat} (hi : i < x.a.size) :
    (x.group w).getD i false = true ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ x.key w i = some z := by
  refine groupGo_spec h w _ 0 _ _ (by simp) (by simp) (fun z => ?_) rfl (by simp) i hi
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  constructor
  · split <;> simp
  · rintro ⟨i, hi, -⟩; omega

theorem stopGo_spec (x : Base) (n : Nat) (i s : Nat) (out : List Nat) (hi : i ≤ n) (hs : s ≤ n)
    (h : ∀ b < n, b < s ↔ ∀ k, i ≤ k → k ≤ b → x.stop k = false)
    (ho : ∀ j, i + j < n → out.getD j 0 ≤ n ∧
      ∀ b < n, b < out.getD j 0 ↔ ∀ k, i + j ≤ k → k ≤ b → x.stop k = false)
    (j : Nat) (hj : j < n) : (stopGo x i s out).getD j 0 ≤ n ∧
      ∀ b < n, b < (stopGo x i s out).getD j 0 ↔ ∀ k, j ≤ k → k ≤ b → x.stop k = false := by
  induction i generalizing s out with
  | zero => simpa [stopGo] using ho j (by omega)
  | succ i ih =>
    have hle : (if x.stop i then i else s) ≤ n := by split <;> omega
    have h' : ∀ b < n, b < (if x.stop i then i else s) ↔
        ∀ k, i ≤ k → k ≤ b → x.stop k = false := by
      intro b hb
      split
      · rename_i hx
        refine ⟨fun h k hk hkb => by omega, fun h => Nat.lt_of_not_le fun hi => ?_⟩
        have := h i (Nat.le_refl _) hi
        simp [this] at hx
      · rename_i hx
        rw [h b hb]
        refine ⟨fun h k hk hkb => ?_, fun h k hk hkb => h k (by omega) hkb⟩
        rcases Nat.lt_or_ge i k with hik | hik
        · exact h k hik hkb
        · have : k = i := by omega
          subst this; simpa using hx
    refine ih _ _ (by omega) hle h' fun j hj => ?_
    cases j with
    | zero => exact ⟨hle, h'⟩
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using ho j (by omega)

theorem stops_spec (x : Base) {j : Nat} (hj : j < x.a.size) :
    (scopes x).stopAt j ≤ x.a.size ∧
      ∀ b < x.a.size, b < (scopes x).stopAt j ↔ ∀ k, j ≤ k → k ≤ b → x.stop k = false := by
  unfold Scopes.stopAt scopes
  simp only [getD_toArray]
  exact stopGo_spec x x.a.size _ _ [] (Nat.le_refl _) (Nat.le_refl _)
    (fun b hb => ⟨fun _ k hk hkb => by omega, fun _ => hb⟩) (by omega) j hj

end BaseProofs

/-! ## The questions about one position -/

section ScopeProofs

theorem someFrom_iff {p : Nat → Bool} {a b : Nat} :
    someFrom p a b = true ↔ ∃ j, a ≤ j ∧ j < b ∧ p j = true := by
  unfold someFrom
  rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, allFrom_iff]
  simp

theorem group_eq {x : Base} (h : x.Ok) (w : Head) {i : Nat} (hi : i < x.a.size) {p : Nat → Bool}
    (hp : ∀ k < i, p k = true ↔ ∃ z, x.head w k = some z ∧ x.key w i = some z) :
    (x.group w).getD i false = someFrom p 0 i := by
  rw [Bool.eq_iff_iff, group_spec h w hi, someFrom_iff]
  constructor
  · rintro ⟨k, hk, hz⟩; exact ⟨k, Nat.zero_le _, hk, (hp k hk).2 hz⟩
  · rintro ⟨k, -, hk, hz⟩; exact ⟨k, hk, (hp k hk).1 hz⟩

theorem far_eq {x : Base} (w : Head) {i : Nat} (hi : i < x.a.size) {p : Nat → Bool}
    (hp : ∀ k < i, p k = true ↔ ∃ z, x.head w k = some z ∧ i < z) :
    decide (i < (x.far w).getD i 0) = someFrom p 0 i := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, far_spec x w hi, someFrom_iff]
  constructor
  · rintro ⟨k, hk, hz⟩; exact ⟨k, Nat.zero_le _, hk, (hp k hk).2 hz⟩
  · rintro ⟨k, -, hk, hz⟩; exact ⟨k, hk, (hp k hk).1 hz⟩

theorem any_eq_some {o o' : Option Nat} :
    (o.any fun z => o'.any (· == z)) = true ↔ ∃ z, o = some z ∧ o' = some z := by
  cases o <;> cases o' <;> simp

theorem constant_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).gC.getD j false = inGroup x.a.toList "const" '(' j := by
  refine group_eq h .constant hj fun k hk => ?_
  simp only [Base.head, Base.key, Option.ite_none_right_eq_some, h.close, At_cons, At_nil,
    fit_word, fit_punct, Bool.and_true, s_const, Bool.and_eq_true, any_eq_some, and_assoc,
    exists_and_left]

theorem declares_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).gD.getD j false =
      (inGroup x.a.toList "var" '(' j || inGroup x.a.toList "type" '(' j ||
        inGroup x.a.toList "const" '(' j || inGroup x.a.toList "struct" '{' j) := by
  have e : (scopes x).gD.getD j false = someFrom (fun k =>
      ((W x.a k wVar || W x.a k wType || W x.a k wConst) && P x.a (k + 1) '(' ||
        (W x.a k wStruct && P x.a (k + 1) '{')) &&
      ((Models.GoScope.close x.a.toList (k + 2)).any fun z =>
        (Models.GoScope.close x.a.toList j).any (· == z))) 0 j := by
    refine group_eq h .declares hj fun k hk => ?_
    simp only [Base.head, Base.key, Option.ite_none_right_eq_some, h.close, Bool.and_eq_true,
      any_eq_some, and_assoc, exists_and_left]
  rw [e, Bool.eq_iff_iff]
  simp only [inGroup, Bool.or_eq_true, someFrom_iff, At_cons, At_nil, fit_word, fit_punct,
    Bool.and_true, s_const, s_var, s_type, s_struct, Bool.and_eq_true]
  constructor
  · rintro ⟨k, h0, hk, ⟨(hw | hw) | hw, hp⟩ | ⟨hw, hp⟩, hz⟩
    · exact .inl (.inl (.inl ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩))
    · exact .inl (.inl (.inr ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩))
    · exact .inl (.inr ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩)
    · exact .inr ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩
  · rintro (((⟨k, h0, hk, ⟨hw, hp⟩, hz⟩ | ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩) | ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩) |
      ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩)
    · exact ⟨k, h0, hk, .inl ⟨.inl (.inl hw), hp⟩, hz⟩
    · exact ⟨k, h0, hk, .inl ⟨.inl (.inr hw), hp⟩, hz⟩
    · exact ⟨k, h0, hk, .inl ⟨.inr hw, hp⟩, hz⟩
    · exact ⟨k, h0, hk, .inr ⟨hw, hp⟩, hz⟩

theorem reads_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).reads j = reads x.a.toList j := by
  simp only [Scopes.reads, reads, constant_eq h hj, After_punct, After_ident, selectedF_eq,
    touchesF_eq, isHeaderF_eq, At_cons, At_nil, fit_punct, Bool.and_true]
  rfl

theorem declared_eq {x : Base} (h : x.Ok) {n : Nat} (hn : n < x.a.size) :
    (scopes x).declared n = declared x.a.toList n := by
  have e1 : (scopes x).gR.getD n false = someFrom (fun j =>
      At x.a.toList j [.word "func", .punct '('] && outside x.a.toList j &&
        Models.GoScope.close x.a.toList (j + 2) == some (n - 1)) 0 n := by
    refine group_eq h .receiver hn fun k hk => ?_
    simp only [Base.head, Base.key, Option.ite_none_right_eq_some, h.close, h.out k (by omega),
      At_cons, At_nil, fit_word, fit_punct, Bool.and_true, s_func, Bool.and_eq_true, beq_iff_eq,
      and_assoc]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨n - 1, a, b, c, d, rfl⟩
    · rintro ⟨z, a, b, c, d, e⟩; cases e; exact ⟨a, b, c, d⟩
  have e2 : decide (n < (scopes x).mI.getD n 0) = someFrom (fun j =>
      At x.a.toList j [.word "interface", .punct '{'] &&
        (Models.GoScope.close x.a.toList (j + 2)).any (n < ·)) 0 n := by
    refine far_eq .iface hn fun k hk => ?_
    simp only [Base.head, Option.ite_none_right_eq_some, h.close, At_cons, At_nil, fit_word,
      fit_punct, Bool.and_true, s_interface, Bool.and_eq_true, Option.any_eq_true, and_assoc,
      exists_and_left, decide_eq_true_eq]
  simp only [Scopes.declared, declared, e1, e2, After_word, After_punct, s_func]
  rfl

theorem mayDeclare_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).mayDeclare j = mayDeclare x.a.toList j := by
  simp only [Scopes.mayDeclare, mayDeclare, declares_eq h hj, After_punct, After_word, s_var,
    s_type, s_const, Bool.or_assoc]
  rfl

theorem mayBeParameter_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).mayBeParameter j = mayBeParameter x.a.toList j := by
  have e : decide (j < (scopes x).mR.getD j 0) = someFrom (fun k =>
      At x.a.toList k [.word "func", .punct '('] && outside x.a.toList k &&
        (Models.GoScope.close x.a.toList (k + 2)).any (j < ·)) 0 j := by
    refine far_eq .receiver hj fun k hk => ?_
    simp only [Base.head, Option.ite_none_right_eq_some, h.close, h.out k (by omega), At_cons,
      At_nil, fit_word, fit_punct, Bool.and_true, s_func, Bool.and_eq_true, Option.any_eq_true,
      and_assoc, exists_and_left, decide_eq_true_eq]
  simp only [Scopes.mayBeParameter, mayBeParameter, ofReceiver, e, After_punct, At_cons, At_nil,
    fit_punct, fit_ident, Bool.and_true]
  rfl

theorem local_iff {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) : (scopes x).local j = true ↔
    (0 < j ∧ W x.a (j - 1) wType = true ∧ outside x.a.toList (j - 1) = false) ∨
      ∃ k < j, ∃ z, W x.a k wType = true ∧ P x.a (k + 1) '(' = true ∧ outside x.a.toList k = false ∧
        Models.GoScope.close x.a.toList (k + 2) = some z ∧ j < z := by
  have e : j < (scopes x).mT.getD j 0 ↔ _ := far_spec x .localType hj j
  simp only [Scopes.local, Bool.or_eq_true, decide_eq_true_eq, e]
  change (WB x.a j wType && !x.out (j - 1)) = true ∨ _ ↔ _
  rw [h.out (j - 1) (by omega)]
  simp only [WB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
  refine or_congr Iff.rfl (exists_congr fun k => and_congr_right fun hk => exists_congr fun z => ?_)
  simp only [Base.head, Option.ite_none_right_eq_some, h.close, h.out k (by omega),
    Bool.and_eq_true, Bool.not_eq_true', and_assoc]

/-! ## Names -/

theorem same_iff {a : Array Token} {i j : Nat} : same a.toList i j = true ↔
    ∃ t u, a[i]? = some t ∧ a[j]? = some u ∧ t.kind = .ident ∧ t.text = u.text := by
  unfold same
  simp only [Array.getElem?_toList]
  cases a[i]? <;> cases a[j]? <;> simp

theorem badGo_spec (x : Scopes) (w : Ask) (k : Nat) (s : Std.HashSet (List Char)) (y : List Char) :
    (badGo x w k s).contains y = true ↔ s.contains y = true ∨
      ∃ j < k, ∃ t, x.b.a[j]? = some t ∧ t.kind = .ident ∧ x.bad w j = true ∧ t.text = y := by
  induction k generalizing s with
  | zero => simp [badGo]
  | succ k ih =>
    rw [badGo, ih]
    have split : (∃ j < k + 1, ∃ t, x.b.a[j]? = some t ∧ t.kind = .ident ∧ x.bad w j = true ∧
          t.text = y) ↔
        (∃ t, x.b.a[k]? = some t ∧ t.kind = .ident ∧ x.bad w k = true ∧ t.text = y) ∨
        ∃ j < k, ∃ t, x.b.a[j]? = some t ∧ t.kind = .ident ∧ x.bad w j = true ∧ t.text = y := by
      constructor
      · rintro ⟨j, hj, r⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inr ⟨j, hj, r⟩
        · exact .inl r
      · rintro (r | ⟨j, hj, r⟩)
        · exact ⟨k, by omega, r⟩
        · exact ⟨j, by omega, r⟩
    rw [split, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    cases x.b.a[k]? with
    | none => simp
    | some t =>
      simp only [Option.some.injEq, exists_eq_left']
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        simp [hc.1, hc.2, or_comm]
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        constructor
        · exact .inl
        · rintro (h | ⟨h1, h2, -⟩)
          · exact h
          · exact absurd ⟨h1, h2⟩ hc

theorem clean_iff {x : Base} (h : x.Ok) (w : Ask) (i : Nat) :
    clean x.a (badGo (scopes x) w x.a.size ∅) i = true ↔
      ∀ j < x.a.size, same x.a.toList i j = true → (scopes x).bad w j = false := by
  unfold clean
  cases hi : x.a[i]? with
  | none =>
    simp only [true_iff]
    intro j _ hs
    obtain ⟨t, u, ht, -⟩ := same_iff.1 hs
    rw [hi] at ht; cases ht
  | some t =>
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    rw [← Bool.not_eq_true, badGo_spec]
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or]
    constructor
    · intro hc j hj hs
      obtain ⟨t', u, ht, hu, hk, he⟩ := same_iff.1 hs
      rw [hi] at ht; cases ht
      rcases hc with hc | hc
      · exact absurd hk hc
      · refine Bool.eq_false_iff.2 fun hb => hc ⟨j, hj, u, hu, h.ident hi hu hk he, hb, he.symm⟩
    · intro hc
      by_cases hk : t.kind = .ident
      · refine .inr ?_
        rintro ⟨j, hj, u, hu, -, hb, he⟩
        have := hc j hj (same_iff.2 ⟨t, u, hi, hu, hk, he.symm⟩)
        rw [hb] at this; cases this
      · exact .inl hk

theorem imported_eq {x : Base} (h : x.Ok) (q : Nat) :
    clean x.a (names (scopes x)).packages q = imported x.a.toList q := by
  rw [Bool.eq_iff_iff]
  refine (clean_iff h .package q).trans ?_
  unfold imported
  rw [allFrom_iff]
  simp only [Nat.zero_le, forall_const, Array.length_toList]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp only [Scopes.bad, After_punct, selectedF_eq, At_cons, At_nil, fit_string, Bool.and_true]
  change (_ → (!(PB x.a j '.' || selected x.a.toList j || Q x.a (j + 1))) = false) ↔ _
  cases same x.a.toList q j <;> cases PB x.a j '.' <;> cases selected x.a.toList j <;> simp

theorem ofFunction_eq {x : Base} (h : x.Ok) (q : Nat) :
    clean x.a (names (scopes x)).functions q = ofFunction x.a.toList q := by
  rw [Bool.eq_iff_iff]
  refine (clean_iff h .function q).trans ?_
  unfold ofFunction
  rw [allFrom_iff]
  simp only [Nat.zero_le, forall_const, Array.length_toList]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp only [Scopes.bad, After_punct, calledF_eq, At_cons, At_nil, fit_punct, Bool.and_true,
    mayDeclare_eq h hj]
  change (_ → (!(PB x.a j '.' || (called x.a.toList j && _) || P x.a (j + 1) ')')) = false) ↔ _
  cases same x.a.toList q j <;> cases PB x.a j '.' <;> cases called x.a.toList j <;>
    cases mayDeclare x.a.toList j <;> simp

theorem ofPackage_eq {x : Base} (h : x.Ok) (t : Nat) :
    clean x.a (names (scopes x)).types t = ofPackage x.a.toList t := by
  rw [Bool.eq_iff_iff]
  refine (clean_iff h .type t).trans ?_
  unfold ofPackage
  rw [allFrom_iff]
  simp only [Nat.zero_le, forall_const, Array.length_toList, Scopes.bad, Bool.or_eq_false_iff,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro hc j hj
    refine ⟨Bool.eq_false_iff.2 fun hd => ?_, ?_⟩
    · simp only [declaresLocally, At_cons, At_nil, fit_word, fit_punct, Bool.and_true, s_type,
        Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.any_eq_true,
        someFrom_iff] at hd
      obtain ⟨⟨hw, ho⟩, hs | ⟨hp, z, hz, y, hy, hyz, hs⟩⟩ := hd
      · have hj' : j + 1 < x.a.size := by
          obtain ⟨_, u, -, hu, -⟩ := same_iff.1 hs
          exact (Array.getElem?_eq_some_iff.1 hu).1
        have := (hc _ hj' hs).1
        rw [(local_iff h hj').2 (.inl ⟨by omega, hw, ho⟩)] at this
        cases this
      · have hj' : y < x.a.size := by
          obtain ⟨_, u, -, hu, -⟩ := same_iff.1 hs
          exact (Array.getElem?_eq_some_iff.1 hu).1
        have := (hc _ hj' hs).1
        rw [(local_iff h hj').2 (.inr ⟨j, by omega, z, hw, hp, ho, hz, hyz⟩)] at this
        cases this
    · cases hs : same x.a.toList t j with
      | false => exact .inl rfl
      | true => exact .inr ((mayBeParameter_eq h hj).symm.trans (hc j hj hs).2)
  · intro hc j hj hs
    refine ⟨Bool.eq_false_iff.2 fun hl => ?_, ?_⟩
    · rcases (local_iff h hj).1 hl with ⟨h0, hw, ho⟩ | ⟨k, hk, z, hw, hp, ho, hz, hjz⟩
      · have := (hc (j - 1) (by omega)).1
        simp only [declaresLocally, At_cons, At_nil, fit_word, Bool.and_true, s_type, hw, ho,
          Nat.sub_add_cancel h0, hs] at this
        simp at this
      · have hne : j ≠ k + 1 := by
          rintro rfl
          obtain ⟨t, u, ht, hu, hk, he⟩ := same_iff.1 hs
          have := h.ident ht hu hk he
          simp [P, hu, this] at hp
        have hd := (hc k (by omega)).1
        have : someFrom (same x.a.toList t) (k + 2) z = true :=
          someFrom_iff.2 ⟨j, by omega, hjz, hs⟩
        simp [declaresLocally, At_cons, At_nil, fit_word, fit_punct, s_type, hw, ho, hp, hz,
          this] at hd
    · rw [mayBeParameter_eq h hj]
      rcases (hc j hj).2 with h' | h'
      · rw [hs] at h'; cases h'
      · exact h'

end ScopeProofs

/-! ## Settings -/

section FlowProofs

theorem b_scopes (x : Base) : (scopes x).b = x := rfl
theorem s_names (x : Scopes) : (names x).s = x := rfl

/-- The token at `k` is the identifier `y`. -/
def Named (a : Array Token) (k : Nat) (y : List Char) : Prop :=
  ∃ u, a[k]? = some u ∧ u.kind = .ident ∧ u.text = y

theorem Named.lt {a : Array Token} {k : Nat} {y : List Char} (h : Named a k y) : k < a.size := by
  obtain ⟨u, hu, -⟩ := h
  exact (Array.getElem?_eq_some_iff.1 hu).1

theorem Named.text {a : Array Token} {k : Nat} {y : List Char} {t : Token} (h : Named a k y)
    (ht : a[k]? = some t) : t.kind = .ident ∧ t.text = y := by
  obtain ⟨u, hu, h⟩ := h
  rw [ht] at hu; cases hu; exact h

theorem same_named {x : Base} (h : x.Ok) {i j : Nat} {t : Token} (ht : x.a[i]? = some t)
    (hk : t.kind = .ident) : same x.a.toList i j = true ↔ Named x.a j t.text := by
  rw [same_iff]
  constructor
  · rintro ⟨t', u, ht', hu, hk', he⟩
    rw [ht] at ht'; cases ht'
    exact ⟨u, hu, h.ident ht hu hk he, he.symm⟩
  · rintro ⟨u, hu, -, he⟩
    exact ⟨t, u, ht, hu, hk, he.symm⟩

theorem literal_eq {x : Base} (h : x.Ok) (p t z : Nat) : literal x.a.toList p t = some z ↔
    (names (scopes x)).literal p = some (t, z) := by
  have e : At x.a.toList p [.punct '&'] = P x.a p '&' := by
    rw [At_cons, At_nil, fit_punct, Bool.and_true]
  unfold literal Names.literal
  dsimp only [s_names, b_scopes]
  rw [e]
  generalize (if P x.a p '&' = true then p + 1 else p) = b
  simp only [At_cons, At_nil, Bool.and_true, fit_punct, fit_ident,
    imported_eq h, ofPackage_eq h, h.close, touchesF_eq]
  by_cases hb : I x.a b = true
  · by_cases h1 : P x.a (b + 1) '{' = true
    · have h2 : P x.a (b + 1) '.' = false := by
        unfold P at h1 ⊢
        cases hx : x.a[b + 1]? with
        | none => rfl
        | some u =>
          simp only [hx, Bool.and_eq_true, beq_iff_eq] at h1
          simp [h1]
      simp only [hb, h1, h2, ite_true, Bool.false_and, Bool.and_false, Bool.or_false,
        Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true,
        beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨⟨rfl, h3⟩, -⟩, h4⟩, h5⟩
        exact ⟨⟨h4, h3⟩, z, h5, rfl, rfl⟩
      · rintro ⟨⟨h4, h3⟩, z', h5, rfl, rfl⟩
        exact ⟨⟨⟨⟨rfl, h3⟩, hb, h1⟩, h4⟩, h5⟩
    · simp only [Bool.not_eq_true] at h1
      simp only [hb, h1, ite_true, Bool.false_eq_true, ite_false, Bool.true_and,
        Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true,
        beq_iff_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨⟨⟨rfl, -⟩ | ⟨⟨rfl, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩
        · rw [h1] at h5; cases h5
        · exact ⟨⟨⟨⟨⟨h2, h4⟩, h5⟩, h6⟩, h3⟩, z, h7, rfl, rfl⟩
      · rintro ⟨⟨⟨⟨⟨h2, h4⟩, h5⟩, h6⟩, h3⟩, z', h7, rfl, rfl⟩
        exact ⟨⟨⟨.inr ⟨⟨rfl, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false, Bool.or_false,
      Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, iff_false]
    rintro ⟨⟨⟨⟨rfl, -⟩, h4, -⟩, -⟩, -⟩
    rw [hb] at h4; cases h4

theorem literal_bounds {x : Base} {p t z : Nat} (hl : literal x.a.toList p t = some z) :
    p ≤ t ∧ t + 2 ≤ z ∧ z < x.a.size ∧ I x.a t = true := by
  unfold literal at hl
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, At_cons,
    fit_ident] at hl
  obtain ⟨⟨⟨ht, hi, -⟩, -⟩, hz⟩ := hl
  have := close_bounds hz
  rw [Array.length_toList] at this
  refine ⟨?_, this.1, this.2, hi⟩
  rcases ht with ⟨rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩ <;> split <;> omega

theorem inBody_iff {x : Base} (h : x.Ok) {v b : Nat} (hv : v < x.a.size) (hb : b < x.a.size) :
    inBody x.a.toList v b = true ↔ b < (scopes x).stopAt v := by
  rw [(stops_spec x hv).2 b hb]
  unfold inBody
  rw [allFrom_iff]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [Nat.lt_succ_iff]
  refine forall_congr' fun hk => ?_
  simp only [Base.stop, h.out k (by omega), At_cons, At_nil, After_punct, fit_word, Bool.and_true,
    s_func, Bool.not_eq_true']
  rfl

theorem P_ne {a : Array Token} {i : Nat} {c d : Char} (hp : P a i c = true) (hd : c ≠ d) :
    P a i d = false := by
  unfold P at hp ⊢
  cases hx : a[i]? with
  | none => rfl
  | some u =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq] at hp
    simp [hp, hd]

theorem P_not_I {a : Array Token} {i : Nat} {c : Char} (hp : P a i c = true) : I a i = false := by
  unfold P at hp
  unfold I
  cases hx : a[i]? with
  | none => rfl
  | some u =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq] at hp
    simp [hp]

theorem setting_iff {x : Base} (h : x.Ok) {a v t : Nat} (hv : v < a) (ha : a < x.a.size) :
    (setTo x.a.toList a a v t || receives x.a.toList a a v t) = true ↔
      same x.a.toList a v = true ∧ ∃ s, (names (scopes x)).setting v = some s ∧ s.type = t ∧
        s.lo ≤ a ∧ a < s.hi ∧ kept x.a.toList a s.lo a = true := by
  unfold setTo receives Names.setting
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, At_cons, At_nil, fit_punct,
    fit_word, fit_ident, s_func, Bool.and_true, Bool.not_eq_true', Option.any_eq_true, inHeader,
    After_word, After_punct, s_if, s_for, s_switch, s_names, b_scopes, h.close,
    inBody_iff h (Nat.lt_trans hv ha) ha, beq_iff_eq]
  by_cases hc : P x.a (v + 1) ':' = true
  · have hi := P_not_I hc
    have hs := P_ne (d := '*') hc (by decide)
    simp only [hc, hs, ite_true, Bool.false_eq_true, and_false, or_false]
    constructor
    · rintro (⟨⟨⟨hsame, -, h2⟩, h3⟩, z, hz, ⟨⟨hza, h4⟩, w, hw, haw⟩, hkept⟩ |
        ⟨⟨⟨⟨-, ht⟩, h4, -⟩, -⟩, -⟩)
      · refine ⟨hsame, ⟨t, z + 1, w⟩, ?_, rfl, hza, haw, hkept⟩
        rw [ite_eq_left ⟨h2, h3⟩, (literal_eq h _ _ _).1 hz]
        simp only [h4, ite_true, hw, Option.map_some]
      · rcases ht with rfl
        rw [hi] at h4; cases h4
    · rintro ⟨hsame, s, hset, rfl, hlo, hhi, hkept⟩
      rw [Option.ite_none_right_eq_some] at hset
      obtain ⟨⟨h2, h3⟩, hset⟩ := hset
      split at hset
      · rename_i t z hl
        rw [Option.ite_none_right_eq_some] at hset
        obtain ⟨h4, hset⟩ := hset
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hset
        exact .inl ⟨⟨⟨hsame, trivial, h2⟩, h3⟩, z, (literal_eq h _ _ _).2 hl,
          ⟨⟨hlo, h4⟩, w, hw, hhi⟩, hkept⟩
      · cases hset
  · simp only [hc, Bool.false_eq_true, ite_false, false_and, and_false, false_or]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨h2, hsame⟩, h3, h4⟩, h5⟩, ht⟩, h6, h7, h8, h9⟩, hkept⟩, hb⟩
      refine ⟨hsame, ⟨t, v + 1, (scopes x).stopAt v⟩, ?_, rfl, hv, hb, hkept⟩
      have e1 : v - 2 + 1 = v - 1 := by omega
      rw [e1] at h4
      rw [h.out _ (by omega), ite_eq_left ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩]
      rcases ht with rfl | ⟨rfl, hs⟩
      · have : P x.a (v + 1) '*' = false := by
          cases hs : P x.a (v + 1) '*' with
          | false => rfl
          | true => rw [P_not_I hs] at h6; cases h6
        simp only [this, Bool.false_eq_true, ite_false]
        rw [ite_eq_left ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩]
      · simp only [hs, ite_true]
        rw [ite_eq_left ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩]
    · rintro ⟨hsame, s, hset, rfl, hlo, hhi, hkept⟩
      rw [Option.ite_none_right_eq_some] at hset
      obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, hset⟩ := hset
      rw [h.out _ (by omega)] at h5
      have e1 : v - 1 = v - 2 + 1 := by omega
      rw [e1] at h4
      rw [Option.ite_none_right_eq_some] at hset
      obtain ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, hset⟩ := hset
      cases hset
      refine ⟨⟨⟨⟨⟨⟨⟨h2, hsame⟩, h3, h4⟩, h5⟩, ?_⟩, h6, h7, h8, h9⟩, hkept⟩, hhi⟩
      by_cases hs : P x.a (v + 1) '*' = true
      · simp [hs]
      · simp [hs]

theorem setting_later {x : Base} (h : x.Ok) {v : Nat} {s : Setting}
    (hs : (names (scopes x)).setting v = some s) :
    v < s.lo := by
  unfold Names.setting at hs
  dsimp only at hs
  split at hs
  · rw [Option.ite_none_right_eq_some] at hs
    replace hs := hs.2
    split at hs
    · rename_i t z hl
      have := literal_bounds ((literal_eq h _ _ _).2 hl)
      rw [Option.ite_none_right_eq_some] at hs
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 hs.2
      simp only
      omega
    · cases hs
  · rw [Option.ite_none_right_eq_some] at hs
    replace hs := hs.2
    simp only [Option.ite_none_right_eq_some] at hs
    cases hs.2
    exact Nat.lt_succ_self v

/-! ## The settings that hold -/

theorem mem_frontGo {p : Nat} {l : List Setting} {s : Setting} (hs : p < s.hi) :
    s ∈ frontGo p l ↔ s ∈ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold frontGo
    split
    · rfl
    · rename_i hp
      rw [ih, List.mem_cons]
      exact ⟨.inr, fun h => h.resolve_left fun h => hp (h ▸ hs)⟩

theorem mem_liveGo {p : Nat} {l : List Setting} {s : Setting} (hs : p < s.hi) :
    s ∈ liveGo p l ↔ s ∈ l := by
  rw [← mem_frontGo (l := l) hs, liveGo]
  cases frontGo p l with
  | nil => rfl
  | cons a l => rw [List.mem_cons, List.mem_cons, mem_frontGo hs]

theorem mem_startGo {l : List (List Char × Setting)}
    {m : Std.HashMap (List Char) (List Setting)} {y : List Char} {s : Setting} :
    s ∈ (startGo l m).getD y [] ↔ s ∈ m.getD y [] ∨ (y, s) ∈ l := by
  induction l generalizing m with
  | nil => simp [startGo]
  | cons a l ih =>
    obtain ⟨y', s'⟩ := a
    rw [startGo, ih, Std.HashMap.getD_insert, List.mem_cons, Prod.mk.injEq]
    by_cases e : y' = y
    · subst e
      simp only [beq_self_eq_true, ite_true, List.mem_cons, true_and]
      rw [or_assoc, or_left_comm]
    · simp only [beq_eq_false_iff_ne.2 e, Bool.false_eq_true, ite_false, Ne.symm e, false_and,
        false_or]

theorem onlyGo_some {p t t' : Nat} {l : List Setting} :
    onlyGo p l (some t') = some t ↔ t' = t ∧ ∀ s ∈ l, s.lo ≤ p → p < s.hi → s.type = t := by
  induction l with
  | nil => simp [onlyGo]
  | cons a l ih =>
    unfold onlyGo
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.forall_mem_cons]
    split
    · rename_i hp
      split
      · rename_i e
        subst e
        rw [ih]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ _ => h1, h2⟩
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rename_i e
        constructor
        · intro h; cases h
        · rintro ⟨rfl, h1, -⟩; exact absurd (h1 hp.1 hp.2).symm e
    · rename_i hp
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 h4 => absurd ⟨h3, h4⟩ hp, h2⟩
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

theorem onlyGo_none {p t : Nat} {l : List Setting} :
    onlyGo p l none = some t ↔ (∃ s ∈ l, s.lo ≤ p ∧ p < s.hi ∧ s.type = t) ∧
      ∀ s ∈ l, s.lo ≤ p → p < s.hi → s.type = t := by
  induction l with
  | nil => simp [onlyGo]
  | cons a l ih =>
    unfold onlyGo
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp,
      exists_eq_or_imp]
    split
    · rename_i hp
      rw [onlyGo_some]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inl ⟨hp.1, hp.2, h1⟩, fun _ _ => h1, h2⟩
      · rintro ⟨-, h1, h2⟩; exact ⟨h1 hp.1 hp.2, h2⟩
    · rename_i hp
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, fun h3 h4 => absurd ⟨h3, h4⟩ hp, h2⟩
      · rintro ⟨⟨h3, h4, -⟩ | h1, -, h2⟩
        · exact absurd ⟨h3, h4⟩ hp
        · exact ⟨h1, h2⟩

/-- `s` is a setting of the name `y` before `j` which every use up to `j` only reads. -/
def Held (x : Base) (j : Nat) (y : List Char) (s : Setting) : Prop :=
  ∃ v < j, Named x.a v y ∧ (names (scopes x)).setting v = some s ∧
    ∀ k, s.lo ≤ k → k < j → Named x.a k y → (scopes x).reads k = true

theorem held_succ {x : Base} (h : x.Ok) {j : Nat} {y : List Char} {s : Setting}
    (hn : Named x.a j y) : Held x (j + 1) y s ↔
      (Held x j y s ∨ (names (scopes x)).setting j = some s) ∧
      (s.lo ≤ j → (scopes x).reads j = true) := by
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    refine ⟨?_, fun hl => h3 j hl (Nat.lt_succ_self j) hn⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact .inl ⟨v, hv, h1, h2, fun k hk hkj => h3 k hk (by omega)⟩
    · exact .inr h2
  · rintro ⟨⟨v, hv, h1, h2, h3⟩ | h2, h4⟩
    · refine ⟨v, by omega, h1, h2, fun k hk hkj hky => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hkj | rfl
      · exact h3 k hk hkj hky
      · exact h4 hk
    · have := setting_later h h2
      exact ⟨j, by omega, hn, h2, fun k hk hkj => by omega⟩

theorem held_other {x : Base} {j : Nat} {y : List Char} {s : Setting} (hn : ¬ Named x.a j y) :
    Held x (j + 1) y s ↔ Held x j y s := by
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact ⟨v, hv, h1, h2, fun k hk hkj => h3 k hk (by omega)⟩
    · exact absurd h1 hn
  · rintro ⟨v, hv, h1, h2, h3⟩
    refine ⟨v, by omega, h1, h2, fun k hk hkj hky => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hkj | rfl
    · exact h3 k hk hkj hky
    · exact absurd hky hn

/-- The type of every setting that holds at `j` is `t`, and one does. -/
def Only (x : Base) (j t : Nat) : Prop :=
  isLastF x.a j = true ∧ ∃ y, Named x.a j y ∧
    (∃ s, Held x j y s ∧ s.lo ≤ j ∧ j < s.hi ∧ s.type = t) ∧
      ∀ s, Held x j y s → s.lo ≤ j → j < s.hi → s.type = t

/-- `later` has the settings of names before `j` that start ahead of it. -/
def Later (x : Base) (j : Nat) (later : Array (List (List Char × Setting))) : Prop :=
  ∀ i, j ≤ i → i < x.a.size → ∀ y s, (y, s) ∈ later.getD i [] ↔
    ∃ v < j, Named x.a v y ∧ (names (scopes x)).setting v = some s ∧ s.lo = i

theorem later_succ {x : Base} {j : Nat} {later : Array (List (List Char × Setting))}
    (hj : j < x.a.size) (hs : later.size = x.a.size) (hl : Later x j later) {y : List Char}
    (hn : Named x.a j y) :
    Later x (j + 1) (match (names (scopes x)).setting j with
      | some s => later.setIfInBounds s.lo ((y, s) :: later.getD s.lo [])
      | none => later) := by
  intro i hi hin y' s'
  have split' : (∃ v < j + 1, Named x.a v y' ∧ (names (scopes x)).setting v = some s' ∧ s'.lo = i) ↔
      (∃ v < j, Named x.a v y' ∧ (names (scopes x)).setting v = some s' ∧ s'.lo = i) ∨
        (y' = y ∧ (names (scopes x)).setting j = some s' ∧ s'.lo = i) := by
    constructor
    · rintro ⟨v, hv, h1, r⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact .inl ⟨v, hv, h1, r⟩
      · obtain ⟨u, hu, hk, rfl⟩ := hn
        exact .inr ⟨(h1.text hu).2.symm, r⟩
    · rintro (⟨v, hv, r⟩ | ⟨rfl, r⟩)
      · exact ⟨v, by omega, r⟩
      · exact ⟨j, by omega, hn, r⟩
  rw [split', ← hl i (by omega) hin y' s']
  cases (names (scopes x)).setting j with
  | none => simp
  | some s =>
    simp only [Option.some.injEq]
    by_cases e : s.lo = i
    · subst e
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hs, hin, ite_true,
        Option.getD_some, List.mem_cons, Prod.mk.injEq]
      rw [or_comm]
      exact or_congr Iff.rfl (and_congr_right fun _ =>
        ⟨fun h => ⟨h.symm, by rw [h]⟩, fun h => h.1.symm⟩)
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, e, ite_false]
      refine ⟨.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨-, rfl, h⟩
      exact e h

theorem later_other {x : Base} {j : Nat} {later : Array (List (List Char × Setting))}
    (hl : Later x j later) (hn : ∀ y, ¬ Named x.a j y) : Later x (j + 1) later := by
  intro i hi hin y s
  rw [hl i (by omega) hin y s]
  constructor
  · rintro ⟨v, hv, r⟩; exact ⟨v, by omega, r⟩
  · rintro ⟨v, hv, h1, r⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact ⟨v, hv, h1, r⟩
    · exact absurd h1 (hn y)

theorem slotGo_spec {x : Base} (h : x.Ok) (k j : Nat)
    (later : Array (List (List Char × Setting))) (m : Std.HashMap (List Char) (List Setting))
    (out : Array (Option Nat)) (hk : j + k = x.a.size) (hz : later.size = x.a.size)
    (hl : Later x j later)
    (hm : ∀ y s, j < s.hi → (s ∈ m.getD y [] ↔ Held x j y s ∧ s.lo < j)) (hs : out.size = j)
    (ho : ∀ i < j, ∀ t, out.getD i none = some t ↔ Only x i t) (i : Nat) (hi : i < x.a.size)
    (t : Nat) :
    (slotGo (names (scopes x)) k j later m out).getD i none = some t ↔ Only x i t := by
  induction k generalizing j later m out with
  | zero => exact ho i (by omega) t
  | succ k ih =>
    have hj : j < x.a.size := by omega
    have push : ∀ v, (∀ t, v = some t ↔ Only x j t) →
        ∀ i < j + 1, ∀ t, (out.push v).getD i none = some t ↔ Only x i t := by
      intro v hv i hi t
      rw [getD_push]
      split
      · subst hs; subst i; exact hv t
      · exact ho i (by omega) t
    have hm' : ∀ y s, j < s.hi →
        (s ∈ (startGo (later.getD j []) m).getD y [] ↔ Held x j y s ∧ s.lo ≤ j) := by
      intro y s hh
      rw [mem_startGo, hm y s hh, hl j (Nat.le_refl _) hj]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨v, hv, h1, h2, h3⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨⟨v, hv, h1, h2, fun k hk hkj => by omega⟩, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le h2 with h2 | h2
        · exact .inl ⟨h1, h2⟩
        · obtain ⟨v, hv, h3, h4, -⟩ := h1
          exact .inr ⟨v, hv, h3, h4, h2⟩
    rw [slotGo]
    generalize startGo (later.getD j []) m = m' at hm' ⊢
    simp only [s_names, b_scopes, Array.getElem?_eq_getElem hj]
    by_cases hid : x.a[j].kind = .ident
    · have hn : Named x.a j x.a[j].text := ⟨_, Array.getElem?_eq_getElem hj, hid, rfl⟩
      have hy : ∀ y, Named x.a j y → y = x.a[j].text := fun y hy =>
        (hy.text (Array.getElem?_eq_getElem hj)).2.symm
      have hl' := later_succ hj hz hl hn
      have hz' : (match (names (scopes x)).setting j with
          | some s => later.setIfInBounds s.lo ((x.a[j].text, s) :: later.getD s.lo [])
          | none => later).size = x.a.size := by
        cases (names (scopes x)).setting j <;> simp [hz]
      have step : ∀ s, Held x (j + 1) x.a[j].text s ∧ s.lo < j + 1 ↔
          (Held x j x.a[j].text s ∧ s.lo ≤ j) ∧ (scopes x).reads j = true := by
        intro s
        rw [held_succ h hn]
        constructor
        · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
          · exact ⟨⟨h1, by omega⟩, h2 (by omega)⟩
          · have := setting_later h h1
            omega
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨.inl h1, fun _ => h3⟩, by omega⟩
      have other : ∀ y, y ≠ x.a[j].text → ∀ s, j + 1 < s.hi →
          (s ∈ m'.getD y [] ↔ Held x (j + 1) y s ∧ s.lo < j + 1) := by
        intro y e s hs
        rw [held_other fun h => e (hy y h), hm' y s (by omega), Nat.lt_succ_iff]
      simp only [hid, beq_self_eq_true, ite_true]
      split
      · rename_i h1
        refine ih (j + 1) _ _ _ (by omega) hz' hl' (fun y s hs => ?_) (by simp [hs])
          (push _ fun t => ?_)
        · by_cases e : y = x.a[j].text
          · subst e
            rw [step, ← hm' _ _ (by omega), h1]
            simp
          · exact other y e s hs
        · constructor
          · intro h; cases h
          · rintro ⟨-, y, h3, ⟨s, h4, h5, h6, -⟩, -⟩
            cases hy y h3
            have := (hm' _ _ h6).2 ⟨h4, h5⟩
            rw [h1] at this
            cases this
      · refine ih (j + 1) _ _ _ (by omega) hz' hl' (fun y s hs => ?_) (by simp [hs])
          (push _ fun t => ?_)
        · rw [Std.HashMap.getD_insert]
          by_cases e : y = x.a[j].text
          · subst e
            simp only [beq_self_eq_true, ite_true]
            rw [step, ← hm' _ _ (by omega)]
            have e1 : s ∈ (if isLastF x.a j = true then
                liveGo j (m'.getD x.a[j].text []) else m'.getD x.a[j].text []) ↔
                s ∈ m'.getD x.a[j].text [] := by
              split
              · exact mem_liveGo (by omega)
              · rfl
            by_cases hr : (scopes x).reads j = true
            · simp only [hr, ite_true, and_true]
              exact e1
            · simp only [hr, Bool.false_eq_true, ite_false, and_false, List.not_mem_nil]
          · rw [ite_eq_right (by simpa using fun h => e h.symm)]
            exact other y e s hs
        · unfold Only
          by_cases hl : isLastF x.a j = true
          · simp only [hl, ite_true, onlyGo_none, true_and]
            constructor
            · rintro ⟨⟨s, h1, h3, h2, h4⟩, h5⟩
              refine ⟨_, hn, ⟨s, ((hm' _ _ h2).1 ((mem_liveGo h2).1 h1)).1, h3, h2, h4⟩,
                fun s h1 h2 h3 => ?_⟩
              exact h5 s ((mem_liveGo h3).2 ((hm' _ _ h3).2 ⟨h1, h2⟩)) h2 h3
            · rintro ⟨y, h0, ⟨s, h1, h2, h3, h4⟩, h5⟩
              cases hy y h0
              refine ⟨⟨s, (mem_liveGo h3).2 ((hm' _ _ h3).2 ⟨h1, h2⟩), h2, h3, h4⟩,
                fun s h1 h2 h3 => ?_⟩
              exact h5 s ((hm' _ _ h3).1 ((mem_liveGo h3).1 h1)).1 h2 h3
          · simp [hl]
    · simp only [beq_eq_false_iff_ne.2 hid, Bool.false_eq_true, ite_false]
      have hn : ∀ y, ¬ Named x.a j y := fun y hy =>
        hid (hy.text (Array.getElem?_eq_getElem hj)).1
      refine ih (j + 1) _ _ _ (by omega) hz (later_other hl hn) (fun y s hs => ?_) (by simp [hs])
        (push _ fun t => ?_)
      · rw [held_other (hn y), hm' y s (by omega), Nat.lt_succ_iff]
      · constructor
        · intro h; cases h
        · rintro ⟨-, y, hy, -⟩; exact absurd hy (hn y)

theorem slots_spec {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) (t : Nat) :
    (flow (names (scopes x))).T.getD i none = some t ↔ Only x i t := by
  refine slotGo_spec h x.a.size 0 (Array.replicate x.a.size []) ∅ Array.empty (by simp) (by simp)
    (fun i _ hi y s => ?_) (fun y s _ => ?_) rfl (by simp) i hi t
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hi, ite_true,
      Option.getD_some, List.not_mem_nil, Nat.not_lt_zero, false_and, exists_false]
  · simp [Held]

/-- What `handles` asks of a variable. -/
theorem held_iff {x : Base} (h : x.Ok) {a t : Nat} (ha : a < x.a.size) :
    (∃ y, Named x.a a y ∧ ∃ s, Held x a y s ∧ s.lo ≤ a ∧ a < s.hi ∧ s.type = t) ↔
      someFrom (fun v => setTo x.a.toList a a v t || receives x.a.toList a a v t) 0 a = true := by
  have key : ∀ {y v s}, Named x.a a y → (kept x.a.toList a s a = true ↔
      ∀ k, s ≤ k → k < a → Named x.a k y → (scopes x).reads k = true) ∧
      (same x.a.toList a v = true ↔ Named x.a v y) := by
    intro y v s hy
    obtain ⟨u, hu, hk, rfl⟩ := hy
    refine ⟨?_, same_named h hu hk⟩
    unfold kept
    rw [allFrom_iff]
    refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hka => ?_
    rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, same_named h hu hk,
      reads_eq h (by omega)]
    exact ⟨fun h1 h2 => h1.resolve_left fun h3 => h3 h2,
      fun h1 => (Classical.em _).elim (fun h2 => .inr (h1 h2)) .inl⟩
  rw [someFrom_iff]
  constructor
  · rintro ⟨y, hy, s, ⟨v, hv, h1, h2, h3⟩, h4, h5, rfl⟩
    exact ⟨v, Nat.zero_le _, hv, (setting_iff h hv ha).2
      ⟨(key (s := 0) hy).2.2 h1, s, h2, rfl, h4, h5,
      (key (v := 0) hy).1.2 h3⟩⟩
  · rintro ⟨v, -, hv, hs⟩
    obtain ⟨h1, s, h2, rfl, h4, h5, h6⟩ := (setting_iff h hv ha).1 hs
    obtain ⟨u, w, hu, hw, hk, he⟩ := same_iff.1 h1
    have hy : Named x.a a u.text := ⟨u, hu, hk, rfl⟩
    exact ⟨_, hy, s, ⟨v, hv, (key (s := 0) hy).2.1 h1, h2, (key (v := 0) hy).1.1 h6⟩, h4, h5, rfl⟩

theorem slots_iff {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) (t : Nat) :
    (flow (names (scopes x))).T.getD i none = some t ↔ isLast x.a.toList i = true ∧
      someFrom (fun v => setTo x.a.toList i i v t || receives x.a.toList i i v t) 0 i = true ∧
      ∀ t', someFrom (fun v => setTo x.a.toList i i v t' || receives x.a.toList i i v t') 0 i =
        true → t' = t := by
  rw [slots_spec h hi, Only, isLastF_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    refine ⟨(held_iff h hi).1 ⟨y, hy, h1⟩, fun t' ht => ?_⟩
    obtain ⟨y', hy', s, h3, h4, h5, rfl⟩ := (held_iff h hi).2 ht
    obtain ⟨u, hu, hk, rfl⟩ := hy
    cases (hy'.text hu).2
    exact h2 s h3 h4 h5
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, h1⟩ := (held_iff h hi).2 h1
    exact ⟨y, hy, h1, fun s h3 h4 h5 => h2 _ ((held_iff h hi).1 ⟨y, hy, s, h3, h4, h5, rfl⟩)⟩

end FlowProofs

/-! ## Parameters that are passed on -/

section EntryProofs

/-- The use at `k` reads its variable or passes it to `RegisterService`. -/
def Passes (x : Base) (k : Nat) : Prop :=
  ((scopes x).reads k ||
    (PB x.a k '(' && (decide (0 < k - 1) && W x.a (k - 1 - 1) wService))) = true

/-- `p` is the first parameter of a `RegisterService` method that only passes it on. -/
def Good (x : Base) (p : Nat) : Prop :=
  ∃ y, Named x.a p y ∧ 2 ≤ p ∧ x.service (p - 2) = true ∧
    ∀ k, p + 1 ≤ k → k < (scopes x).stopAt (p - 2) → Named x.a k y → Passes x k

theorem goodGo_spec (x : Base) (i : Nat) (m : Std.HashMap (List Char) Nat) (out : List Bool)
    (hi : i ≤ x.a.size)
    (hm : ∀ y, ∀ e ≤ x.a.size, e ≤ m.getD y x.a.size ↔
      ∀ k, i ≤ k → k < e → Named x.a k y → Passes x k)
    (ho : ∀ k, i + k < x.a.size → (out.getD k false = true ↔ Good x (i + k)))
    (k : Nat) (hk : k < x.a.size) : (goodGo (scopes x) i m out).getD k false = true ↔ Good x k := by
  induction i generalizing m out with
  | zero => simpa [goodGo] using ho k (by omega)
  | succ i ih =>
    have hl : i < x.a.size := by omega
    have cons : ∀ b, (b = true ↔ Good x i) → ∀ k, i + k < x.a.size →
        ((b :: out).getD k false = true ↔ Good x (i + k)) := by
      intro b hb k hk
      cases k with
      | zero => exact hb
      | succ k => simpa [Nat.add_assoc, Nat.add_comm 1] using ho k (by omega)
    have step : ∀ y e, (¬ Named x.a i y ∨ Passes x i) →
        ((∀ k, i + 1 ≤ k → k < e → Named x.a k y → Passes x k) ↔
          ∀ k, i ≤ k → k < e → Named x.a k y → Passes x k) := by
      intro y e hp
      refine ⟨fun h k hk hke hn => ?_, fun h k hk => h k (by omega)⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact hp.resolve_left fun h => h hn
      · exact h k hk hke hn
    rw [goodGo]
    simp only [b_scopes, Array.getElem?_eq_getElem hl]
    by_cases hid : x.a[i].kind = .ident
    · have hn : Named x.a i x.a[i].text := ⟨_, Array.getElem?_eq_getElem hl, hid, rfl⟩
      have hy : ∀ y, Named x.a i y → y = x.a[i].text := fun y hy =>
        (hy.text (Array.getElem?_eq_getElem hl)).2.symm
      simp only [hid, beq_self_eq_true, ite_true]
      refine ih _ _ (by omega) (fun y e he => ?_) (cons _ ?_)
      · by_cases hp : Passes x i
        · unfold Passes at hp
          simp only [hp, ite_true]
          exact (hm y e he).trans (step y e (.inr hp))
        · have hp' := hp
          unfold Passes at hp
          simp only [hp, Bool.false_eq_true, ite_false]
          rw [Std.HashMap.getD_insert]
          by_cases hey : y = x.a[i].text
          · subst hey
            simp only [beq_self_eq_true, ite_true]
            refine ⟨fun h k hk hke => by omega, fun h => Nat.le_of_not_lt fun hlt => ?_⟩
            exact hp' (h i (Nat.le_refl _) hlt hn)
          · simp only [beq_eq_false_iff_ne.2 (Ne.symm hey), Bool.false_eq_true, ite_false]
            exact (hm y e he).trans (step y e (.inl fun h => hey (hy y h)))
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have := (stops_spec x (j := i - 2) (by omega)).1
          exact ⟨_, hn, h1, h2, (hm _ _ this).1 (of_decide_eq_true h3)⟩
        · rintro ⟨y, h0, h1, h2, h3⟩
          cases hy y h0
          have := (stops_spec x (j := i - 2) (by omega)).1
          exact ⟨⟨h1, h2⟩, decide_eq_true ((hm _ _ this).2 h3)⟩
    · have hn : ∀ y, ¬ Named x.a i y := fun y hy =>
        hid (hy.text (Array.getElem?_eq_getElem hl)).1
      simp only [beq_eq_false_iff_ne.2 hid, Bool.false_eq_true, ite_false]
      refine ih _ _ (by omega) (fun y e he => ?_) (cons _ ?_)
      · exact (hm y e he).trans (step y e (.inl (hn y)))
      · constructor
        · intro h; cases h
        · rintro ⟨y, h0, -⟩; exact absurd h0 (hn y)

theorem good_spec (x : Base) {k : Nat} (hk : k < x.a.size) :
    (goodGo (scopes x) x.a.size ∅ []).toArray.getD k false = true ↔ Good x k := by
  rw [getD_toArray]
  refine goodGo_spec x _ _ _ (Nat.le_refl _) (fun y e he => ?_) (fun k hk => by omega) k hk
  simp only [Std.HashMap.getD_empty, he, true_iff]
  intro k hk hke; omega

/-- `p` is a use of the first parameter of the `RegisterService` method that holds `p - 2`. -/
def Fwd (x : Base) (p : Nat) : Prop :=
  ∃ y, Named x.a p y ∧ ∃ q < p, Named x.a q y ∧ Good x q ∧ p - 2 < (scopes x).stopAt (q - 2)

theorem fwdGo_spec (x : Base) {good : Array Bool}
    (hg : ∀ k < x.a.size, good.getD k false = true ↔ Good x k) (k j : Nat)
    (m : Std.HashMap (List Char) Nat) (out : Array Bool) (hk : j + k = x.a.size)
    (hm : ∀ y v, v < m.getD y 0 ↔
      ∃ q < j, Named x.a q y ∧ Good x q ∧ v < (scopes x).stopAt (q - 2)) (hs : out.size = j)
    (ho : ∀ i < j, out.getD i false = true ↔ Fwd x i) (i : Nat) (hi : i < x.a.size) :
    (fwdGo (scopes x) good k j m out).getD i false = true ↔ Fwd x i := by
  induction k generalizing j m out with
  | zero => exact ho i (by omega)
  | succ k ih =>
    have hj : j < x.a.size := by omega
    have push : ∀ v, (v = true ↔ Fwd x j) →
        ∀ i < j + 1, (out.push v).getD i false = true ↔ Fwd x i := by
      intro v hv i hi
      rw [getD_push]
      split
      · subst hs; subst i; exact hv
      · exact ho i (by omega)
    have split' : ∀ y v, (∃ q < j + 1, Named x.a q y ∧ Good x q ∧ v < (scopes x).stopAt (q - 2)) ↔
        v < m.getD y 0 ∨ (Named x.a j y ∧ Good x j ∧ v < (scopes x).stopAt (j - 2)) := by
      intro y v
      rw [hm]
      constructor
      · rintro ⟨q, hq, r⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        · exact .inl ⟨q, hq, r⟩
        · exact .inr r
      · rintro (⟨q, hq, r⟩ | r)
        · exact ⟨q, by omega, r⟩
        · exact ⟨j, by omega, r⟩
    rw [fwdGo]
    simp only [b_scopes, Array.getElem?_eq_getElem hj]
    by_cases hid : x.a[j].kind = .ident
    · have hn : Named x.a j x.a[j].text := ⟨_, Array.getElem?_eq_getElem hj, hid, rfl⟩
      have hy : ∀ y, Named x.a j y → y = x.a[j].text := fun y hy =>
        (hy.text (Array.getElem?_eq_getElem hj)).2.symm
      simp only [hid, beq_self_eq_true, ite_true]
      refine ih (j + 1) _ _ (by omega) (fun y v => ?_) (by simp [hs]) (push _ ?_)
      · rw [split']
        by_cases hgo : good.getD j false = true
        · have hG := (hg j hj).1 hgo
          simp only [hgo, ite_true]
          rw [Std.HashMap.getD_insert]
          by_cases hey : y = x.a[j].text
          · subst hey
            simp only [beq_self_eq_true, ite_true, hn, hG, true_and]
            omega
          · simp only [beq_eq_false_iff_ne.2 (Ne.symm hey), Bool.false_eq_true, ite_false]
            exact ⟨.inl, fun h => h.resolve_right fun h => hey (hy y h.1)⟩
        · have hG := fun h => hgo ((hg j hj).2 h)
          simp only [hgo, Bool.false_eq_true, ite_false]
          exact ⟨.inl, fun h => h.resolve_right fun h => hG h.2.1⟩
      · rw [decide_eq_true_iff, hm]
        constructor
        · intro h; exact ⟨_, hn, h⟩
        · rintro ⟨y, h0, h⟩; cases hy y h0; exact h
    · have hn : ∀ y, ¬ Named x.a j y := fun y hy =>
        hid (hy.text (Array.getElem?_eq_getElem hj)).1
      simp only [beq_eq_false_iff_ne.2 hid, Bool.false_eq_true, ite_false]
      refine ih (j + 1) _ _ (by omega) (fun y v => ?_) (by simp [hs]) (push _ ?_)
      · rw [split']
        exact ⟨.inl, fun h => h.resolve_right fun h => hn y h.1⟩
      · constructor
        · intro h; cases h
        · rintro ⟨y, h0, -⟩; exact absurd h0 (hn y)

theorem fwd_spec (x : Base) {i : Nat} (hi : i < x.a.size) :
    (flow (names (scopes x))).F.getD i false = true ↔ Fwd x i :=
  fwdGo_spec x (fun _ hk => good_spec x hk) x.a.size 0 ∅ Array.empty (by simp) (by simp) rfl
    (by simp) i hi

theorem n_flow (x : Names) : (flow x).n = x := rfl

theorem forwards_eq {x : Base} (h : x.Ok) {r : Nat} (hr : r < x.a.size) :
    (flow (names (scopes x))).forwards r = forwards x.a.toList r := by
  rw [Bool.eq_iff_iff]
  unfold Flow.forwards forwards
  simp only [n_flow, s_names, b_scopes, Bool.and_eq_true, someFrom_iff, At_cons, At_nil, fit_word,
    fit_punct, fit_ident, Bool.and_true, After_punct, s_service]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hr2 : r + 2 < x.a.size := by
      cases hx : x.a[r + 2]? with
      | none => simp [I, hx] at h2
      | some u => exact (Array.getElem?_eq_some_iff.1 hx).1
    obtain ⟨y, hy, q, hq, hqy, ⟨y', hy', hq2, hsv, hp⟩, hstop⟩ := (fwd_spec x hr2).1 h4
    obtain ⟨u, hu, hk, rfl⟩ := hqy
    cases (hy'.text hu).2
    obtain ⟨j, rfl⟩ : ∃ j, q = j + 2 := ⟨q - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at hsv hp hstop
    simp only [Base.service, Bool.and_eq_true] at hsv
    obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := hsv
    refine ⟨j, Nat.zero_le _, by omega, ⟨⟨⟨⟨⟨⟨h5, h6, h7⟩, h8⟩, ?_⟩, h1, h2, h3⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← h.out j (by omega)]; exact h9
    · exact (same_named h hu hk).2 hy
    · exact (inBody_iff h (by omega) hr).2 hstop
    · rw [allFrom_iff]
      intro k hk1 hk2
      rw [Array.length_toList] at hk2
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hs : same x.a.toList (j + 2) k with
      | false => exact .inl (.inl (.inl rfl))
      | true =>
        cases hb : inBody x.a.toList j k with
        | false => exact .inl (.inr rfl)
        | true =>
          have := hp k hk1 ((inBody_iff h (by omega) hk2).1 hb) ((same_named h hu hk).1 hs)
          unfold Passes at this
          rw [Bool.or_eq_true, reads_eq h hk2] at this
          rcases this with h' | h'
          · exact .inl (.inl (.inr h'))
          · refine .inr ?_
            rw [After_word, s_service]; exact h'
  · rintro ⟨j, -, hjr, ⟨⟨⟨⟨⟨⟨h5, h6, h7⟩, h8⟩, h9⟩, h1, h2, h3⟩, hs⟩, hb⟩, hp⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    obtain ⟨u, w, hu, hw, hk, he⟩ := same_iff.1 hs
    have hr2 : r + 2 < x.a.size := (Array.getElem?_eq_some_iff.1 hw).1
    have hy : Named x.a (r + 2) u.text := (same_named h hu hk).1 hs
    rw [fwd_spec x hr2]
    refine ⟨_, hy, j + 2, by omega, ⟨u, hu, hk, rfl⟩, ⟨_, ⟨u, hu, hk, rfl⟩, by omega, ?_, ?_⟩, ?_⟩
    · simp only [Nat.add_sub_cancel, Base.service, Bool.and_eq_true]
      exact ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, by rw [h.out j (by omega)]; exact h9⟩
    · intro k hk1 hk2 hky
      simp only [Nat.add_sub_cancel] at hk2
      have hkn := hky.lt
      have := (allFrom_iff.1 hp) k hk1 (by simpa using hkn)
      rw [(same_named h hu hk).2 hky, (inBody_iff h (by omega) hkn).2 hk2] at this
      unfold Passes
      rw [reads_eq h hkn]
      simpa [After_word, s_service, WB] using this
    · simp only [Nat.add_sub_cancel]
      exact (inBody_iff h (by omega) hr).1 hb

/-! ## The handler of a call -/

theorem literal_not_last {x : Base} {p : Nat} {r : Nat × Nat}
    (hl : (names (scopes x)).literal p = some r) :
    isLastF x.a p = false ∧ x.a[p]?.any isClose = false := by
  unfold Names.literal at hl
  dsimp only [s_names, b_scopes] at hl
  rw [Option.ite_none_right_eq_some] at hl
  obtain ⟨h1, h2⟩ := hl
  have h3 : P x.a p '&' = true ∨ (I x.a p = true ∧ (P x.a (p + 1) '{' = true ∨
      P x.a (p + 1) '.' = true)) := by
    by_cases hc : P x.a p '&' = true
    · exact .inl hc
    · simp only [hc, Bool.false_eq_true, ite_false] at h1 h2
      refine .inr ⟨h1, ?_⟩
      by_cases h4 : P x.a (p + 1) '{' = true
      · exact .inl h4
      · simp only [h4, Bool.false_eq_true, ite_false] at h2
        rw [Option.ite_none_right_eq_some] at h2
        simp only [Bool.and_eq_true] at h2
        exact .inr h2.1.1.1.1.1
  constructor
  · unfold isLastF
    rcases h3 with hc | ⟨-, h4 | h4⟩
    · simp only [hc, ite_true] at h1
      cases hq : P x.a (p + 1) ')' with
      | true => rw [P_not_I hq] at h1; cases h1
      | false =>
        cases hq : P x.a (p + 1) ',' with
        | true => rw [P_not_I hq] at h1; cases h1
        | false => rfl
    · rw [P_ne h4 (by decide), P_ne h4 (by decide)]; rfl
    · rw [P_ne h4 (by decide), P_ne h4 (by decide)]; rfl
  · cases hx : x.a[p]? with
    | none => rfl
    | some u =>
      rcases h3 with hc | ⟨hc, -⟩
      · simp only [P, hx, Bool.and_eq_true, beq_iff_eq] at hc
        simp [isClose, Token.isPunct, hc]
      · simp only [I, hx, beq_iff_eq] at hc
        simp [isClose, Token.isPunct, hc]

theorem handles_iff {x : Base} (h : x.Ok) (r t : Nat) :
    handles x.a.toList r t = true ↔ ∃ c, x.comma (r + 2) = some c ∧
    x.a[c + 1]?.any isClose = false ∧
    ((∃ z, (names (scopes x)).literal (c + 1) = some (t, z) ∧ isLastF x.a z = true) ∨
      (isLastF x.a (c + 1) = true ∧ someFrom (fun v => setTo x.a.toList (c + 1) (c + 1) v t ||
        receives x.a.toList (c + 1) (c + 1) v t) 0 (c + 1) = true)) := by
  unfold handles
  simp only [argument, ← h.comma, Array.getElem?_toList, Option.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, literal_eq h, ← isLastF_eq, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, ⟨c, hc, ha⟩, hb⟩
    split at ha
    · cases ha
    · rename_i hn
      cases ha
      exact ⟨c, hc, by rw [← Bool.not_eq_true, Option.any_eq_true]; exact hn, hb⟩
  · rintro ⟨c, hc, hn, hb⟩
    exact ⟨c + 1, ⟨c, hc, ite_eq_right (by rw [← Option.any_eq_true, hn]; simp)⟩, hb⟩

theorem handles_lt {x : Base} (h : x.Ok) {r t : Nat} (ht : handles x.a.toList r t = true) :
    t < x.a.toList.length := by
  rw [Array.length_toList]
  obtain ⟨c, -, -, ⟨z, hz, -⟩ | ⟨-, hs⟩⟩ := (handles_iff h r t).1 ht
  · have := literal_bounds ((literal_eq h _ _ _).2 hz)
    omega
  · obtain ⟨v, -, -, hv⟩ := someFrom_iff.1 hs
    rw [Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · simp only [setTo, Bool.and_eq_true, Option.any_eq_true] at hv
      obtain ⟨-, z, hz, -⟩ := hv
      have := literal_bounds hz
      omega
    · simp only [receives, Bool.and_eq_true, At_cons, fit_ident] at hv
      have := hv.1.1.2.1
      cases hx : x.a[t]? with
      | none => simp [I, hx] at this
      | some u => exact (Array.getElem?_eq_some_iff.1 hx).1

theorem handles_eq {x : Base} (h : x.Ok) (r : Nat) :
    (flow (names (scopes x))).handles r = one x.a.toList (handles x.a.toList r) := by
  apply Option.ext
  intro t
  have e : one x.a.toList (handles x.a.toList r) = some t ↔ handles x.a.toList r t = true ∧
      ∀ t', handles x.a.toList r t' = true → t' = t := by
    rw [one_eq_some_iff]
    exact ⟨fun h1 => ⟨h1.2.1, fun t' ht => h1.2.2 t' (handles_lt h ht) ht⟩,
      fun h1 => ⟨handles_lt h h1.1, h1.1, fun t' _ ht => h1.2 t' ht⟩⟩
  rw [e]
  simp only [handles_iff h]
  unfold Flow.handles
  simp only [n_flow, s_names, b_scopes]
  cases hc : x.comma (r + 2) with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hl : (names (scopes x)).literal (c + 1) with
    | some p =>
      obtain ⟨t0, z0⟩ := p
      obtain ⟨h1, h2⟩ := literal_not_last hl
      simp only [h1, h2, Bool.false_eq_true, false_and, or_false, true_and, Option.some.injEq,
        Prod.mk.injEq]
      refine Option.ite_none_right_eq_some.trans ?_
      rw [Option.some.injEq]
      constructor
      · rintro ⟨h3, rfl⟩
        exact ⟨⟨z0, ⟨rfl, rfl⟩, h3⟩, fun t' ⟨_, ⟨e1, _⟩, _⟩ => e1.symm⟩
      · rintro ⟨⟨z, ⟨rfl, rfl⟩, h3⟩, -⟩
        exact ⟨h3, rfl⟩
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, false_or]
      refine Option.ite_none_right_eq_some.trans ?_
      constructor
      · rintro ⟨h1, h2⟩
        have hlt : c + 1 < x.a.size := by
          rcases Nat.lt_or_ge (c + 1) x.a.size with h3 | h3
          · exact h3
          · have e1 : ∀ d, P x.a (c + 1 + 1) d = false := fun d => by
              simp [P, Array.getElem?_eq_none (show x.a.size ≤ c + 1 + 1 by omega)]
            simp [isLastF, e1] at h1
        have h3 := (slots_iff h hlt t).1 h2
        refine ⟨⟨?_, h1, h3.2.1⟩, fun t' ht => h3.2.2 t' ht.2.2⟩
        obtain ⟨-, y, ⟨u, hu, hk, -⟩, -⟩ := (slots_spec h hlt t).1 h2
        simp [hu, isClose, Token.isPunct, hk]
      · rintro ⟨⟨h0, h1, h2⟩, h3⟩
        have hlt : c + 1 < x.a.size := by
          rcases Nat.lt_or_ge (c + 1) x.a.size with h3 | h3
          · exact h3
          · have e1 : ∀ d, P x.a (c + 1 + 1) d = false := fun d => by
              simp [P, Array.getElem?_eq_none (show x.a.size ≤ c + 1 + 1 by omega)]
            simp [isLastF, e1] at h1
        exact ⟨h1, (slots_iff h hlt t).2 ⟨(isLastF_eq _ _).symm.trans h1, h2,
          fun t' ht => h3 t' ⟨h0, h1, ht⟩⟩⟩

end EntryProofs

/-! ## Entries -/

section RunProofs

theorem namedF_eq (a : Array Token) (r : Nat) :
    namedF a r = named a.toList r "Register" "Server" := by
  unfold namedF named
  rw [Array.getElem?_toList, s_register, s_server]
  cases a[r]? with
  | none => rfl
  | some t =>
    simp only [Option.any_some, charsGo_eq, Nat.zero_add]
    rfl

theorem service_not_named {a : Array Token} {r : Nat} (hw : W a r wService = true) :
    namedF a r = false := by
  unfold W at hw
  unfold namedF
  cases hx : a[r]? with
  | none => rfl
  | some t =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq] at hw
    simp only [hw.2]
    decide

theorem exportedF_eq (a : Array Token) (i : Nat) : exportedF a i = exported a.toList i := by
  unfold exportedF exported
  rw [Array.getElem?_toList]
  cases a[i]? with
  | none => rfl
  | some t =>
    simp only [Option.any_some]
    cases t.text <;> rfl

theorem receiverF_eq (a : Array Token) (t : Nat) : receiverF a t = receiver a.toList t := by
  rw [Bool.eq_iff_iff]
  unfold receiverF receiver
  simp only [At_cons, At_nil, fit_word, fit_punct, fit_ident, Bool.and_true, s_func,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  match t with
  | 0 => simp
  | 1 => simp
  | 2 => simp; grind
  | 3 => simp; grind
  | s + 4 => simp; grind

theorem startsResultF_eq (a : Array Token) (i : Nat) :
    startsResultF a i = startsResult a.toList i := by
  simp only [startsResultF, startsResult, After_punct]

theorem isErrorF_eq (a : Array Token) (z : Nat) : isErrorF a z = isError a.toList z := by
  simp only [isErrorF, isError, After_word, After_ident, startsResultF_eq, s_error, s_chan, WB]
  cases decide (0 < z - 1) <;> simp

theorem failsLast_eq {x : Base} (h : x.Ok) (e : Nat) : x.failsLast e = failsLast x.a.toList e := by
  unfold Base.failsLast failsLast
  simp only [At_cons, At_nil, fit_word, fit_punct, Bool.and_true, s_error, ← h.close, After_punct,
    isErrorF_eq]
  cases x.close (e + 2) <;> rfl

theorem textAt_some {x : Base} {i : Nat} (hi : i < x.a.size) :
    textAt x.a.toList i = some (x.a[i].start, x.a[i].text) := by
  simp [textAt, Array.getElem?_eq_getElem hi]

theorem I_lt {a : Array Token} {i : Nat} (hi : I a i = true) : i < a.size := by
  cases hx : a[i]? with
  | none => simp [I, hx] at hi
  | some u => exact (Array.getElem?_eq_some_iff.1 hx).1

theorem method_eq {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) :
    (if x.a[i].kind == .ident then
      (flow (names (scopes x))).method i (x.a[i].start, x.a[i].text) else none) =
      methodAt x.a.toList i := by
  have hI : (x.a[i].kind == .ident) = I x.a i := by simp [I, Array.getElem?_eq_getElem hi]
  have hp : (flow (names (scopes x))).package = packageName x.a.toList := by
    simp only [packageName, At_cons, At_nil, fit_word, fit_ident, Bool.and_true, s_package, flow,
      textF_eq]
    rfl
  have hc : (decide (2 ≤ i) && P x.a (i - 1) ')' && P x.a (i + 1) '(' && exportedF x.a i &&
      receiverF x.a (i - 2) && I x.a i) = (decide (2 ≤ i) && receiver x.a.toList (i - 2) &&
        At x.a.toList i [.ident, .punct '('] && exported x.a.toList i) := by
    rw [← receiverF_eq, ← exportedF_eq, Bool.eq_iff_iff]
    simp only [At_cons, At_nil, fit_punct, fit_ident, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨⟨⟨h1, h5⟩, h6, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h5⟩, h6, h3⟩, h4⟩
      refine ⟨⟨⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩
      simp only [receiverF, Bool.and_eq_true] at h5
      have := h5.1.2
      rwa [show i - 2 + 1 = i - 1 by omega] at this
  have hm : methodAt x.a.toList i = if (decide (2 ≤ i) && receiver x.a.toList (i - 2) &&
        At x.a.toList i [.ident, .punct '('] && exported x.a.toList i) = true then
      (x.close (i + 2)).bind (fun e => if x.failsLast e then
        (packageName x.a.toList).bind fun p => (textAt x.a.toList (i - 2)).bind fun t =>
          (textAt x.a.toList i).map (.method p t) else none) else none := by
    unfold methodAt
    simp only [← h.close]
    generalize (decide (2 ≤ i) && receiver x.a.toList (i - 2) &&
        At x.a.toList i [.ident, .punct '('] && exported x.a.toList i) = c
    cases c with
    | false => simp
    | true =>
      cases x.close (i + 2) with
      | none => simp
      | some e => simp [failsLast_eq h]
  rw [hm, ← hc, hI]
  unfold Flow.method
  simp only [n_flow, s_names, b_scopes, hp, textF_eq, textAt_some hi]
  cases I x.a i with
  | false => simp
  | true =>
    simp only [ite_true, Bool.and_true]
    generalize (decide (2 ≤ i) && P x.a (i - 1) ')' && P x.a (i + 1) '(' && exportedF x.a i &&
      receiverF x.a (i - 2)) = c
    cases c with
    | false => rfl
    | true =>
      simp only [ite_true]
      cases x.close (i + 2) with
      | none => rfl
      | some e =>
        simp only [Option.bind_some]
        cases x.failsLast e with
        | false => rfl
        | true =>
          simp only [ite_true]
          cases packageName x.a.toList with
          | none => rfl
          | some p => cases textAt x.a.toList (i - 2) <;> rfl

theorem registers_eq {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) : registers x.a.toList i =
    (namedF x.a i && calledF x.a i && !(scopes x).declared i) := by
  rw [registers, namedF_eq, calledF_eq, declared_eq h hi]

theorem registration_called {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size)
    (hr : registers x.a.toList i = true) : registrationAt x.a.toList i =
      some ((flow (names (scopes x))).registration i (x.a[i].start, x.a[i].text)) := by
  have hc : calledF x.a i = true := by
    rw [registers_eq h hi] at hr
    simp only [Bool.and_eq_true] at hr
    exact hr.1.2
  unfold registrationAt Flow.registration
  simp only [hr, ite_true, n_flow, s_names, b_scopes, hc, After_punct, ofFunction_eq h,
    textAt_some hi, Option.map_some]
  cases hp : PB x.a i '.' with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases ofFunction x.a.toList i <;> rfl
  | true =>
    simp only [ite_true]
    have hq : (flow (names (scopes x))).qualified i = qualified x.a.toList i := by
      unfold Flow.qualified qualified
      simp only [n_flow, s_names, b_scopes, imported_eq h, At_cons, At_nil, fit_ident, fit_punct,
        Bool.and_true, After_punct]
      by_cases h2 : 2 ≤ i
      · have : P x.a (i - 2 + 1) '.' = true := by
          simp only [PB, Bool.and_eq_true] at hp
          rw [show i - 2 + 1 = i - 1 by omega]; exact hp.2
        rw [this, Bool.and_true]
      · simp [h2]
    rw [hq, textF_eq]
    cases hq' : qualified x.a.toList i with
    | false => rfl
    | true =>
      simp only [ite_true]
      have : i - 2 < x.a.size := by omega
      rw [textAt_some this]
      rfl

theorem handler_called {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size)
    (hr : registers x.a.toList i = true) : handlerAt x.a.toList i =
      some ((flow (names (scopes x))).handler i (x.a[i].start, x.a[i].text)) := by
  unfold handlerAt Flow.handler
  simp only [hr, ite_true, n_flow, s_names, b_scopes, After_punct, textF_eq, handles_eq h]
  cases ho : one x.a.toList (handles x.a.toList i) with
  | none => simp only [textAt_some hi, Option.map_some]
  | some t =>
    have ht : t < x.a.size := by simpa using (one_eq_some_iff.1 ho).1
    simp only [textAt_some hi, textAt_some ht, Option.map_some, Option.bind_some]

theorem entries_eq {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) (l : List Entry) :
    (flow (names (scopes x))).entries i l = entriesAt x.a.toList i ++ l := by
  have hm : (match methodAt x.a.toList i with
      | some e => e :: l
      | none => l) = (methodAt x.a.toList i).toList ++ l := by
    cases methodAt x.a.toList i <;> rfl
  unfold Flow.entries entriesAt
  simp only [n_flow, s_names, b_scopes, Array.getElem?_eq_getElem hi, method_eq h hi]
  have hreg := registers_eq h hi
  cases hn : namedF x.a i with
  | false =>
    have hr : registers x.a.toList i = false := by rw [hreg, hn]; rfl
    have hl : loose x.a.toList i = (flow (names (scopes x))).loose i := by
      unfold loose Flow.loose
      rw [← namedF_eq, hn, forwards_eq h hi]
      simp only [n_flow, s_names, b_scopes, At_cons, At_nil, fit_word, fit_punct, Bool.and_true,
        After_punct, s_service, Bool.false_and, Bool.false_or, Nat.add_assoc]
    simp only [registrationAt, handlerAt, hr, hl, Bool.false_eq_true, ite_false, textAt_some hi,
      Option.map_some]
    cases (flow (names (scopes x))).loose i <;> simp <;> exact hm
  | true =>
    have hs : W x.a i wService = false := by
      cases hw : W x.a i wService with
      | false => rfl
      | true => rw [service_not_named hw] at hn; cases hn
    have hl : loose x.a.toList i = (!calledF x.a i && !(scopes x).declared i) := by
      unfold loose
      rw [← namedF_eq, hn, ← calledF_eq, ← declared_eq h hi]
      simp only [At_cons, At_nil, fit_word, s_service, hs, Bool.false_and, Bool.or_false,
        Bool.true_and]
    simp only [ite_true]
    cases hd : (scopes x).declared i with
    | true =>
      have hr : registers x.a.toList i = false := by rw [hreg, hd]; simp
      simp [registrationAt, handlerAt, hr, hl, hd]
      exact hm
    | false =>
      cases hc : calledF x.a i with
      | true =>
        have hr : registers x.a.toList i = true := by rw [hreg, hd, hn, hc]; rfl
        rw [registration_called h hi hr, handler_called h hi hr]
        simp
        exact hm
      | false =>
        have hr : registers x.a.toList i = false := by rw [hreg, hc]; simp
        have hreg' : (flow (names (scopes x))).registration i (x.a[i].start, x.a[i].text) =
            .registrationGap (x.a[i].start, x.a[i].text) := by
          unfold Flow.registration
          simp only [n_flow, s_names, b_scopes, hc, Bool.false_eq_true, ite_false]
        rw [hreg']
        simp [registrationAt, handlerAt, hr, hl, hd, hc, textAt_some hi]
        exact hm

theorem go_eq {x : Base} (h : x.Ok) (i : Nat) (hi : i ≤ x.a.size) (l : List Entry) :
    (flow (names (scopes x))).go i l =
      (List.range i).flatMap (entriesAt x.a.toList) ++ l := by
  induction i generalizing l with
  | zero => simp [Flow.go]
  | succ i ih =>
    rw [Flow.go, ih (by omega), entries_eq h (by omega), List.range_succ, List.flatMap_append]
    simp

/-- The plugin's entries are the model's, in the order of their positions. -/
theorem entries_model (s : List Char) :
    entries s = (List.range (tokens s).length).flatMap (entriesAt (tokens s)) := by
  have := go_eq (base_ok s) (base (lexF s)).a.size (Nat.le_refl _) []
  rw [List.append_nil] at this
  refine this.trans ?_
  change (List.range (lexF s).size).flatMap (entriesAt (lexF s).toList) = _
  rw [lexF_eq, ← Array.length_toList, lexF_eq]

theorem fieldF_eq (name : String) (s : Stretch) : fieldF name s = field name s := by
  simp [fieldF, field, bytesGo_eq]

theorem observationF_eq (e : Entry) : observationF e = e.observation := by
  rcases e with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ | _ | _ <;>
    simp only [observationF, Entry.observation, fieldF_eq]

theorem mem_run {s : String} {o : Mitos.Observation} : o ∈ run s ↔ model.Holds s o := by
  unfold run
  simp only [entries_model, model, States, List.mem_map, List.mem_flatMap, List.mem_range,
    observationF_eq, eq_comm]

/-! ## Order -/

theorem before_same {ts : List Token} {i : Nat} {a b : Entry} (ha : textAt ts i = some a.site)
    (hb : textAt ts i = some b.site) (ht : a.typeName ≠ b.typeName) :
    Mitos.Before types (observationF a) (observationF b) := by
  intro p hp q hq
  rw [observationF_eq, site_observation] at hp hq
  cases hp; cases hq
  rw [ha] at hb
  refine ⟨by rw [Option.some.inj hb]; exact Nat.le_refl _, fun h => ?_⟩
  rw [observationF_eq, observationF_eq, observation_type, observation_type] at h
  exact absurd h ht

theorem before_later {s : List Char} {i j : Nat} (hij : i < j) {a b : Entry}
    (ha : textAt (tokens s) i = some a.site) (hb : textAt (tokens s) j = some b.site) :
    Mitos.Before types (observationF a) (observationF b) := by
  refine Mitos.Before.of_lt fun p hp q hq => ?_
  rw [observationF_eq, site_observation] at hp hq
  cases hp; cases hq
  obtain ⟨t, ht, ht'⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨u, hu, hu'⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  have := List.pairwise_iff_getElem.1 (tokens_sorted s) i j li lj hij
  rw [← ht', ← hu']
  exact this

theorem registration_type {ts : List Token} {i : Nat} {e : Entry}
    (h : registrationAt ts i = some e) :
    e.typeName = "grpc.registration" ∨ e.typeName = "grpc.registration-gap" := by
  obtain ⟨_, -, rfl | ⟨_, rfl, -⟩⟩ := registrationAt_parts h
  · exact .inr rfl
  · exact .inl rfl

theorem handler_type {ts : List Token} {i : Nat} {e : Entry} (h : handlerAt ts i = some e) :
    e.typeName = "grpc.handler" ∨ e.typeName = "grpc.handler-gap" := by
  obtain ⟨_, -, rfl | ⟨_, _, _, -, -, rfl, -⟩⟩ := handlerAt_parts h
  · exact .inr rfl
  · exact .inl rfl

theorem method_type {ts : List Token} {i : Nat} {e : Entry} (h : methodAt ts i = some e) :
    e.typeName = "go.method" := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := methodAt_parts h
  rfl

theorem entriesAt_order (ts : List Token) (i : Nat) :
    (entriesAt ts i).Pairwise fun a b => a.typeName ≠ b.typeName := by
  unfold entriesAt
  simp only [List.pairwise_append, List.mem_append, Option.mem_toList]
  have one : ∀ o : Option Entry, o.toList.Pairwise fun a b => a.typeName ≠ b.typeName := by
    intro o; cases o <;> simp
  refine ⟨⟨one _, one _, fun a ha b hb => ?_⟩, one _, fun a ha b hb => ?_⟩
  · rcases registration_type ha with e | e <;> rcases handler_type hb with f | f <;>
      rw [e, f] <;> decide
  · rw [method_type hb]
    rcases ha with ha | ha
    · rcases registration_type ha with e | e <;> rw [e] <;> decide
    · rcases handler_type ha with e | e <;> rw [e] <;> decide

theorem run_order (s : String) : (run s).Pairwise (Mitos.Before model.types) := by
  unfold run
  rw [entries_model, List.pairwise_map, List.pairwise_flatMap]
  constructor
  · intro i _
    exact (entriesAt_order _ i).imp_of_mem fun ha hb hab =>
      before_same (entriesAt_site ha) (entriesAt_site hb) hab
  · exact List.pairwise_lt_range.imp fun hij a ha b hb =>
      before_later hij (entriesAt_site ha) (entriesAt_site hb)

end RunProofs

public section

def extractor : Mitos.Extractor where
  run := run

theorem anchored : Mitos.Anchored Models.GoGrpcServer.model extractor := by
  refine fun s => ⟨fun o ho => ?_, run_order s⟩
  obtain ⟨e, he, rfl⟩ := mem_run.1 ho
  exact ⟨conforms e, states_read he⟩

theorem sound : Mitos.SoundWrt Models.GoGrpcServer.model extractor :=
  fun _ _ h => mem_run.1 h

theorem complete : Mitos.CompleteWrt Models.GoGrpcServer.model extractor :=
  fun _ _ h => mem_run.2 h

end

end GoGrpcServer
