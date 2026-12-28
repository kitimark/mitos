module

public import Init.Data.String.Basic
public import Init.Data.Nat.ToString

@[expose] public section

/-! The JSON texts that Mitos reads and writes (RFC 8259), and what a writer and a reader of them must
do. `Denotes` gives a text its meaning and calls neither of them, so a mistake that both share still
fails a statement. `Limits` are arguments, so every statement holds for whatever numbers are picked. -/

namespace Mitos.JsonText

/-- The supported JSON values. Names stay in a list, decoded and in order, so a repeated name is
visible. There is no null, sign, fraction or exponent. -/
inductive Value where
  | bool (b : Bool)
  | num (n : Nat)
  | str (s : String)
  | arr (xs : List Value)
  | obj (ms : List (String × Value))
  deriving Repr, Inhabited

structure Limits where
  depth : Nat
  nat   : Nat

/-- `d` more levels of arrays and objects may open. -/
inductive FitsAt (maxNat : Nat) : Nat → Value → Prop where
  | bool {d b} : FitsAt maxNat d (.bool b)
  | num {d n} : n ≤ maxNat → FitsAt maxNat d (.num n)
  | str {d s} : FitsAt maxNat d (.str s)
  | arr {d xs} : (∀ x ∈ xs, FitsAt maxNat d x) → FitsAt maxNat (d + 1) (.arr xs)
  | obj {d ms} : (ms.map Prod.fst).Nodup → (∀ m ∈ ms, FitsAt maxNat d m.2) →
      FitsAt maxNat (d + 1) (.obj ms)

def Value.Fits (lim : Limits) (v : Value) : Prop := FitsAt lim.nat lim.depth v

mutual

instance FitsAt.decide (m : Nat) : (d : Nat) → (v : Value) → Decidable (FitsAt m d v)
  | _, .bool _ => .isTrue .bool
  | _, .num n => decidable_of_iff (n ≤ m) ⟨.num, fun h => by cases h; assumption⟩
  | _, .str _ => .isTrue .str
  | 0, .arr _ | 0, .obj _ => .isFalse nofun
  | d + 1, .arr xs =>
    have := FitsAt.decideItems m d xs
    decidable_of_iff (∀ x ∈ xs, FitsAt m d x) ⟨.arr, fun h => by cases h; assumption⟩
  | d + 1, .obj ms =>
    have := FitsAt.decideMembers m d ms
    decidable_of_iff ((ms.map Prod.fst).Nodup ∧ ∀ p ∈ ms, FitsAt m d p.2)
      ⟨fun h => .obj h.1 h.2, fun h => by cases h; constructor <;> assumption⟩

def FitsAt.decideItems (m d : Nat) : (xs : List Value) → Decidable (∀ x ∈ xs, FitsAt m d x)
  | [] => .isTrue nofun
  | x :: xs =>
    have := FitsAt.decide m d x
    have := FitsAt.decideItems m d xs
    decidable_of_iff (FitsAt m d x ∧ ∀ y ∈ xs, FitsAt m d y) List.forall_mem_cons.symm

def FitsAt.decideMembers (m d : Nat) :
    (ms : List (String × Value)) → Decidable (∀ p ∈ ms, FitsAt m d p.2)
  | [] => .isTrue nofun
  | p :: ms =>
    have := FitsAt.decide m d p.2
    have := FitsAt.decideMembers m d ms
    decidable_of_iff (FitsAt m d p.2 ∧ ∀ q ∈ ms, FitsAt m d q.2)
      (List.forall_mem_cons (p := fun q : String × Value => FitsAt m d q.2)).symm

end

/-- For proofs and small values: it compares the names of an object pairwise. -/
instance (lim : Limits) (v : Value) : Decidable (v.Fits lim) := FitsAt.decide lim.nat lim.depth v

/-! ## The supported part of RFC 8259's grammar, as a relation between a value and its texts -/

/-- `ws`, section 2. -/
def Ws (t : List Char) : Prop := ∀ c ∈ t, c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

/-- `int`, section 6: one or more digits, with no leading zero. -/
def IntText (n : Nat) (t : List Char) : Prop :=
  t ≠ [] ∧ (∀ c ∈ t, c.isDigit) ∧ (t.head? = some '0' → t = ['0']) ∧ Nat.ofDigitChars 10 t 0 = n

/-- `HEXDIG` in either case. -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- `4HEXDIG`. -/
inductive Hex4 : Nat → List Char → Prop where
  | mk {a b c d w x y z} : hexVal a = some w → hexVal b = some x → hexVal c = some y →
      hexVal d = some z → Hex4 (w * 4096 + x * 256 + y * 16 + z) [a, b, c, d]

/-- `char`, section 7: every spelling of one character inside a string. -/
inductive CharText : Char → List Char → Prop where
  | raw {c} : 0x20 ≤ c.toNat → c ≠ '"' → c ≠ '\\' → CharText c [c]
  | quote : CharText '"' ['\\', '"']
  | backslash : CharText '\\' ['\\', '\\']
  | slash : CharText '/' ['\\', '/']
  | backspace : CharText '\x08' ['\\', 'b']
  | formFeed : CharText '\x0c' ['\\', 'f']
  | lineFeed : CharText '\n' ['\\', 'n']
  | carriageReturn : CharText '\r' ['\\', 'r']
  | tab : CharText '\t' ['\\', 't']
  | hex {c t} : Hex4 c.toNat t → CharText c ('\\' :: 'u' :: t)
  /-- A surrogate pair. A lone surrogate spells no `Char`, so no constructor takes it. -/
  | pair {c hi lo s t} : Hex4 hi s → Hex4 lo t → 0xD800 ≤ hi → hi < 0xDC00 → 0xDC00 ≤ lo →
      lo < 0xE000 → c.toNat = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) →
      CharText c ('\\' :: 'u' :: s ++ '\\' :: 'u' :: t)

inductive CharsText : List Char → List Char → Prop where
  | nil : CharsText [] []
  | cons {c cs s t} : CharText c s → CharsText cs t → CharsText (c :: cs) (s ++ t)

/-- `string`. -/
inductive StrText : String → List Char → Prop where
  | mk {s t} : CharsText s.toList t → StrText s ('"' :: t ++ ['"'])

mutual

/-- `value`, sections 3 to 7, with no white space around it. -/
inductive Text : Value → List Char → Prop where
  | true : Text (.bool true) ['t', 'r', 'u', 'e']
  | false : Text (.bool false) ['f', 'a', 'l', 's', 'e']
  | num {n t} : IntText n t → Text (.num n) t
  | str {s t} : StrText s t → Text (.str s) t
  | arrNil {w} : Ws w → Text (.arr []) ('[' :: w ++ [']'])
  | arr {xs t} : Items xs t → Text (.arr xs) ('[' :: t ++ [']'])
  | objNil {w} : Ws w → Text (.obj []) ('{' :: w ++ ['}'])
  | obj {ms t} : Members ms t → Text (.obj ms) ('{' :: t ++ ['}'])

/-- `value *( value-separator value )`. -/
inductive Items : List Value → List Char → Prop where
  | one {x a t b} : Ws a → Text x t → Ws b → Items [x] (a ++ t ++ b)
  | cons {x xs a t b u} : Ws a → Text x t → Ws b → Items xs u →
      Items (x :: xs) (a ++ t ++ b ++ ',' :: u)

/-- `member *( value-separator member )`. -/
inductive Members : List (String × Value) → List Char → Prop where
  | one {k x a s b c t d} : Ws a → StrText k s → Ws b → Ws c → Text x t → Ws d →
      Members [(k, x)] (a ++ s ++ b ++ ':' :: c ++ t ++ d)
  | cons {k x ms a s b c t d u} : Ws a → StrText k s → Ws b → Ws c → Text x t → Ws d →
      Members ms u → Members ((k, x) :: ms) (a ++ s ++ b ++ ':' :: c ++ t ++ d ++ ',' :: u)

end

/-- `JSON-text`, sections 2 and 8.1: the bytes are the UTF-8 of a text of the value. -/
def Denotes (v : Value) (b : ByteArray) : Prop :=
  ∃ a t c, Ws a ∧ Text v t ∧ Ws c ∧ b = (a ++ t ++ c).utf8Encode

/-! ## The one encoding that Mitos writes -/

/-- The last hexadecimal digit of a number, in lower case. -/
def hexDigit (n : Nat) : Char :=
  if n % 16 < 10 then Char.ofNat (48 + n % 16) else Char.ofNat (87 + n % 16)

/-- A control character: C0, which the RFC makes a writer escape, and DEL and C1, which some
terminals obey. -/
def isControl (c : Char) : Bool := c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat < 0xa0)

def escape (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r'] else if c = '\t' then ['\\', 't']
  else if isControl c then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit c.toNat]
  else [c]

def quoted (s : String) : List Char := '"' :: s.toList.flatMap escape ++ ['"']

mutual

def canonical : Value → List Char
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => Nat.toDigits 10 n
  | .str s => quoted s
  | .arr xs => '[' :: canonicalItems xs ++ [']']
  | .obj ms => '{' :: canonicalMembers ms ++ ['}']

def canonicalItems : List Value → List Char
  | [] => []
  | [x] => canonical x
  | x :: y :: xs => canonical x ++ ',' :: canonicalItems (y :: xs)

def canonicalMembers : List (String × Value) → List Char
  | [] => []
  | [(k, x)] => quoted k ++ ':' :: canonical x
  | (k, x) :: m :: ms => quoted k ++ ':' :: canonical x ++ ',' :: canonicalMembers (m :: ms)

end

/-- Every byte of the document, with its final newline. -/
def encoding (v : Value) : ByteArray := (String.ofList (canonical v ++ ['\n'])).toUTF8

/-! ## Statements -/

abbrev Writer := Limits → Value → Option ByteArray
abbrev Reader := Limits → ByteArray → Option Value

/-- The writer writes exactly the values that fit, each in the one encoding. -/
def WriteExact (w : Writer) : Prop :=
  ∀ lim v b, w lim v = some b ↔ v.Fits lim ∧ b = encoding v

/-- Whatever it writes is a JSON text of that value. -/
def WriteValid (w : Writer) : Prop := ∀ lim v b, w lim v = some b → Denotes v b

/-- The reader reads exactly the JSON texts of the values that fit. -/
def ReadExact (r : Reader) : Prop :=
  ∀ lim v b, r lim b = some v ↔ Denotes v b ∧ v.Fits lim

/-- A text of a value that does not fit is refused, not read as another value. -/
def ReadRefuses (r : Reader) : Prop :=
  ∀ lim v b, Denotes v b → ¬ v.Fits lim → r lim b = none

/-- The byte round trip. -/
def RoundTrip (w : Writer) (r : Reader) : Prop :=
  ∀ lim v b, w lim v = some b → r lim b = some v

end Mitos.JsonText
