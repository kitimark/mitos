module

public import Mitos.Core.Spec.JsonText
public import Std.Data.HashSet.Lemmas

@[expose] public section

/-! The writer and the reader of `Mitos.Core.Spec.JsonText`. The nested recursion uses local `where`
functions, because the mutant tool does not edit a file with a `mutual` block.

The depth in `Limits` also bounds the stack: both recurse once for each open array or object, so the
caller picks a modest depth. -/

namespace Mitos.Impl.JsonText

open Mitos.JsonText

/-- Whether the values differ from each other and from those seen. Lean's string hash has no key, so
values chosen to collide make this quadratic. Names of a JSON object come from the schema, never from
scanned text. -/
def distinct {α : Type} [BEq α] [Hashable α] (seen : Std.HashSet α) : List α → Bool
  | [] => true
  | k :: ks => !seen.contains k && distinct (seen.insert k) ks

def fits (maxNat : Nat) : Nat → Value → Bool
  | _, .bool _ => true
  | _, .num n => decide (n ≤ maxNat)
  | _, .str _ => true
  | 0, .arr _ => false
  | 0, .obj _ => false
  | d + 1, .arr xs => items maxNat d xs
  | d + 1, .obj ms => distinct ∅ (ms.map Prod.fst) && members maxNat d ms
where
  items (maxNat d : Nat) : List Value → Bool
    | [] => true
    | x :: xs => fits maxNat d x && items maxNat d xs
  members (maxNat d : Nat) : List (String × Value) → Bool
    | [] => true
    | (_, x) :: ms => fits maxNat d x && members maxNat d ms

/-! ## Writer: one growing string -/

def putChar (acc : String) (c : Char) : String :=
  if c = '"' then acc ++ "\\\"" else if c = '\\' then acc ++ "\\\\"
  else if c = '\n' then acc ++ "\\n" else if c = '\r' then acc ++ "\\r"
  else if c = '\t' then acc ++ "\\t"
  else if isControl c then ((acc ++ "\\u00").push (hexDigit (c.toNat / 16))).push (hexDigit c.toNat)
  else acc.push c

def putString (acc : String) (s : String) : String := (s.foldl putChar (acc.push '"')).push '"'

def put (acc : String) : Value → String
  | .bool true => acc ++ "true"
  | .bool false => acc ++ "false"
  | .num n => acc ++ n.repr
  | .str s => putString acc s
  | .arr xs => (items (acc.push '[') xs).push ']'
  | .obj ms => (members (acc.push '{') ms).push '}'
where
  items (acc : String) : List Value → String
    | [] => acc
    | [x] => put acc x
    | x :: y :: xs => items ((put acc x).push ',') (y :: xs)
  members (acc : String) : List (String × Value) → String
    | [] => acc
    | [(k, x)] => put ((putString acc k).push ':') x
    | (k, x) :: m :: ms => members ((put ((putString acc k).push ':') x).push ',') (m :: ms)

def write : Writer := fun lim v =>
  if fits lim.nat lim.depth v then some ((put "" v).push '\n').toUTF8 else none

/-! ## Reader -/

def isWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r'

def skipWs (cs : List Char) : List Char := cs.dropWhile isWs

/-- The number that the digits spell, or nothing once it passes `max`. It stops there, so a number of
very many digits is refused without being converted. -/
def natUpTo (max : Nat) : Nat → List Char → Option Nat
  | acc, [] => if acc ≤ max then some acc else none
  | acc, c :: cs => if acc ≤ max then natUpTo max (10 * acc + (c.toNat - '0'.toNat)) cs else none

def readInt (max : Nat) (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.takeWhile Char.isDigit
  if ds = [] || (ds.head? = some '0' && ds ≠ ['0']) then none
  else (natUpTo max 0 ds).map (·, cs.dropWhile Char.isDigit)

def hex4 (a b c d : Char) : Option Nat := do
  return (← hexVal a) * 4096 + (← hexVal b) * 256 + (← hexVal c) * 16 + (← hexVal d)

def shortEscape : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some '\x08'
  | 'f' => some '\x0c'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

def scalar? (n : Nat) : Option Char :=
  if n < 0xD800 ∨ 0xDFFF < n ∧ n < 0x110000 then some (Char.ofNat n) else none

/-- One character of a string, and what follows it. -/
def readChar : List Char → Option (Char × List Char)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    match hex4 a b c d with
    | none => none
    | some hi =>
      if 0xD800 ≤ hi ∧ hi < 0xDC00 then
        match rest with
        | '\\' :: 'u' :: e :: f :: g :: h :: rest =>
          match hex4 e f g h with
          | some lo =>
            if 0xDC00 ≤ lo ∧ lo < 0xE000 then
              (scalar? (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))).map (·, rest)
            else none
          | none => none
        | _ => none
      else (scalar? hi).map (·, rest)
  | '\\' :: e :: rest => (shortEscape e).map (·, rest)
  | '\\' :: [] => none
  | c :: rest => if c = '"' ∨ c.toNat < 0x20 then none else some (c, rest)
  | [] => none

/-- The rest of a string after its opening quote. -/
def readChars : Nat → String → List Char → Option (String × List Char)
  | 0, _, _ => none
  | n + 1, acc, cs =>
    match cs with
    | '"' :: rest => some (acc, rest)
    | cs =>
      match readChar cs with
      | some (c, rest) => readChars n (acc.push c) rest
      | none => none

def readValue (max : Nat) : Nat → Nat → List Char → Option (Value × List Char)
  | 0, _, _ => none
  | n + 1, d, cs =>
    match cs with
    | '"' :: rest => (readChars n "" rest).map fun (s, r) => (.str s, r)
    | '[' :: rest =>
      match d with
      | 0 => none
      | d + 1 =>
        match skipWs rest with
        | ']' :: r => some (.arr [], r)
        | _ => (items max n d [] rest).map fun (xs, r) => (.arr xs, r)
    | '{' :: rest =>
      match d with
      | 0 => none
      | d + 1 =>
        match skipWs rest with
        | '}' :: r => some (.obj [], r)
        | _ => (members max n d [] rest).map fun (ms, r) => (.obj ms, r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | cs => (readInt max cs).map fun (k, r) => (.num k, r)
where
  items (max : Nat) : Nat → Nat → List Value → List Char → Option (List Value × List Char)
    | 0, _, _, _ => none
    | n + 1, d, acc, cs =>
      match readValue max n d (skipWs cs) with
      | none => none
      | some (x, r) =>
        match skipWs r with
        | ',' :: r => items max n d (x :: acc) r
        | ']' :: r => some ((x :: acc).reverse, r)
        | _ => none
  members (max : Nat) : Nat → Nat → List (String × Value) → List Char →
      Option (List (String × Value) × List Char)
    | 0, _, _, _ => none
    | n + 1, d, acc, cs =>
      match skipWs cs with
      | '"' :: r =>
        match readChars n "" r with
        | none => none
        | some (k, r) =>
          match skipWs r with
          | ':' :: r =>
            match readValue max n d (skipWs r) with
            | none => none
            | some (x, r) =>
              match skipWs r with
              | ',' :: r => members max n d ((k, x) :: acc) r
              | '}' :: r => some (((k, x) :: acc).reverse, r)
              | _ => none
          | _ => none
      | _ => none

/-- Any supported JSON text within the limits, before the check of names. -/
def parse (max d : Nat) (cs : List Char) : Option Value :=
  match readValue max (cs.length + 1) d (skipWs cs) with
  | some (v, r) => if skipWs r = [] then some v else none
  | none => none

def read : Reader := fun lim b =>
  match String.fromUTF8? b with
  | none => none
  | some s =>
    match parse lim.nat lim.depth s.toList with
    | some v => if fits lim.nat lim.depth v then some v else none
    | none => none

end Mitos.Impl.JsonText
