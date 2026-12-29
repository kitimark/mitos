module

public import Mitos.Ledger
public import Lean.Data.Json.FromToJson.Basic
import Std.Data.TreeMap.Raw.Lemmas
import all Lean.Data.Json.Basic

@[expose] public section

/-!
# The lines of a reader

One type for each line of `cli/readers/README.md`, how it is written and how it is read. Only a call is not here: it goes to an
extension as it is.
-/

namespace Mitos
open Lean (Json)

/-- The lines of a declaration, in the text with the hash `of`. -/
structure Text where
  file : String
  first : Nat
  last : Nat
  of : String

/-- Who is in a group. A name has to pass each of these that is there. -/
structure Members where
  under : Option (List String) := none
  files : Option (List String) := none
  words : Option (List String) := none
  registered : Bool := false
  loosely : Bool := false
  of : Option String := none

inductive Line where
  | link (unit rel src dst at_ : String)
  | hole (unit rel why : String) (src dst : Region)
  | name (unit rel name : String) (home : Option String) (registered : Bool) (text : Option Text)
  | read (unit rel : String) (reader : Option String)
  | lostCall (to why : String)
  | group (group : String) (who : Members)

namespace Line

def strs (xs : List String) : Json := .arr (xs.map Json.str).toArray
def opt {α : Type} (k : String) (f : α → Json) (x : Option α) : List (String × Json) := x.toList.map fun a => (k, f a)
def flag (k : String) (b : Bool) : List (String × Json) := if b then [(k, .bool true)] else []
def side (one among : String) : Region → List (String × Json)
  | .any => [] | .name n => [(one, .str n)] | .group g => [(among, .str g)]

def fields : Line → List (String × Json)
  | link unit rel src dst at_ => [("unit", .str unit), ("rel", .str rel), ("from", .str src), ("to", .str dst), ("at", .str at_)]
  | hole unit rel why src dst => [("unit", .str unit), ("rel", .str rel), ("hole", .str why)] ++ side "from" "from-among" src ++ side "to" "among" dst
  | name unit rel n home registered text => [("unit", .str unit), ("rel", .str rel), ("name", .str n)] ++ opt "in" .str home ++ flag "registered" registered ++
      match text with
      | none => []
      | some t => [("file", .str t.file), ("first", .num t.first), ("last", .num t.last), ("of", .str t.of)]
  | read unit rel reader => [("unit", .str unit), ("rel", .str rel), ("read", .bool true)] ++ opt "reader" .str reader
  | lostCall to why => [("call", .bool true), ("to", .str to), ("hole", .str why)]
  | group g who => [("group", .str g)] ++ opt "under" strs who.under ++ opt "in" strs who.files ++ opt "words" strs who.words ++
      flag "registered" who.registered ++ flag "loosely" who.loosely ++ opt "of" .str who.of

def toJson (l : Line) : Json := .mkObj l.fields

/-! ### Reading -/

def text? (j : Json) (k : String) : Option String := match j.getObjVal? k with | .ok (.str s) => some s | _ => none
def isOn (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok (.bool b) => b | _ => false
def nat? (j : Json) (k : String) : Option Nat := match j.getObjVal? k with | .ok (.num ⟨.ofNat n, 0⟩) => some n | _ => none
def texts (k : String) : List Json → Except String (List String)
  | [] => .ok []
  | .str s :: js => (s :: ·) <$> texts k js
  | _ :: _ => .error s!"not each of `{k}` is a text"
def list? (j : Json) (k : String) : Except String (Option (List String)) :=
  match j.getObjVal? k with
  | .ok (.arr a) => some <$> texts k a.toList
  | .ok _ => .error s!"`{k}` is no list"
  | .error _ => .ok none

def region (j : Json) (one among : String) : Region :=
  match text? j one, text? j among with
  | some n, _ => .name n | _, some g => .group g | _, _ => .any

def ofJson (j : Json) : Except String Line := do
  if isOn j "call" then
    let some why := text? j "hole" | throw "this call is for an extension"
    let some to := text? j "to" | throw "a call that can be missing has no `to`"
    return lostCall to why
  if let some g := text? j "group" then
    return group g { under := ← list? j "under", files := ← list? j "in", words := ← list? j "words"
                     registered := isOn j "registered", loosely := isOn j "loosely", of := text? j "of" }
  let some unit := text? j "unit" | throw "a line has no unit"
  let some rel := text? j "rel" | throw "a line has no relation"
  if let some n := text? j "name" then
    let text := match text? j "file", text? j "of", nat? j "first", nat? j "last" with
      | some file, some of, some first, some last => some ⟨file, first, last, of⟩
      | _, _, _, _ => none
    return name unit rel n (text? j "in") (isOn j "registered") text
  if let some why := text? j "hole" then return hole unit rel why (region j "from" "from-among") (region j "to" "among")
  if isOn j "read" then return read unit rel (text? j "reader")
  match text? j "from", text? j "to" with
  | some a, some b => return link unit rel a b ((text? j "at").getD "")
  | _, _ => throw "a link has no end"

/-! ### What is written is what is read -/

theorem getObjVal?_mkObj {l : List (String × Json)} (h : (l.map (·.1)).Nodup) (k : String) :
    (Json.mkObj l).getObjVal? k = match l.lookup k with | some v => .ok v | none => .error s!"property not found: {k}" := by
  have e : (Std.TreeMap.Raw.ofList l).get? k = l.lookup k := by
    cases hl : l.lookup k with
    | none =>
      refine Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.2 fun hc => ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
      have := List.lookup_eq_none_iff.1 hl x hx; simp at this
    | some v =>
      refine Std.TreeMap.Raw.getElem?_ofList_of_mem (k := k) Std.ReflCmp.compare_self ?_ ?_
      · exact (List.pairwise_map.1 h).imp fun h => by simpa using h
      · obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 hl; simp
  unfold Json.mkObj Json.getObjVal?
  simp only [e]
  cases l.lookup k <;> rfl

theorem texts_strs (k : String) (xs : List String) : texts k (xs.map Json.str) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [texts, ih]; rfl

/-- **What is written is what is read**, for each line that is not a call for an extension. -/
theorem ofJson_toJson (l : Line) : ofJson l.toJson = .ok l := by
  have nat (n : Nat) : (n : Lean.JsonNumber) = ⟨.ofNat n, 0⟩ := rfl
  cases l with
  | link => simp [toJson, ofJson, isOn, text?, getObjVal?_mkObj, fields, List.lookup]; rfl
  | hole _ _ _ src dst => cases src <;> cases dst <;> simp [toJson, ofJson, isOn, text?, getObjVal?_mkObj, fields, side, region, List.lookup] <;> rfl
  | read _ _ who => cases who <;> simp [toJson, ofJson, isOn, text?, getObjVal?_mkObj, fields, opt, List.lookup] <;> rfl
  | lostCall => simp [toJson, ofJson, isOn, text?, getObjVal?_mkObj, fields, List.lookup]; rfl
  | name _ _ _ home registered text =>
    cases home <;> cases registered <;> cases text <;>
      simp [toJson, ofJson, isOn, text?, nat?, nat, getObjVal?_mkObj, fields, opt, flag, List.lookup] <;> rfl
  | group _ who =>
    obtain ⟨under, files, words, registered, loosely, of⟩ := who
    cases under <;> cases files <;> cases words <;> cases registered <;> cases loosely <;> cases of <;>
      simp [toJson, ofJson, isOn, text?, list?, strs, texts_strs, getObjVal?_mkObj, fields, opt, flag, List.lookup] <;> rfl

/-- info: 'Mitos.Line.ofJson_toJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofJson_toJson

end Line
end Mitos
