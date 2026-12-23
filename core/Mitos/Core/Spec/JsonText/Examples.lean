module

public import Mitos.Core.Spec.JsonText.Obligation

@[expose] public section

/-! What follows from the statements of `Mitos.Core.Spec.JsonText`, and texts read and written by hand.
A wrong meaning in `Denotes` would pass every proof, and could pass every valid or invalid label. So the
literals, escapes and digits are checked here against code points and values, with texts and values that
must be refused beside those that are accepted. -/

namespace Mitos.JsonText

/-! ## What follows from the statements for any reader and writer -/

/-- `Correct` is the five statements that the Challenge listed one by one before it was one theorem. -/
theorem correct_iff {w r} : Correct ⟨w, r⟩ ↔
    WriteExact w ∧ WriteValid w ∧ ReadExact r ∧ ReadRefuses r ∧ RoundTrip w r :=
  ⟨fun h => ⟨h .write_exact, h .write_valid, h .read_exact, h .read_refuses, h .round_trip⟩,
    fun ⟨a, b, c, d, e⟩ o => by cases o <;> assumption⟩

theorem roundTrip_of {w r} (hw : WriteExact w) (hv : WriteValid w) (hr : ReadExact r) :
    RoundTrip w r := fun lim v b h => (hr lim v b).2 ⟨hv lim v b h, ((hw lim v b).1 h).1⟩

theorem Denotes.isValidUTF8 {v b} (h : Denotes v b) : b.IsValidUTF8 := by
  obtain ⟨a, t, c, -, -, -, rfl⟩ := h
  exact ByteArray.isValidUTF8_utf8Encode

/-- Invalid UTF-8 is refused. -/
theorem ReadExact.refuses_invalidUTF8 {r} (h : ReadExact r) {lim b} (hb : ¬ b.IsValidUTF8) :
    r lim b = none := by
  cases hv : r lim b with
  | none => rfl
  | some v => exact absurd (((h lim v b).1 hv).1.isValidUTF8) hb

theorem FitsAt.names_nodup {m d ms} (h : FitsAt m d (.obj ms)) : (ms.map Prod.fst).Nodup := by
  generalize hv : Value.obj ms = v at h
  cases h <;> cases hv
  assumption

/-- An object that is read has no repeated name, whatever spelling each had. This is the outermost object.
`FitsAt` asks the same of every object inside it. -/
theorem ReadExact.names_nodup {r} (h : ReadExact r) {lim b ms} (hv : r lim b = some (.obj ms)) :
    (ms.map Prod.fst).Nodup  :=
  FitsAt.names_nodup ((h lim _ b).1 hv).2

/-- An outermost object with two names that decode to one string is refused. -/
theorem ReadRefuses.duplicate {r} (h : ReadRefuses r) {lim b ms} (hb : Denotes (.obj ms) b)
    (hd : ¬ (ms.map Prod.fst).Nodup) : r lim b = none :=
  h lim _ b hb fun hf => hd (FitsAt.names_nodup hf)

/-- What is written reads back, for every value that fits. -/
theorem RoundTrip.of_fits {w r} (h : RoundTrip w r) (hw : WriteExact w) {lim v} (hv : v.Fits lim) :
    ∃ b, w lim v = some b ∧ r lim b = some v :=
  have hb := (hw lim v _).2 ⟨hv, rfl⟩
  ⟨_, hb, h lim v _ hb⟩

/-! ## A writer and a reader that share a mistake

`swap` is any relabelling of values that undoes itself. The pair that applies it on both sides passes
the round trip. `WriteValid` refuses its writer once it writes a value that the relabelling changes, when
both values fit and some reader is exact. -/

theorem shared_roundTrip {w : Writer} {r : Reader} (h : RoundTrip w r) (swap : Value → Value)
    (hs : ∀ v, swap (swap v) = v) :
    RoundTrip (fun lim v => w lim (swap v)) (fun lim b => (r lim b).map swap) := by
  intro lim v b hb
  simp [h lim _ b hb, hs]

theorem shared_not_valid {w : Writer} {r : Reader} (hw : WriteValid w) (hr : ReadExact r)
    (swap : Value → Value) {lim v b} (hb : w lim (swap v) = some b) (hf : (swap v).Fits lim)
    (hv : v.Fits lim) (hne : swap v ≠ v) : ¬ WriteValid (fun lim v => w lim (swap v)) := by
  intro h
  have h1 := (hr lim _ b).2 ⟨h lim v b hb, hv⟩
  have h2 := (hr lim _ b).2 ⟨hw lim _ b hb, hf⟩
  simp_all

/-! ## Functions that do nothing

Each meets some statement by never answering. `WriteExact` and `ReadExact` refuse them. -/

theorem silent_writer : WriteValid (fun _ _ => none) ∧ ¬ WriteExact (fun _ _ => none) :=
  ⟨nofun, fun h => nomatch (h ⟨0, 0⟩ (.bool true) _).2 ⟨.bool, rfl⟩⟩

theorem silent_reader : ReadRefuses (fun _ _ => none) ∧ ¬ ReadExact (fun _ _ => none) :=
  ⟨fun _ _ _ _ _ => rfl, fun h => nomatch (h ⟨0, 0⟩ (.bool true) _).2
    ⟨⟨[], _, [], by simp [Ws], .true, by simp [Ws], rfl⟩, .bool⟩⟩

/-! ## Functions that ignore the limits

Each answers for every value that fits some limits, whatever limits it was given. It may still refuse
repeated names. -/

theorem boundless_writer {w : Writer} (h : ∀ lim lim' v, v.Fits lim' → ∃ b, w lim v = some b) :
    ¬ WriteExact w := by
  intro hw
  obtain ⟨b, hb⟩ := h ⟨0, 0⟩ ⟨0, 1⟩ (.num 1) (by decide)
  exact absurd ((hw _ _ b).1 hb).1 (by decide)

theorem boundless_reader {r : Reader}
    (h : ∀ lim lim' v b, v.Fits lim' → Denotes v b → r lim b = some v) :
    ¬ ReadExact r ∧ ¬ ReadRefuses r := by
  have hb : Denotes (.arr []) (['[', ']'] : List Char).utf8Encode :=
    ⟨[], _, [], by simp [Ws], .arrNil (w := []) (by simp [Ws]), by simp [Ws], rfl⟩
  have hf : ¬ (Value.arr []).Fits ⟨0, 0⟩ := by decide
  have hx := h ⟨0, 0⟩ ⟨1, 0⟩ _ _ (by decide) hb
  exact ⟨fun hr => hf ((hr _ _ _).1 hx).2, fun hr => nomatch hx.symm.trans (hr _ _ _ hb hf)⟩

/-! ## Values by hand: depth, numbers and names at the limit and past it -/

example : (Value.bool false).Fits ⟨0, 0⟩ ∧ (Value.bool true).Fits ⟨0, 0⟩ := by decide
example : (Value.num 5).Fits ⟨0, 5⟩ ∧ ¬ (Value.num 6).Fits ⟨0, 5⟩ := by decide
example : (Value.arr [.arr []]).Fits ⟨2, 0⟩ ∧ ¬ (Value.arr [.arr []]).Fits ⟨1, 0⟩ := by decide
example : (Value.obj [("a", .obj [])]).Fits ⟨2, 0⟩ ∧ ¬ (Value.obj [("a", .obj [])]).Fits ⟨1, 0⟩ := by
  decide
/-- A repeated name inside another value. -/
example : ¬ (Value.arr [.obj [("a", .num 1), ("b", .num 1), ("a", .num 2)]]).Fits ⟨9, 9⟩ := by
  decide

/-! ## Texts by hand -/

example : Ws " \t\n\r".toList ∧ ¬ Ws ['\x0b'] ∧ ¬ Ws ['\x0c'] ∧ ¬ Ws ['\u00a0'] := by simp [Ws]

example : IntText 120 "120".toList := by simp [IntText, Nat.ofDigitChars_cons]
example : IntText 0 ['0'] := by simp [IntText, Nat.ofDigitChars_cons]
example (n : Nat) : ¬ IntText n "01".toList ∧ ¬ IntText n "00".toList ∧ ¬ IntText n [] ∧
    ¬ IntText n "-1".toList ∧ ¬ IntText n "1.0".toList ∧ ¬ IntText n "1e2".toList := by simp [IntText]

/-- The last raw C0 control character is refused, and the code point after it is not. -/
example (c : Char) : ¬ CharText c [.ofNat 0x1f] := by rintro ⟨⟩; contradiction
example : CharText ' ' [' '] := .raw (by decide) (by decide) (by decide)
/-- No other short escape, and no lone surrogate. -/
example (c : Char) : ¬ CharText c ['\\', 'v'] := nofun
example (c : Char) : ¬ CharText c "\\uD834".toList := by
  intro h
  generalize ht : "\\uD834".toList = t at h
  cases h with
  | hex h =>
    have hv : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 :=
      match c with | ⟨_, valid⟩ => valid
    generalize hn : c.toNat = n at h
    cases h with
    | mk ha hb hc hd =>
      simp at ht
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
      have e1 : hexVal 'D' = some 13 := by decide
      have e2 : hexVal '8' = some 8 := by decide
      have e3 : hexVal '3' = some 3 := by decide
      have e4 : hexVal '4' = some 4 := by decide
      simp_all
      omega
  | pair h1 h2 => cases h1; cases h2; simp at ht
  | _ => simp at ht

/-- `{"a":1,"\u0061":2}` denotes an object with the name `a` twice. -/
example : Denotes (.obj [("a", .num 1), ("a", .num 2)]) "{\"a\":1,\"\\u0061\":2}".toUTF8 := by
  have a1 : StrText "a" ['"', 'a', '"'] :=
    .mk (t := ['a']) (.cons (s := ['a']) (.raw (by decide) (by decide) (by decide)) .nil)
  have hx : Hex4 'a'.toNat ['0', '0', '6', '1'] :=
    Hex4.mk (a := '0') (b := '0') (c := '6') (d := '1') (w := 0) (x := 0) (y := 6) (z := 1)
      (by decide) (by decide) (by decide) (by decide)
  have a2 : StrText "a" ['"', '\\', 'u', '0', '0', '6', '1', '"'] :=
    .mk (t := ['\\', 'u', '0', '0', '6', '1'])
      (.cons (s := ['\\', 'u', '0', '0', '6', '1']) (.hex hx) .nil)
  have w : Ws [] := by simp [Ws]
  have n1 : Text (.num 1) ['1'] := .num (by simp [IntText, Nat.ofDigitChars_cons])
  have n2 : Text (.num 2) ['2'] := .num (by simp [IntText, Nat.ofDigitChars_cons])
  refine ⟨[], _, [], w, .obj (.cons w a1 w w n1 w (.one w a2 w w n2 w)), w, ?_⟩
  rw [← String.toByteArray_ofList]; rfl

/-! Every short escape by its code point, both cases of hexadecimal, and the RFC's surrogate pair. -/

example : CharText (.ofNat 0x22) ['\\', '"'] := .quote
example : CharText (.ofNat 0x5C) ['\\', '\\'] := .backslash
example : CharText (.ofNat 0x2F) ['\\', '/'] := .slash
example : CharText (.ofNat 0x08) ['\\', 'b'] := .backspace
example : CharText (.ofNat 0x0C) ['\\', 'f'] := .formFeed
example : CharText (.ofNat 0x0A) ['\\', 'n'] := .lineFeed
example : CharText (.ofNat 0x0D) ['\\', 'r'] := .carriageReturn
example : CharText (.ofNat 0x09) ['\\', 't'] := .tab

example : "0123456789abcdef".toList.map hexVal = (List.range 16).map some := by decide
example : "ABCDEF".toList.map hexVal = [10, 11, 12, 13, 14, 15].map some := by decide

example : CharText (.ofNat 0x1D11E) "\\uD834\\uDD1E".toList :=
  .pair (hi := 0xD834) (lo := 0xDD1E)
    (.mk (w := 13) (x := 8) (y := 3) (z := 4) (by decide) (by decide) (by decide) (by decide))
    (.mk (w := 13) (x := 13) (y := 1) (z := 14) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! Each literal means the boolean it names, and is written that way. -/

example : Text (.bool true) "true".toList := .true
example : Text (.bool false) "false".toList := .false

/-- `null` and these misspellings are texts of no value. -/
theorem no_other_literal (v : Value) {t : List Char}
    (h : t ∈ ["null".toList, "True".toList, "TRUE".toList, "False".toList, "tru".toList]) :
    ¬ Text v t := by
  intro ht
  cases ht with
  | num hn =>
    obtain ⟨-, hd, -⟩ := hn
    simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp at hd
  | str hs => cases hs; simp at h
  | _ => simp at h

example : [true, false].map (canonical ∘ .bool) = ["true".toList, "false".toList] := by
  simp [canonical]

/-- The final newline, and DEL and C1 as escapes. -/
example : encoding (.str "\x7f\u009f\u00a0") = "\"\\u007f\\u009f\u00a0\"\n".toUTF8 := by
  simp [encoding, canonical, quoted]; decide

example : canonical (.obj [("é\n\x1b", .arr [.num 0, .str "\"", .bool true])]) =
    "{\"é\\n\\u001b\":[0,\"\\\"\",true]}".toList := by
  simp [canonical, canonicalMembers, canonicalItems, quoted]; decide

end Mitos.JsonText
