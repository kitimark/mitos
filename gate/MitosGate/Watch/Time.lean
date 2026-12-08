module

public import MitosGate.Base.Text
public import MitosGate.Shadow.Types
import all MitosGate.Base.Text
import all Init.Data.Repr

@[expose] public section

namespace MitosGate.Watch

structure Epoch where
  seconds : Nat
  deriving DecidableEq, Repr

instance : LT Epoch := ⟨fun a b => a.seconds < b.seconds⟩
instance : LE Epoch := ⟨fun a b => a.seconds ≤ b.seconds⟩
instance (a b : Epoch) : Decidable (a < b) := inferInstanceAs (Decidable (a.seconds < b.seconds))
instance (a b : Epoch) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.seconds ≤ b.seconds))

def ofStamp (t : Speech.Stamp) : Epoch := ⟨Shadow.Stamp.seconds ⟨t⟩⟩

def padChars (width n : Nat) : List Char :=
  let d := Nat.toDigits 10 n
  List.replicate (width - d.length) '0' ++ d

def civilFromDays (z : Nat) : Nat × Nat × Nat :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

def isoChars (e : Epoch) : List Char :=
  let (y, m, d) := civilFromDays (e.seconds / 86400)
  let s := e.seconds % 86400
  padChars 4 y ++ '-' :: padChars 2 m ++ '-' :: padChars 2 d ++ 'T' :: padChars 2 (s / 3600) ++
    ':' :: padChars 2 (s / 60 % 60) ++ ':' :: padChars 2 (s % 60) ++ ['Z']

def iso (e : Epoch) : String := String.ofList (isoChars e)

def ofIso? (s : String) : Option Epoch :=
  (Speech.stamp? s.toList).bind fun t =>
    if isoChars (ofStamp t) = s.toList then some (ofStamp t) else none

def months : List (List Char) :=
  ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].map
    String.toList

def monthOf? (m : List Char) : Option Nat := go months 1
where
  go : List (List Char) → Nat → Option Nat
    | [], _ => none
    | x :: xs, i => if x = m then some i else go xs (i + 1)

def two? : List Char → Option Nat
  | [a, b] => Base.Text.parseNat [a, b]
  | _ => none

def four? : List Char → Option Nat
  | [a, b, c, d] => Base.Text.parseNat [a, b, c, d]
  | _ => none

def ofHttpDate? (s : List Char) : Option Epoch :=
  match s.splitOn ' ' with
  | [_, dd, mon, yyyy, hms, ['G', 'M', 'T']] =>
    match hms.splitOn ':' with
    | [hh, mi, ss] => do
      let d ← two? dd
      let m ← monthOf? mon
      let y ← four? yyyy
      let h ← two? hh
      let n ← two? mi
      let c ← two? ss
      if civilFromDays (Shadow.days y m d) = (y, m, d) && h < 24 && n < 60 && c < 60 then
        some ⟨Shadow.days y m d * 86400 + h * 3600 + n * 60 + c⟩
      else none
    | _ => none
  | _ => none

def IsoReadsBack : Prop :=
  ∀ e : Epoch, e.seconds < 4102444800 → ofIso? (iso e) = some e

private theorem daysReadBack :
    (List.range 47482).all (fun z =>
      Shadow.days (civilFromDays z).1 (civilFromDays z).2.1 (civilFromDays z).2.2 == z &&
        decide (1970 ≤ (civilFromDays z).1) && decide ((civilFromDays z).1 < 2100) &&
        decide ((civilFromDays z).2.1 < 100) && decide ((civilFromDays z).2.2 < 100)) = true := by
  decide +kernel

private theorem padTwoBelow100 :
    (List.range 100).all (fun n =>
      padChars 2 n == [(n / 10).digitChar, (n % 10).digitChar]) = true := by
  decide +kernel

private theorem padFourOfAYear :
    (List.range' 1970 130).all (fun n => padChars 4 n ==
      [(n / 1000).digitChar, (n / 100 % 10).digitChar, (n / 10 % 10).digitChar,
        (n % 10).digitChar]) = true := by
  decide +kernel

private theorem digitCharReads :
    (List.range 10).all (fun k =>
      Speech.digit k.digitChar && k.digitChar.toNat - '0'.toNat == k) = true := by
  decide +kernel

private theorem padChars_two {n : Nat} (h : n < 100) :
    padChars 2 n = [(n / 10).digitChar, (n % 10).digitChar] := by
  simpa using List.all_eq_true.mp padTwoBelow100 n (List.mem_range.mpr h)

private theorem padChars_four {n : Nat} (h0 : 1970 ≤ n) (h1 : n < 2100) :
    padChars 4 n = [(n / 1000).digitChar, (n / 100 % 10).digitChar, (n / 10 % 10).digitChar,
      (n % 10).digitChar] := by
  simpa using List.all_eq_true.mp padFourOfAYear n (List.mem_range'_1.mpr ⟨h0, by omega⟩)

private theorem num_digitChar {k : Nat} (h : k < 10) (cs : List Char) (acc : Nat) :
    Speech.num (k.digitChar :: cs) acc = Speech.num cs (acc * 10 + k) := by
  have hk := List.all_eq_true.mp digitCharReads k (List.mem_range.mpr h)
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  have hv : k.digitChar.toNat - 48 = k := hk.2
  simp [Speech.num, hk.1, hv]

private theorem seconds_of_parts {y m d h n c t : Nat} (hm : m < 100) (hd : d < 100)
    (hh : h < 100) (hn : n < 100) (hc : c < 100)
    (ht : t = y * 10000000000 + m * 100000000 + d * 1000000 + h * 10000 + n * 100 + c) :
    Shadow.Stamp.seconds ⟨t⟩ = Shadow.days y m d * 86400 + h * 3600 + n * 60 + c := by
  have h10 : t / 10000000000 = y := by omega
  have h8 : t / 100000000 % 100 = m := by
    have : t / 100000000 = y * 100 + m := by omega
    omega
  have h6 : t / 1000000 % 100 = d := by
    have : t / 1000000 = (y * 100 + m) * 100 + d := by omega
    omega
  have h4 : t / 10000 % 100 = h := by
    have : t / 10000 = ((y * 100 + m) * 100 + d) * 100 + h := by omega
    omega
  have h2 : t / 100 % 100 = n := by
    have : t / 100 = (((y * 100 + m) * 100 + d) * 100 + h) * 100 + n := by omega
    omega
  have h0 : t % 100 = c := by omega
  show Shadow.days (t / 10 ^ 10) (t / 10 ^ 8 % 100) (t / 10 ^ 6 % 100) * 86400 +
    t / 10 ^ 4 % 100 * 3600 + t / 10 ^ 2 % 100 * 60 + t % 100 = _
  rw [show (10 : Nat) ^ 10 = 10000000000 from rfl, show (10 : Nat) ^ 8 = 100000000 from rfl,
    show (10 : Nat) ^ 6 = 1000000 from rfl, show (10 : Nat) ^ 4 = 10000 from rfl,
    show (10 : Nat) ^ 2 = 100 from rfl, h10, h8, h6, h4, h2, h0]

private theorem civilFromDays_reads {z : Nat} (h : z < 47482) :
    Shadow.days (civilFromDays z).1 (civilFromDays z).2.1 (civilFromDays z).2.2 = z ∧
      1970 ≤ (civilFromDays z).1 ∧ (civilFromDays z).1 < 2100 ∧ (civilFromDays z).2.1 < 100 ∧
      (civilFromDays z).2.2 < 100 := by
  have := List.all_eq_true.mp daysReadBack z (List.mem_range.mpr h)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

private theorem stamp?_of_chars (y1 y2 y3 y4 m1 m2 d1 d2 h1 h2 n1 n2 s1 s2 : Char) :
    Speech.stamp?
        [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2, 'T', h1, h2, ':', n1, n2, ':', s1, s2, 'Z'] =
      Speech.num [y1, y2, y3, y4, m1, m2, d1, d2, h1, h2, n1, n2, s1, s2] 0 := rfl

private theorem stamp?_of_parts {y m d h n c : Nat} (hy0 : 1970 ≤ y) (hy1 : y < 2100) (hm : m < 100)
    (hd : d < 100) (hh : h < 100) (hn : n < 100) (hc : c < 100) :
    Speech.stamp? (padChars 4 y ++ '-' :: padChars 2 m ++ '-' :: padChars 2 d ++ 'T' ::
        padChars 2 h ++ ':' :: padChars 2 n ++ ':' :: padChars 2 c ++ ['Z']) =
      some (y * 10000000000 + m * 100000000 + d * 1000000 + h * 10000 + n * 100 + c) := by
  rw [padChars_four hy0 hy1, padChars_two hm, padChars_two hd, padChars_two hh, padChars_two hn,
    padChars_two hc]
  show Speech.stamp? [_, _, _, _, '-', _, _, '-', _, _, 'T', _, _, ':', _, _, ':', _, _, 'Z'] = _
  rw [stamp?_of_chars]
  repeat rw [num_digitChar (by omega)]
  show some _ = some _
  congr 1
  omega

theorem isoReadsBack : IsoReadsBack := by
  intro ⟨n⟩ he
  have he : n < 4102444800 := he
  have hday := civilFromDays_reads (z := n / 86400) (by omega)
  have hsecs : ofStamp ((civilFromDays (n / 86400)).1 * 10000000000 +
      (civilFromDays (n / 86400)).2.1 * 100000000 + (civilFromDays (n / 86400)).2.2 * 1000000 +
      n % 86400 / 3600 * 10000 + n % 86400 / 60 % 60 * 100 + n % 86400 % 60) = ⟨n⟩ := by
    unfold ofStamp
    rw [seconds_of_parts hday.2.2.2.1 hday.2.2.2.2 (by omega) (by omega) (by omega) rfl, hday.1]
    congr 1
    omega
  unfold ofIso? iso
  rw [String.toList_ofList]
  show (Speech.stamp? (padChars 4 (civilFromDays (n / 86400)).1 ++ '-' ::
      padChars 2 (civilFromDays (n / 86400)).2.1 ++ '-' ::
      padChars 2 (civilFromDays (n / 86400)).2.2 ++ 'T' :: padChars 2 (n % 86400 / 3600) ++ ':' ::
      padChars 2 (n % 86400 / 60 % 60) ++ ':' :: padChars 2 (n % 86400 % 60) ++ ['Z'])).bind _ = _
  rw [stamp?_of_parts hday.2.1 hday.2.2.1 hday.2.2.2.1 hday.2.2.2.2 (by omega) (by omega)
    (by omega), Option.bind_some, hsecs, ite_eq_left rfl]

theorem iso_of_ofIso? {s : String} {e : Epoch} (h : ofIso? s = some e) : iso e = s := by
  unfold ofIso? at h
  cases ht : Speech.stamp? s.toList with
  | none => simp [ht] at h
  | some t =>
    rw [ht, Option.bind_some] at h
    split at h
    · next hs =>
      cases h
      rw [iso, hs, String.ofList_toList]
    · cases h

namespace Fixture

theorem isoNow : isoChars ⟨1795428728⟩ = "2026-11-23T10:12:08Z".toList := by decide +kernel
theorem isoEpoch : isoChars ⟨0⟩ = "1970-01-01T00:00:00Z".toList := by decide +kernel
theorem isoLeapDay : isoChars ⟨1709164800⟩ = "2024-02-29T00:00:00Z".toList := by decide +kernel
theorem isoLastSecondOfNovember :
    isoChars ⟨1796083199⟩ = "2026-11-30T23:59:59Z".toList := by decide +kernel
theorem isoFirstOfMarch : isoChars ⟨1803859200⟩ = "2027-03-01T00:00:00Z".toList := by decide +kernel
theorem readNow : ofIso? "2026-11-23T10:12:08Z" = some ⟨1795428728⟩ := by decide +kernel
theorem readRefusesMillis : ofIso? "2026-11-23T10:12:08.000Z" = none := by decide +kernel
theorem readRefusesMonthThirteen : ofIso? "2026-13-23T10:12:08Z" = none := by decide +kernel
theorem readRefusesFebruaryThirty : ofIso? "2026-02-30T10:12:08Z" = none := by decide +kernel
theorem readRefusesSecondSixty : ofIso? "2026-11-23T10:12:60Z" = none := by decide +kernel
theorem httpDateNow :
    ofHttpDate? "Mon, 23 Nov 2026 10:12:08 GMT".toList = some ⟨1795428728⟩ := by decide +kernel
theorem httpDateRefusesAnotherZone :
    ofHttpDate? "Mon, 23 Nov 2026 10:12:08 UTC".toList = none := by decide +kernel
theorem httpDateRefusesFebruaryThirty :
    ofHttpDate? "Mon, 30 Feb 2026 10:12:08 GMT".toList = none := by decide +kernel
theorem httpDateRefusesAOneDigitDay :
    ofHttpDate? "Tue, 3 Nov 2026 10:12:08 GMT".toList = none := by decide +kernel
theorem httpDateRefusesHourTwentyFour :
    ofHttpDate? "Mon, 23 Nov 2026 24:12:08 GMT".toList = none := by decide +kernel
theorem httpDateRefusesMinuteSixty :
    ofHttpDate? "Mon, 23 Nov 2026 10:60:08 GMT".toList = none := by decide +kernel
theorem httpDateRefusesSecondSixty :
    ofHttpDate? "Mon, 23 Nov 2026 10:12:60 GMT".toList = none := by decide +kernel

/-- error: failed to synthesize instance of type class
  HSub Epoch Epoch -/
#guard_msgs (substring := true) in
example (a b : Epoch) := a - b

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (n : Nat) : Epoch := n

end Fixture

end MitosGate.Watch
