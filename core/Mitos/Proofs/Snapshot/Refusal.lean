module

public import Mitos.Proofs.Snapshot.Number

public section

/-! `Impl.Snapshot.refusal?` names another version of the format or of the rules exactly for the files
that have one, and refuses no snapshot of the current rules. -/

namespace Mitos.Proofs.Snapshot

open Mitos.Snapshot Mitos.Impl.Snapshot

theorem starts_iff_at {cs : String} {ends : List String} {xs : List UInt8}
    (h : ends.map bytes = xs.map ([·])) {n : Nat} {b : ByteArray} :
    (∃ c ∈ ends, Starts (cs ++ toString n ++ c) b) ↔ At cs.toUTF8 xs n b := by
  have key {c : String} {x : UInt8} (hc : bytes c = [x]) :
      Starts (cs ++ toString n ++ c) b ↔
        ∃ r, b.data.toList = cs.toUTF8.data.toList ++ (bytes (toString n) ++ x :: r) := by
    rw [starts_iff]
    simp only [bytes_append, hc, List.append_assoc, List.singleton_append]
    rfl
  constructor
  · rintro ⟨c, hc, hs⟩
    have : bytes c ∈ xs.map ([·]) := h ▸ List.mem_map_of_mem hc
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    exact ⟨x, hx, (key e.symm).1 hs⟩
  · rintro ⟨x, hx, hs⟩
    have : [x] ∈ ends.map bytes := h ▸ List.mem_map_of_mem hx
    obtain ⟨c, hc, e⟩ := List.mem_map.1 this
    exact ⟨c, hc, (key e).2 hs⟩

theorem hasVersion_iff {n : Nat} {b : ByteArray} :
    HasVersion n b ↔ At "{\"version\":".toUTF8 [44, 125] n b :=
  starts_iff_at (by decide +kernel)

/-- The file starts as this version does, for the rules of version `n`. -/
theorem rules_iff {n : Nat} {b : ByteArray} :
    Starts ("{\"version\":" ++ toString version ++ ",\"rules\":" ++ toString n ++ ",") b ↔
      At ("{\"version\":" ++ toString version ++ ",\"rules\":").toUTF8 [44] n b := by
  rw [← starts_iff_at (ends := [","]) (by decide +kernel)]
  simp

theorem hasOldVersion_iff {n : Nat} {b : ByteArray} :
    HasOldVersion n b ↔ endsWith ("\"version\":" ++ toString n ++ "}\n").toUTF8 b = true := by
  rw [endsWith_iff]
  exact ends_iff

theorem ends_not_digit : ∀ x ∈ ([44, 125] : List UInt8), isDigit x = false := by decide

theorem number_version {n : Nat} {b : ByteArray} (h : HasVersion n b) :
    number "{\"version\":".toUTF8 [44, 125] b = some (if n ≤ Query.maxNumber then some n else none) :=
  number_of_at ends_not_digit (hasVersion_iff.1 h)

theorem number_rules {n : Nat} {b : ByteArray}
    (h : Starts ("{\"version\":" ++ toString version ++ ",\"rules\":" ++ toString n ++ ",") b) :
    number ("{\"version\":" ++ toString version ++ ",\"rules\":").toUTF8 [44] b =
      some (if n ≤ Query.maxNumber then some n else none) :=
  number_of_at (by decide) (rules_iff.1 h)

theorem version_le : version ≤ Query.maxNumber := by decide

theorem hasVersion_of_rules {n : Nat} {b : ByteArray}
    (h : Starts ("{\"version\":" ++ toString version ++ ",\"rules\":" ++ toString n ++ ",") b) :
    HasVersion version b :=
  hasVersion_of_starts (cs := toString n ++ ",") (by simpa only [String.append_assoc] using h)

/-- What `refusal?` says of a file with the version `n` at its start. -/
theorem refusal_of_version {n : Nat} {b : ByteArray} (h : HasVersion n b) :
    refusal? b = if n ≤ Query.maxNumber then
      if n = version then
        match number ("{\"version\":" ++ toString version ++ ",\"rules\":").toUTF8 [44] b with
        | some (some r) => if r = Rules.version then none else some (.rules r)
        | _ => some .malformed
      else some (.version n)
    else some .malformed := by
  rw [refusal?, number_version h]
  by_cases hl : n ≤ Query.maxNumber
  · simp only [hl, ite_true]
    rfl
  · simp only [hl, ite_false]

theorem number_none {b : ByteArray} (h : ∀ m, ¬ HasVersion m b) :
    number "{\"version\":".toUTF8 [44, 125] b = none := by
  cases hn : number "{\"version\":".toUTF8 [44, 125] b with
  | none => rfl
  | some o =>
    obtain ⟨m, hm⟩ := at_of_number hn
    exact absurd (hasVersion_iff.2 hm) (h m)

theorem refusal_version {b : ByteArray} {n : Nat} :
    refusal? b = some (.version n) ↔ OtherVersion n b := by
  by_cases hv : ∃ m, HasVersion m b
  · obtain ⟨m, hm⟩ := hv
    have ho : OtherVersion n b ↔ n = m ∧ m ≤ Query.maxNumber ∧ m ≠ version := by
      constructor
      · rintro ⟨hl, ⟨hn, hne⟩ | ⟨hn, -⟩⟩
        · obtain rfl := hn.unique hm
          exact ⟨rfl, hl, hne⟩
        · exact absurd hm (hn m)
      · rintro ⟨rfl, hl, hne⟩
        exact ⟨hl, .inl ⟨hm, hne⟩⟩
    rw [refusal_of_version hm, ho]
    split
    · next hl =>
      split
      · next e =>
        refine iff_of_false (fun h => ?_) fun h => h.2.2 e
        split at h
        · split at h <;> cases h
        · cases h
      · next e => simp [hl, e, eq_comm]
    · next hl => simp [hl]
  · have hv : ∀ m, ¬ HasVersion m b := fun m hm => hv ⟨m, hm⟩
    rw [refusal?, number_none hv]
    have hr : (match (List.range version).find? fun n =>
          endsWith ("\"version\":" ++ toString n ++ "}\n").toUTF8 b with
        | some n => some (Refusal.version n)
        | none => some .malformed) = some (.version n) ↔ HasOldVersion n b ∧ n < version := by
      split
      · next m hm =>
        have h1 : HasOldVersion m b := hasOldVersion_iff.2 (by
          have := List.find?_some hm
          exact this)
        have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hm)
        constructor
        · intro h; cases h; exact ⟨h1, h2⟩
        · rintro ⟨h, -⟩; rw [h1.unique h]
      · next hm =>
        refine iff_of_false nofun ?_
        rintro ⟨h, hl⟩
        exact List.find?_eq_none.1 hm n (List.mem_range.2 hl) (hasOldVersion_iff.1 h)
    refine hr.trans ⟨fun ⟨h, hl⟩ => ⟨Nat.le_trans (Nat.le_of_lt hl) version_le, .inr ⟨hv, h, hl⟩⟩, ?_⟩
    rintro ⟨-, ⟨h, -⟩ | ⟨-, h, hl⟩⟩
    · exact absurd h (hv n)
    · exact ⟨h, hl⟩

theorem refusal_rules {b : ByteArray} {n : Nat} :
    refusal? b = some (.rules n) ↔ OtherRules n b := by
  constructor
  · intro h
    by_cases hv : ∃ m, HasVersion m b
    · obtain ⟨m, hm⟩ := hv
      rw [refusal_of_version hm] at h
      split at h
      · split at h
        · split at h
          · next r hr =>
            split at h
            · cases h
            · next hne =>
              cases h
              obtain ⟨k, hk⟩ := at_of_number hr
              have hs := rules_iff.2 hk
              rw [number_rules hs, Option.some.injEq] at hr
              split at hr
              · next hl => cases hr; exact ⟨hl, hne, hs⟩
              · cases hr
          · cases h
        · cases h
      · cases h
    · rw [refusal?, number_none fun m hm => hv ⟨m, hm⟩] at h
      dsimp only at h
      split at h <;> cases h
  · rintro ⟨hl, hne, hs⟩
    rw [refusal_of_version (hasVersion_of_rules hs), number_rules hs]
    simp [version_le, hl, hne]

/-- A snapshot for these rules is read. -/
theorem refusal_encoding {s : Mitos.Snapshot} (h : s.rules = Rules.version) :
    refusal? s.encoding = none := by
  have hs := encoding_starts s
  rw [refusal_of_version (hasVersion_of_rules hs), number_rules hs]
  have : Rules.version ≤ Query.maxNumber := by decide
  simp [version_le, h, this]

end Mitos.Proofs.Snapshot
