module

public import Mitos.Proofs.JsonText.Write
public import Mitos.Core.Spec.JsonText.Examples

@[expose] public section

namespace Mitos.Proofs.JsonText

open Mitos.JsonText Mitos.Impl.JsonText

/-! ## White space -/

theorem isWs_iff (c : Char) : isWs c = true ↔ c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
  simp [isWs, or_assoc]

theorem skipWs_append {w : List Char} (h : Ws w) (cs : List Char) : skipWs (w ++ cs) = skipWs cs := by
  unfold skipWs
  rw [List.dropWhile_append_of_pos fun c hc => (isWs_iff c).2 (h c hc)]

theorem skipWs_cons {c : Char} (h : isWs c = false) (cs : List Char) : skipWs (c :: cs) = c :: cs := by
  simp [skipWs, h]

theorem of_mem_takeWhile {p : Char → Bool} {l : List Char} {c : Char} (h : c ∈ l.takeWhile p) :
    p c = true := List.all_eq_true.1 List.all_takeWhile c h

theorem skipWs_split (cs : List Char) : ∃ w, Ws w ∧ cs = w ++ skipWs cs :=
  ⟨cs.takeWhile isWs, fun c hc => (isWs_iff c).1 (of_mem_takeWhile hc),
    (List.takeWhile_append_dropWhile).symm⟩

/-! ## Numbers -/

def NoDigit (r : List Char) : Prop := ∀ c, r.head? = some c → c.isDigit = false

/-- Reading more digits never makes a number smaller. -/
theorem le_ofDigitChars : ∀ (cs : List Char) (acc : Nat), acc ≤ Nat.ofDigitChars 10 cs acc
  | [], acc => by simp
  | c :: cs, acc => by
    rw [Nat.ofDigitChars_cons]
    exact Nat.le_trans (by omega) (le_ofDigitChars cs _)

theorem natUpTo_iff {mx n : Nat} : ∀ {cs : List Char} {acc : Nat},
    natUpTo mx acc cs = some n ↔ Nat.ofDigitChars 10 cs acc = n ∧ n ≤ mx
  | [], acc => by
    simp only [natUpTo, Nat.ofDigitChars_nil, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  | c :: cs, acc => by
    rw [natUpTo, Nat.ofDigitChars_cons]
    split
    · exact natUpTo_iff
    · next h =>
      refine ⟨nofun, ?_⟩
      rintro ⟨rfl, hn⟩
      have := le_ofDigitChars cs (10 * acc + (c.toNat - '0'.toNat))
      omega

theorem readInt_sound {mx : Nat} {cs r : List Char} {n : Nat} (h : readInt mx cs = some (n, r)) :
    ∃ t, cs = t ++ r ∧ IntText n t ∧ n ≤ mx := by
  unfold readInt at h
  dsimp only at h
  split at h
  · cases h
  · next hc =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨n, hn, rfl, rfl⟩ := h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or, not_and,
      Decidable.not_not] at hc
    exact ⟨_, (List.takeWhile_append_dropWhile).symm,
      ⟨hc.1, fun c hc => of_mem_takeWhile hc, hc.2, (natUpTo_iff.1 hn).1⟩, (natUpTo_iff.1 hn).2⟩

theorem readInt_complete {mx : Nat} {t r : List Char} {n : Nat} (h : IntText n t) (hn : n ≤ mx)
    (hr : NoDigit r) : readInt mx (t ++ r) = some (n, r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : (t ++ r).takeWhile Char.isDigit = t := by
    rw [List.takeWhile_append_of_pos h2]
    cases r with
    | nil => simp
    | cons c r => simp [hr c rfl]
  have e2 : (t ++ r).dropWhile Char.isDigit = r := by
    rw [List.dropWhile_append_of_pos h2]
    cases r with
    | nil => simp
    | cons c r => simp [hr c rfl]
  unfold readInt
  simp only [e1, e2, natUpTo_iff.2 ⟨h4, hn⟩, Option.map_some]
  rw [ite_eq_right]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or, not_and,
    Decidable.not_not]
  exact ⟨h1, h3⟩

/-! ## Characters -/

theorem hex4_iff {a b c d : Char} {n : Nat} : hex4 a b c d = some n ↔ Hex4 n [a, b, c, d] := by
  constructor
  · intro h
    simp only [hex4, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨w, hw, x, hx, y, hy, z, hz, rfl⟩ := h
    exact .mk hw hx hy hz
  · intro h
    cases h with
    | mk hw hx hy hz => simp [hex4, hw, hx, hy, hz]

theorem toNat_valid (c : Char) :
    c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 :=
  match c with | ⟨_, valid⟩ => valid

theorem scalar_iff {n : Nat} {c : Char} : scalar? n = some c ↔ c.toNat = n := by
  unfold scalar?
  constructor
  · intro h
    split at h
    · next hv => cases h; simp only [Char.ofNat, dite_eq_left hv]; rfl
    · cases h
  · rintro rfl
    rw [ite_eq_left (toNat_valid c), Char.ofNat_toNat]

theorem shortEscape_text {e c : Char} (h : shortEscape e = some c) : CharText c ['\\', e] := by
  unfold shortEscape at h
  split at h <;> cases h <;> constructor

theorem readChar_sound {cs r : List Char} {c : Char} (h : readChar cs = some (c, r)) :
    ∃ s, cs = s ++ r ∧ CharText c s := by
  unfold readChar at h
  split at h
  · split at h
    · cases h
    · next hi hh =>
      split at h
      · next hs =>
        split at h
        · split at h
          · next lo hl =>
            split at h
            · next hlo =>
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
              obtain ⟨c, hc, rfl, rfl⟩ := h
              exact ⟨['\\', 'u', _, _, _, _, '\\', 'u', _, _, _, _], rfl, .pair (hex4_iff.1 hh)
                (hex4_iff.1 hl) hs.1 hs.2 hlo.1 hlo.2 (scalar_iff.1 hc)⟩
            · cases h
          · cases h
        · cases h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨c, hc, rfl, rfl⟩ := h
        exact ⟨['\\', 'u', _, _, _, _], rfl,
          .hex (scalar_iff.1 hc ▸ hex4_iff.1 hh)⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨c, hc, rfl, rfl⟩ := h
    exact ⟨_, rfl, shortEscape_text hc⟩
  · cases h
  · next h1 h2 h3 =>
    split at h
    · cases h
    · next hc =>
      cases h
      exact ⟨[c], rfl, .raw (by omega) (fun e => hc (.inl e)) (by
        rintro rfl
        cases r with
        | nil => exact h3 rfl rfl
        | cons e r => exact h2 _ _ rfl rfl)⟩
  · cases h

theorem not_highSurrogate {c : Char} : ¬ (0xD800 ≤ c.toNat ∧ c.toNat < 0xDC00) := by
  have := toNat_valid c
  omega

theorem readChar_complete {c : Char} {s : List Char} (h : CharText c s) (r : List Char) :
    readChar (s ++ r) = some (c, r) := by
  cases h with
  | raw h1 h2 h3 =>
    simp only [List.cons_append, List.nil_append]
    unfold readChar
    split <;> simp_all
  | @hex c t h =>
    have hc := @not_highSurrogate c
    generalize hn : c.toNat = n at h hc
    cases h with
    | mk hw hx hy hz =>
      simp only [List.cons_append, List.nil_append, readChar]
      rw [hex4_iff.2 (.mk hw hx hy hz)]
      simp only [ite_eq_right hc, scalar_iff.2 hn, Option.map_some]
  | pair h1 h2 a b c d e =>
    cases h1 with
    | mk hw hx hy hz =>
      cases h2 with
      | mk hw' hx' hy' hz' =>
        simp only [List.cons_append, List.nil_append, readChar]
        rw [hex4_iff.2 (.mk hw hx hy hz), hex4_iff.2 (.mk hw' hx' hy' hz')]
        simp only [a, b, c, d, and_self, ite_true, scalar_iff.2 e, Option.map_some]
  | _ => simp [readChar, shortEscape]

/-! ## Strings -/

theorem readChars_sound : ∀ {n : Nat} {acc s : String} {cs r : List Char},
    readChars n acc cs = some (s, r) →
      ∃ t us, cs = t ++ '"' :: r ∧ CharsText us t ∧ s.toList = acc.toList ++ us
  | 0, _, _, _, _, h => by cases h
  | n + 1, acc, s, cs, r, h => by
    unfold readChars at h
    split at h
    · cases h; exact ⟨[], [], rfl, .nil, by simp⟩
    · split at h
      · next hc =>
        obtain ⟨t, us, rfl, ht, hs⟩ := readChars_sound h
        obtain ⟨u, rfl, hu⟩ := readChar_sound hc
        exact ⟨u ++ t, _ :: us, by simp, .cons hu ht, by simp [hs, String.toList_push]⟩
      · cases h

theorem charText_head {c : Char} {s : List Char} (h : CharText c s) :
    ∃ d u, s = d :: u ∧ d ≠ '"' := by
  cases h with
  | raw _ h _ => exact ⟨_, _, rfl, h⟩
  | _ => exact ⟨'\\', _, rfl, by decide⟩

theorem readChars_complete {us t : List Char} (h : CharsText us t) :
    ∀ {n : Nat} (acc : String) (r : List Char), t.length < n →
      readChars n acc (t ++ '"' :: r) = some (acc ++ String.ofList us, r) := by
  induction h with
  | nil =>
    intro n acc r hn
    match n, hn with
    | n + 1, _ => simp [readChars]
  | @cons c cs s t hc _ ih =>
    intro n acc r hn
    match n, hn with
    | n + 1, hn =>
      obtain ⟨d, u, rfl, hd⟩ := charText_head hc
      have e := readChar_complete hc (t ++ '"' :: r)
      simp only [List.cons_append, List.append_assoc, List.length_cons, List.length_append] at e hn ⊢
      unfold readChars
      split
      · next h => cases h; exact absurd rfl hd
      · rw [e]
        simp only
        rw [ih _ _ (by omega)]
        congr 2
        rw [← String.toList_inj]; simp [String.toList_push]

theorem readString_complete {n : Nat} {s : String} {t r : List Char} (h : StrText s t) (hn : t.length ≤ n) :
    ∃ u, t = '"' :: u ∧ readChars n "" (u ++ r) = some (s, r) := by
  cases h with
  | mk h =>
    refine ⟨_ ++ ['"'], rfl, ?_⟩
    simp only [List.length_cons, List.length_append, List.length_nil] at hn
    rw [List.append_assoc, List.singleton_append, readChars_complete h _ _ (by omega)]
    simp

/-! ## Values -/

/-- The limits on depth and numbers, without the names. -/
inductive Within (mx : Nat) : Nat → Value → Prop where
  | bool {d b} : Within mx d (.bool b)
  | num {d n} : n ≤ mx → Within mx d (.num n)
  | str {d s} : Within mx d (.str s)
  | arr {d xs} : (∀ x ∈ xs, Within mx d x) → Within mx (d + 1) (.arr xs)
  | obj {d ms} : (∀ m ∈ ms, Within mx d m.2) → Within mx (d + 1) (.obj ms)

theorem fitsAt_within {mx d : Nat} {v : Value} (h : FitsAt mx d v) : Within mx d v := by
  induction h with
  | bool => exact .bool
  | num h => exact .num h
  | str => exact .str
  | arr _ ih => exact .arr ih
  | obj _ _ ih => exact .obj ih

theorem Within.mono {mx my d e : Nat} {v : Value} (h : Within mx d v) (hm : mx ≤ my) (hde : d ≤ e) :
    Within my e v := by
  induction h generalizing e with
  | bool => exact .bool
  | num h => exact .num (Nat.le_trans h hm)
  | str => exact .str
  | arr _ ih =>
    match e, hde with
    | e + 1, hde => exact .arr fun x hx => ih x hx (by omega)
  | obj _ ih =>
    match e, hde with
    | e + 1, hde => exact .obj fun x hx => ih x hx (by omega)

mutual
theorem exists_within : ∀ v : Value, ∃ m, Within m m v
  | .bool _ => ⟨0, .bool⟩
  | .num n => ⟨n, .num (Nat.le_refl n)⟩
  | .str _ => ⟨0, .str⟩
  | .arr xs =>
    let ⟨m, h⟩ := exists_within_items xs
    ⟨m + 1, .arr fun x hx => (h x hx).mono (by omega) (Nat.le_refl m)⟩
  | .obj ms =>
    let ⟨m, h⟩ := exists_within_members ms
    ⟨m + 1, .obj fun x hx => (h x hx).mono (by omega) (Nat.le_refl m)⟩
theorem exists_within_items : ∀ xs : List Value, ∃ m, ∀ x ∈ xs, Within m m x
  | [] => ⟨0, by simp⟩
  | x :: xs => by
    obtain ⟨d, h⟩ := exists_within x
    obtain ⟨e, h'⟩ := exists_within_items xs
    exact ⟨max d e, List.forall_mem_cons.2 ⟨h.mono (by omega) (by omega),
      fun y hy => (h' y hy).mono (by omega) (by omega)⟩⟩
theorem exists_within_members : ∀ ms : List (String × Value), ∃ m, ∀ p ∈ ms, Within m m p.2
  | [] => ⟨0, by simp⟩
  | (_, x) :: ms => by
    obtain ⟨d, h⟩ := exists_within x
    obtain ⟨e, h'⟩ := exists_within_members ms
    exact ⟨max d e, List.forall_mem_cons.2 ⟨h.mono (by omega) (by omega),
      fun y hy => (h' y hy).mono (by omega) (by omega)⟩⟩
end

variable {mx : Nat}

theorem read_sound (mx n : Nat) :
    (∀ d cs v r, readValue mx n d cs = some (v, r) → ∃ t, cs = t ++ r ∧ Text v t ∧ Within mx d v) ∧
    (∀ d acc cs xs r, readValue.items mx n d acc cs = some (xs, r) →
      ∃ t ys, cs = t ++ ']' :: r ∧ xs = acc.reverse ++ ys ∧ Items ys t ∧ ∀ y ∈ ys, Within mx d y) ∧
    (∀ d acc cs ms r, readValue.members mx n d acc cs = some (ms, r) →
      ∃ t ys, cs = t ++ '}' :: r ∧ ms = acc.reverse ++ ys ∧ Members ys t ∧
        ∀ y ∈ ys, Within mx d y.2) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
      fun _ _ _ _ _ h => (by cases h)⟩
  | succ n ih =>
    obtain ⟨ihv, ihi, ihm⟩ := ih
    refine ⟨fun d cs v r h => ?_, fun d acc cs xs r h => ?_, fun d acc cs ms r h => ?_⟩
    · unfold readValue at h
      split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨s, r, h, rfl, rfl⟩ := h
        obtain ⟨t, us, rfl, ht, hs⟩ := readChars_sound h
        simp only [String.toList_empty, List.nil_append] at hs
        exact ⟨'"' :: t ++ ['"'], by simp, .str (.mk (hs ▸ ht)), .str⟩
      · next rest =>
        split at h
        · cases h
        · split at h
          · next hw =>
            cases h
            obtain ⟨w, hw', e⟩ := skipWs_split rest
            rw [hw] at e; subst e
            exact ⟨'[' :: w ++ [']'], by simp, .arrNil hw', .arr (by simp)⟩
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
            obtain ⟨xs, r, h, rfl, rfl⟩ := h
            obtain ⟨t, ys, rfl, rfl, ht, hy⟩ := ihi _ _ _ _ _ h
            exact ⟨'[' :: t ++ [']'], by simp, .arr ht, .arr hy⟩
      · next rest =>
        split at h
        · cases h
        · split at h
          · next hw =>
            cases h
            obtain ⟨w, hw', e⟩ := skipWs_split rest
            rw [hw] at e; subst e
            exact ⟨'{' :: w ++ ['}'], by simp, .objNil hw', .obj (by simp)⟩
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
            obtain ⟨xs, r, h, rfl, rfl⟩ := h
            obtain ⟨t, ys, rfl, rfl, ht, hy⟩ := ihm _ _ _ _ _ h
            exact ⟨'{' :: t ++ ['}'], by simp, .obj ht, .obj hy⟩
      · cases h; exact ⟨['t', 'r', 'u', 'e'], rfl, .true, .bool⟩
      · cases h; exact ⟨['f', 'a', 'l', 's', 'e'], rfl, .false, .bool⟩
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨k, r, h, rfl, rfl⟩ := h
        obtain ⟨t, rfl, ht, hk⟩ := readInt_sound h
        exact ⟨t, rfl, .num ht, .num hk⟩
    · unfold readValue.items at h
      obtain ⟨a, ha, ea⟩ := skipWs_split cs
      split at h
      · cases h
      · next x r1 hx =>
        obtain ⟨t, et, ht, hd⟩ := ihv _ _ _ _ hx
        obtain ⟨b, hb, eb⟩ := skipWs_split r1
        split at h
        · next r2 e2 =>
          obtain ⟨u, ys, eu, rfl, hu, hy⟩ := ihi _ _ _ _ _ h
          refine ⟨a ++ t ++ b ++ ',' :: u, x :: ys, ?_, by simp, .cons ha ht hb hu,
            List.forall_mem_cons.2 ⟨hd, hy⟩⟩
          rw [ea, et, eb, e2, eu]; simp
        · next r2 e2 =>
          cases h
          refine ⟨a ++ t ++ b, [x], ?_, by simp, .one ha ht hb, by simpa using hd⟩
          rw [ea, et, eb, e2]; simp
        · cases h
    · unfold readValue.members at h
      obtain ⟨a, ha, ea⟩ := skipWs_split cs
      split at h
      · next r0 e0 =>
        split at h
        · cases h
        · next k r1 hk =>
          obtain ⟨s, us, es, hs, eus⟩ := readChars_sound hk
          simp only [String.toList_empty, List.nil_append] at eus
          have hst : StrText k ('"' :: s ++ ['"']) := .mk (eus ▸ hs)
          obtain ⟨b, hb, eb⟩ := skipWs_split r1
          split at h
          · next r2 e2 =>
            obtain ⟨c, hc, ec⟩ := skipWs_split r2
            split at h
            · cases h
            · next x r3 hx =>
              obtain ⟨t, et, ht, hd⟩ := ihv _ _ _ _ hx
              obtain ⟨d', hd', ed⟩ := skipWs_split r3
              split at h
              · next r4 e4 =>
                obtain ⟨u, ys, eu, rfl, hu, hy⟩ := ihm _ _ _ _ _ h
                refine ⟨_, (k, x) :: ys, ?_, by simp, .cons ha hst hb hc ht hd' hu,
                  List.forall_mem_cons.2 ⟨hd, hy⟩⟩
                rw [ea, e0, es, eb, e2, ec, et, ed, e4, eu]; simp
              · next r4 e4 =>
                cases h
                refine ⟨_, [(k, x)], ?_, by simp, .one ha hst hb hc ht hd', by simpa using hd⟩
                rw [ea, e0, es, eb, e2, ec, et, ed, e4]; simp
              · cases h
          · cases h
      · cases h

theorem not_ws_of_digit {c : Char} (h : c.isDigit) : isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧
    c ≠ '"' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ 't' ∧ c ≠ 'f' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Bool.not_eq_true, isWs_iff]
    rintro (rfl | rfl | rfl | rfl) <;> revert h <;> decide
  all_goals rintro rfl; revert h; decide

theorem text_head {v : Value} {t : List Char} (h : Text v t) :
    ∃ c u, t = c :: u ∧ isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' := by
  cases h with
  | num h =>
    obtain ⟨h1, h2, -⟩ := h
    match t, h1 with
    | c :: u, _ =>
      have := not_ws_of_digit (h2 c (by simp))
      exact ⟨c, u, rfl, this.1, this.2.1, this.2.2.1⟩
  | str h => cases h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | _ => exact ⟨_, _, rfl, by decide, by decide, by decide⟩

theorem noDigit_ws {b : List Char} (hb : Ws b) {c : Char} (hc : c.isDigit = false) (r : List Char) :
    NoDigit (b ++ c :: r) := by
  intro d hd
  match b, hb with
  | [], _ => simp at hd; exact hd ▸ hc
  | e :: b, hb =>
    simp at hd; subst hd
    rcases hb e (by simp) with rfl | rfl | rfl | rfl <;> decide

theorem skipWs_text {a t r : List Char} {v : Value} (ha : Ws a) (h : Text v t) :
    skipWs (a ++ (t ++ r)) = t ++ r := by
  obtain ⟨c, u, rfl, hc, -⟩ := text_head h
  rw [skipWs_append ha, List.cons_append, skipWs_cons hc]

theorem skipWs_mark {b : List Char} (hb : Ws b) {c : Char} (hc : isWs c = false) (r : List Char) :
    skipWs (b ++ c :: r) = c :: r := by
  rw [skipWs_append hb, skipWs_cons hc]

theorem skipWs_str {a s r : List Char} {k : String} (ha : Ws a) (h : StrText k s) :
    skipWs (a ++ (s ++ r)) = s ++ r := by
  cases h; exact skipWs_mark ha (by decide) _

/-- After `[`, the text of the items does not start with `]`. -/
theorem items_head {xs t} (h : Items xs t) (r : List Char) :
    ∀ u, skipWs (t ++ r) = ']' :: u → False := by
  cases h with
  | one ha ht hb | cons ha ht hb _ =>
    obtain ⟨c, w, rfl, hc, hc', -⟩ := text_head ht
    intro u hu
    simp only [List.append_assoc, List.cons_append] at hu
    rw [skipWs_mark ha hc] at hu
    cases hu; exact hc' rfl

theorem members_head {ms t} (h : Members ms t) (r : List Char) :
    ∀ u, skipWs (t ++ r) = '}' :: u → False := by
  cases h with
  | one ha hs | cons ha hs =>
    cases hs
    intro u hu
    simp only [List.append_assoc, List.cons_append] at hu
    rw [skipWs_mark ha (by decide)] at hu
    cases hu

mutual

theorem value_complete : ∀ {v t}, Text v t → ∀ {n d} (r : List Char), Within mx d v → t.length < n →
    NoDigit r → readValue mx n d (t ++ r) = some (v, r)
  | _, t, .num (n := k) h, n + 1, d, r, .num hk, _, hr => by
    obtain ⟨h1, h2, -⟩ := id h
    match t, h1 with
    | c :: u, _ =>
      have hd := not_ws_of_digit (h2 c (by simp))
      have e := readInt_complete h hk hr
      unfold readValue
      split
      · next h => cases h; exact absurd rfl hd.2.2.2.1
      · next h => cases h; exact absurd rfl hd.2.2.2.2.1
      · next h => cases h; exact absurd rfl hd.2.2.2.2.2.1
      · next h => exact absurd (List.cons.inj h).1 hd.2.2.2.2.2.2.1
      · next h => exact absurd (List.cons.inj h).1 hd.2.2.2.2.2.2.2
      · rw [e]; rfl
  | _, _, .true, n + 1, d, r, _, _, _ => by simp [readValue]
  | _, _, .false, n + 1, d, r, _, _, _ => by simp [readValue]
  | _, _, .str h, n + 1, d, r, _, hn, _ => by
    obtain ⟨u, rfl, e⟩ := readString_complete (r := r) h (Nat.le_of_lt_succ hn)
    simp only [List.cons_append, readValue, e, Option.map_some]
  | _, _, .arrNil (w := w) h, n + 1, d, r, hw, _, _ => by
    cases hw
    simp only [List.cons_append, List.append_assoc, List.nil_append, readValue,
      skipWs_mark h (c := ']') (by decide)]
  | _, _, .objNil (w := w) h, n + 1, d, r, hw, _, _ => by
    cases hw
    simp only [List.cons_append, List.append_assoc, List.nil_append, readValue,
      skipWs_mark h (c := '}') (by decide)]
  | _, _, .arr (t := t) h, n + 1, d, r, hw, hn, _ => by
    cases hw with
    | arr hw =>
      simp only [List.length_append, List.length_cons, List.length_nil] at hn
      simp only [List.cons_append, List.append_assoc, List.nil_append, readValue]
      split
      · next e => exact (items_head h _ _ e).elim
      · rw [items_complete h [] r hw (by omega)]; rfl
  | _, _, .obj (t := t) h, n + 1, d, r, hw, hn, _ => by
    cases hw with
    | obj hw =>
      simp only [List.length_append, List.length_cons, List.length_nil] at hn
      simp only [List.cons_append, List.append_assoc, List.nil_append, readValue]
      split
      · next e => exact (members_head h _ _ e).elim
      · rw [members_complete h [] r hw (by omega)]; rfl

theorem items_complete : ∀ {xs t}, Items xs t → ∀ {n d} (acc : List Value) (r : List Char),
    (∀ x ∈ xs, Within mx d x) → t.length + 1 < n →
      readValue.items mx n d acc (t ++ ']' :: r) = some (acc.reverse ++ xs, r)
  | _, _, .one (x := x) (a := a) (t := t) (b := b) ha ht hb, n + 1, d, acc, r, hw, hn => by
    simp only [List.length_append] at hn
    have e := value_complete ht (n := n) (d := d) (b ++ ']' :: r) (hw x (by simp)) (by omega)
      (noDigit_ws hb (by decide) r)
    simp only [List.append_assoc, readValue.items, skipWs_text ha ht, e, skipWs_mark hb (c := ']') (by decide)]
    simp
  | _, _, .cons (x := x) (xs := xs) (a := a) (t := t) (b := b) (u := u) ha ht hb hu, n + 1, d, acc,
      r, hw, hn => by
    simp only [List.length_append, List.length_cons] at hn
    have e := value_complete ht (n := n) (d := d) (b ++ ',' :: (u ++ ']' :: r)) (hw x (by simp))
      (by omega) (noDigit_ws hb (by decide) _)
    have e' := items_complete hu (n := n) (d := d) (x :: acc) r
      (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (by omega)
    simp only [List.append_assoc, List.cons_append, readValue.items, skipWs_text ha ht, e,
      skipWs_mark hb (c := ',') (by decide), e']
    simp

theorem members_complete : ∀ {ms t}, Members ms t → ∀ {n d} (acc : List (String × Value))
    (r : List Char), (∀ m ∈ ms, Within mx d m.2) → t.length + 1 < n →
      readValue.members mx n d acc (t ++ '}' :: r) = some (acc.reverse ++ ms, r)
  | _, _, .one (k := k) (x := x) (a := a) (s := s) (b := b) (c := c) (t := t) (d := f) ha hs hb hc ht
      hf, n + 1, d, acc, r, hw, hn => by
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨u, rfl, es⟩ := readString_complete (n := n)
      (r := b ++ ':' :: (c ++ (t ++ (f ++ '}' :: r)))) hs (by omega)
    have e := value_complete ht (n := n) (d := d) (f ++ '}' :: r) (hw (k, x) (by simp)) (by omega)
      (noDigit_ws hf (by decide) r)
    simp only [List.append_assoc, List.cons_append, readValue.members, skipWs_mark ha (c := '"') (by decide),
      es, skipWs_mark hb (c := ':') (by decide), skipWs_text hc ht, e,
      skipWs_mark hf (c := '}') (by decide)]
    simp
  | _, _, .cons (k := k) (x := x) (ms := ms) (a := a) (s := s) (b := b) (c := c) (t := t) (d := f)
      (u := w) ha hs hb hc ht hf hu, n + 1, d, acc, r, hw, hn => by
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨u, rfl, es⟩ := readString_complete (n := n)
      (r := b ++ ':' :: (c ++ (t ++ (f ++ ',' :: (w ++ '}' :: r))))) hs (by omega)
    have e := value_complete ht (n := n) (d := d) (f ++ ',' :: (w ++ '}' :: r)) (hw (k, x) (by simp))
      (by omega) (noDigit_ws hf (by decide) _)
    have e' := members_complete hu (n := n) (d := d) ((k, x) :: acc) r
      (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (by omega)
    simp only [List.append_assoc, List.cons_append, readValue.members, skipWs_mark ha (c := '"') (by decide),
      es, skipWs_mark hb (c := ':') (by decide), skipWs_text hc ht, e,
      skipWs_mark hf (c := ',') (by decide), e']
    simp

end

/-! ## The whole document -/

theorem parse_iff {mx d : Nat} {v : Value} {cs : List Char} :
    parse mx d cs = some v ↔ (∃ a t c, Ws a ∧ Text v t ∧ Ws c ∧ cs = a ++ t ++ c) ∧ Within mx d v := by
  unfold parse
  constructor
  · intro h
    split at h
    · next v' r hv =>
      split at h
      · next hr =>
        cases h
        obtain ⟨t, et, ht, hd⟩ := (read_sound _ _).1 _ _ _ _ hv
        obtain ⟨a, ha, ea⟩ := skipWs_split cs
        obtain ⟨c, hc, ec⟩ := skipWs_split r
        rw [hr, List.append_nil] at ec; subst ec
        exact ⟨⟨a, t, _, ha, ht, hc, by rw [ea, et, List.append_assoc]⟩, hd⟩
      · cases h
    · cases h
  · rintro ⟨⟨a, t, c, ha, ht, hc, rfl⟩, hd⟩
    have hc' : NoDigit c := by
      intro x hx
      rcases hc x (List.mem_of_mem_head? hx) with rfl | rfl | rfl | rfl <;> decide
    have e : skipWs c = [] := by have := skipWs_append hc []; simpa [skipWs] using this
    rw [List.append_assoc, skipWs_text ha ht,
      value_complete ht c hd (by simp only [List.length_append]; omega) hc']
    simp [e]

theorem fromUTF8_iff {b : ByteArray} {s : String} : String.fromUTF8? b = some s ↔ b = s.toByteArray := by
  unfold String.fromUTF8?
  split
  · next h => rw [Option.some.injEq, ← String.toByteArray_inj]; simp
  · next h =>
    refine ⟨nofun, ?_⟩
    rintro rfl
    exact absurd s.isValidUTF8 h

theorem denotes_iff {v : Value} {s : String} : Denotes v s.toByteArray ↔
    ∃ a t c, Ws a ∧ Text v t ∧ Ws c ∧ s.toList = a ++ t ++ c := by
  unfold Denotes
  constructor
  · rintro ⟨a, t, c, ha, ht, hc, h⟩
    refine ⟨a, t, c, ha, ht, hc, ?_⟩
    rw [← String.toByteArray_ofList, String.toByteArray_inj] at h
    rw [h, String.toList_ofList]
  · rintro ⟨a, t, c, ha, ht, hc, h⟩
    exact ⟨a, t, c, ha, ht, hc, by rw [← h, ← String.toByteArray_ofList, String.ofList_toList]⟩

theorem json_read_exact : ReadExact Impl.JsonText.read := by
  intro lim v b
  unfold Impl.JsonText.read Value.Fits
  constructor
  · intro h
    split at h
    · cases h
    · next s hs =>
      rw [fromUTF8_iff] at hs; subst hs
      split at h
      · next hp =>
        split at h
        · next hf => cases h; exact ⟨denotes_iff.2 (parse_iff.1 hp).1, (fits_iff _ _ _).1 hf⟩
        · cases h
      · cases h
  · rintro ⟨hb, hf⟩
    have hv : b.IsValidUTF8 := hb.isValidUTF8
    obtain ⟨s, rfl⟩ : ∃ s : String, b = s.toByteArray := ⟨String.ofByteArray b hv, by simp⟩
    rw [fromUTF8_iff.2 rfl]
    simp only [parse_iff.2 ⟨denotes_iff.1 hb, fitsAt_within hf⟩, (fits_iff _ _ _).2 hf, ite_true]

/-- A document means one value, a repeated name included. -/
theorem denotes_unique {v v' : Value} {b : ByteArray} (h : Denotes v b) (h' : Denotes v' b) : v = v' := by
  have hv : b.IsValidUTF8 := h.isValidUTF8
  obtain ⟨s, rfl⟩ : ∃ s : String, b = s.toByteArray := ⟨String.ofByteArray b hv, by simp⟩
  obtain ⟨d, hd⟩ := exists_within v
  obtain ⟨e, he⟩ := exists_within v'
  have h1 := parse_iff.2 ⟨denotes_iff.1 h, hd.mono (Nat.le_max_left d e) (Nat.le_max_left d e)⟩
  have h2 := parse_iff.2 ⟨denotes_iff.1 h', he.mono (Nat.le_max_right d e) (Nat.le_max_right d e)⟩
  exact Option.some.inj (h1.symm.trans h2)

theorem json_read_refuses : ReadRefuses Impl.JsonText.read := fun lim v b h hf => by
  cases hr : Impl.JsonText.read lim b with
  | none => rfl
  | some v' =>
    obtain ⟨h', hf'⟩ := (json_read_exact lim v' b).1 hr
    exact absurd (denotes_unique h h' ▸ hf') hf

theorem json_round_trip : RoundTrip Impl.JsonText.write Impl.JsonText.read :=
  roundTrip_of json_write_exact json_write_valid json_read_exact

end Mitos.Proofs.JsonText
