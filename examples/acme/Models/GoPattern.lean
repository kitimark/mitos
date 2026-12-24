module

public import Mitos.Core
public import Models.GoLex

@[expose] public section

/-!
# Token patterns

What the gRPC models look for is a row of tokens. A model names a row with `At` and takes its fields
from positions in it. Where a row must be the only one of its kind, `one` gives its position, and
gives none when a second one fits.
-/

namespace Models.GoPattern

open Models.GoLex

/-- What one token has to be. An `arg` is an identifier or a string literal. -/
inductive Pat where
  | word (w : String)
  | punct (c : Char)
  | ident
  | string
  | number
  | arg

def Pat.fits : Pat → Token → Bool
  | .word w, t => t.isWord w
  | .punct c, t => t.isPunct c
  | .ident, t => t.kind == .ident
  | .string, t => t.isString
  | .number, t => t.kind == .number
  | .arg, t => t.kind == .ident || t.isString

/-- The tokens start with one that fits each pattern, in order. -/
def Row : List Pat → List Token → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, t :: ts => p.fits t && Row ps ts

/-- The row `ps` stands at position `i`. -/
def At (ts : List Token) (i : Nat) (ps : List Pat) : Bool := Row ps (ts.drop i)

/-- The token at `i` is an identifier, and the one at `j` has the same text. -/
def same (ts : List Token) (i j : Nat) : Bool :=
  ts[i]?.any fun t => t.kind == .ident && ts[j]?.any fun u => t.text == u.text

/-- The positions below `n` where `p` holds. -/
def below (p : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => if p n then n :: below p n else below p n

/-- The only position where `p` holds. -/
def one (ts : List Token) (p : Nat → Bool) : Option Nat :=
  match below p ts.length with
  | [i] => some i
  | _ => none

theorem mem_below {p : Nat → Bool} {n i : Nat} : i ∈ below p n ↔ i < n ∧ p i = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    unfold below
    split
    · rename_i h
      rw [List.mem_cons, ih, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro (rfl | ⟨hi, hp⟩)
        · exact ⟨.inr rfl, h⟩
        · exact ⟨.inl hi, hp⟩
      · rintro ⟨hi | rfl, hp⟩
        · exact .inr ⟨hi, hp⟩
        · exact .inl rfl
    · rename_i h
      rw [ih, Nat.lt_succ_iff_lt_or_eq]
      refine ⟨fun ⟨hi, hp⟩ => ⟨.inl hi, hp⟩, ?_⟩
      rintro ⟨hi | rfl, hp⟩
      · exact ⟨hi, hp⟩
      · exact absurd hp h

theorem below_nodup (p : Nat → Bool) (n : Nat) : (below p n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    unfold below
    split
    · exact List.nodup_cons.2 ⟨fun h => Nat.lt_irrefl n (mem_below.1 h).1, ih⟩
    · exact ih

theorem one_eq_some_iff {ts : List Token} {p : Nat → Bool} {i : Nat} :
    one ts p = some i ↔ i < ts.length ∧ p i = true ∧ ∀ j < ts.length, p j = true → j = i := by
  have nodup := below_nodup p ts.length
  have mem (j : Nat) : j ∈ below p ts.length ↔ j < ts.length ∧ p j = true := mem_below
  unfold one
  generalize below p ts.length = l at nodup mem
  match l, nodup, mem with
  | [], _, mem =>
    refine ⟨fun h => (by cases h), fun ⟨hi, hp, _⟩ => ?_⟩
    exact absurd ((mem i).2 ⟨hi, hp⟩) List.not_mem_nil
  | [a], _, mem =>
    have ha := (mem a).1 (List.mem_singleton.2 rfl)
    constructor
    · rintro h
      cases h
      exact ⟨ha.1, ha.2, fun j hj hp => List.mem_singleton.1 ((mem j).2 ⟨hj, hp⟩)⟩
    · rintro ⟨-, -, hu⟩
      rw [hu a ha.1 ha.2]
  | a :: b :: l, nodup, mem =>
    refine ⟨fun h => (by cases h), fun ⟨_, _, hu⟩ => ?_⟩
    have ha := (mem a).1 (by simp)
    have hb := (mem b).1 (by simp)
    have : a = b := (hu a ha.1 ha.2).trans (hu b hb.1 hb.2).symm
    simp [this] at nodup

/-- The whole token at `i`. -/
def textAt (ts : List Token) (i : Nat) : Option Stretch := ts[i]?.map fun t => (t.start, t.text)

/-- The token at `i` starts with `pre`, ends with `post` and has something between. -/
def named (ts : List Token) (i : Nat) (pre post : String) : Bool :=
  ts[i]?.any fun t => pre.toList.isPrefixOf t.text && post.toList.isSuffixOf t.text &&
    decide (pre.toList.length + post.toList.length < t.text.length)

/-- The name in the package clause, which is the first thing in a Go file. -/
def packageName (ts : List Token) : Option Stretch :=
  if At ts 0 [.word "package", .ident] then textAt ts 1 else none

theorem packageName_text {ts : List Token} {p : Stretch} (h : packageName ts = some p) :
    textAt ts 1 = some p := by
  unfold packageName at h
  split at h
  · exact h
  · cases h

/-- The value of the string literal at `i`, when it is its text and not empty. -/
def literalAt (ts : List Token) (i : Nat) : Option Stretch :=
  (ts[i]?.bind Token.plain?).filter fun p => !p.2.isEmpty

/-- The stretch stands in the file at its offset. -/
def Reads (s : List Char) (p : Stretch) : Prop :=
  ∃ pre post, s = pre ++ p.2 ++ post ∧ String.utf8Len pre = p.1

theorem textAt_reads {s : List Char} {i : Nat} {p : Stretch} (h : textAt (tokens s) i = some p) :
    Reads s p := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨pre, post, hs, ho⟩ := mem_tokens_anchor (List.mem_of_getElem? ht)
  exact ⟨pre, post, hs, ho.symm⟩

theorem literalAt_reads {s : List Char} {i : Nat} {p : Stretch}
    (h : literalAt (tokens s) i = some p) : Reads s p := by
  obtain ⟨t, ht, hp⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1
  exact plain?_anchor (List.mem_of_getElem? ht) hp

/-- One start belongs to the token at one position. -/
theorem textAt_index {s : List Char} {i j : Nat} {p q : Stretch}
    (hi : textAt (tokens s) i = some p) (hj : textAt (tokens s) j = some q) (h : p.1 = q.1) :
    i = j := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hj
  exact tokens_index ht hu h

/-- Two stretches that touch read as one. -/
theorem Reads.append {s : List Char} {o : Nat} {a b : List Char} (ha : Reads s (o, a))
    (hb : Reads s (o + String.utf8Len a, b)) : Reads s (o, a ++ b) := by
  obtain ⟨pre, post, hs, ho⟩ := ha
  obtain ⟨pre', post', hs', ho'⟩ := hb
  simp only at hs ho hs' ho'
  have hpre : pre' = pre ++ a := by
    refine utf8Len_prefix (a := pre') (b := pre ++ a) (x := b ++ post') (y := post) ?_ ?_
    · rw [← List.append_assoc, ← hs', hs]
    · rw [ho', String.utf8Len_append, ho]
  subst hpre
  refine ⟨pre, post', ?_, ho⟩
  rw [hs']
  simp
where
  utf8Len_prefix : ∀ {a b x y : List Char}, a ++ x = b ++ y → String.utf8Len a = String.utf8Len b →
      a = b
    | [], [], _, _, _, _ => rfl
    | [], c :: b, _, _, _, h => by
      have := c.utf8Size_pos
      simp at h; omega
    | c :: a, [], _, _, _, h => by
      have := c.utf8Size_pos
      simp at h; omega
    | c :: a, d :: b, x, y, e, h => by
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      simp only [String.utf8Len_cons] at h
      rw [utf8Len_prefix e (by omega)]

end Models.GoPattern
