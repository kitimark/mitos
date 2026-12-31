module

public import Std.Data.HashMap

public section

/-!
# How a value is written as bytes and read again

A `Codec` carries the proof that what it reads is what it wrote. It is made of smaller ones, so a new field needs no new proof. Each text is written
once, and then only its number: most of what a reader says are the same few names.
-/

namespace Cli
open Std

/-- What was written so far, and the texts with their numbers. -/
structure Pen where
  out : ByteArray := .empty
  texts : Array String := #[]
  ids : HashMap String Nat := ∅

def Pen.Good (p : Pen) : Prop := ∀ (s : String) (i : Nat), p.ids[s]? = some i → p.texts[i]? = some s

/-- At `i` stand these bytes. -/
def At (b : ByteArray) (i : Nat) (l : List UInt8) : Prop := l <+: b.data.toList.drop i

theorem At.left {b i l m} (h : At b i (l ++ m)) : At b i l := (List.prefix_append l m).trans h
theorem At.right {b i l m} (h : At b i (l ++ m)) : At b (i + l.length) m := by
  obtain ⟨r, h⟩ := h
  exact ⟨r, by rw [← List.drop_drop, ← h, List.append_assoc, List.drop_left]⟩
theorem At.byte {b i x l} (h : At b i (x :: l)) : ∃ hi : i < b.size, b[i] = x := by
  obtain ⟨r, h⟩ := h
  have hi : i < b.data.toList.length := Nat.lt_of_not_le fun hi => by simp [List.drop_eq_nil_of_le hi] at h
  rw [List.drop_eq_getElem_cons hi] at h
  exact ⟨by simpa using hi, (List.cons.inj h).1.symm⟩

/-- `write` appends some bytes, and `read` makes `x` of them, with all texts that were there then or came later. -/
def Reads {α : Type} (read : Array String → ByteArray → Nat → Option (α × Nat)) (x : α) (p q : Pen) : Prop :=
  q.Good ∧ p.texts.toList <+: q.texts.toList ∧ ∃ l, q.out.data.toList = p.out.data.toList ++ l ∧
    ∀ ts b i, q.texts.toList <+: ts.toList → At b i l → read ts b i = some (x, i + l.length)

structure Codec (α : Type) where
  write : α → Pen → Pen
  read : Array String → ByteArray → Nat → Option (α × Nat)
  ok : ∀ x p, p.Good → Reads read x p (write x p)

namespace Codec
variable {α β : Type}

/-! ### Numbers: seven bits in a byte, the lowest first -/

def writeNat (n : Nat) (b : ByteArray) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else writeNat (n / 128) (b.push (n % 128 + 128).toUInt8)

def readNat (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  if h : i < b.size then
    let x := b[i]
    if x < 128 then some (x.toNat, i + 1) else
      match readNat b (i + 1) with
      | some (n, j) => some (x.toNat - 128 + 128 * n, j)
      | none => none
  else none
termination_by b.size - i

private theorem small {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by simp [Nat.mod_eq_of_lt h]

theorem writeNat_ok (n : Nat) (b : ByteArray) : ∃ l, (writeNat n b).data.toList = b.data.toList ++ l ∧
    ∀ c i, At c i l → readNat c i = some (n, i + l.length) := by
  fun_induction writeNat n b with
  | case1 n b h =>
    refine ⟨[n.toUInt8], by simp, fun c i hc => ?_⟩
    obtain ⟨hi, hx⟩ := hc.byte
    have hs := small (n := n) (by omega)
    unfold readNat
    simp only [hi, hx, dite_true, UInt8.lt_iff_toNat_lt, hs]
    simp [h]
  | case2 n b h ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨(n % 128 + 128).toUInt8 :: l, by rw [h1]; simp only [ByteArray.data_push, Array.toList_push, List.append_assoc, List.singleton_append], fun c i hc => ?_⟩
    obtain ⟨hi, hx⟩ := hc.byte
    have hs := small (n := n % 128 + 128) (by omega)
    unfold readNat
    simp only [hi, hx, dite_true, UInt8.lt_iff_toNat_lt, hs, h2 c (i + 1) (hc.right (l := [_]))]
    have : ¬ n % 128 + 128 < (128 : UInt8).toNat := by simp
    simp only [this, ite_false, List.length_cons, Option.some.injEq, Prod.mk.injEq]
    omega

@[inline] def nat : Codec Nat where
  write n p := { p with out := writeNat n p.out }
  read _ b i := readNat b i
  ok n p h := by
    obtain ⟨l, h1, h2⟩ := writeNat_ok n p.out
    exact ⟨h, List.prefix_refl _, l, h1, fun _ b i _ hb => h2 b i hb⟩

/-! ### Texts -/

/-- A text where it stands. -/
def writeText (s : String) (b : ByteArray) : ByteArray := writeNat s.toUTF8.size b ++ s.toUTF8

def readText (b : ByteArray) (i : Nat) : Option (String × Nat) := do
  let (n, j) ← readNat b i
  let s ← String.fromUTF8? (b.extract j (j + n))
  return (s, j + n)

theorem extract_of_at {b : ByteArray} {i : Nat} {c : ByteArray} (h : At b i c.data.toList) : b.extract i (i + c.size) = c := by
  obtain ⟨r, h⟩ := h
  have : (b.extract i (i + c.size)).data.toList = c.data.toList := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ← h]
    rw [Nat.add_sub_cancel_left]; exact List.take_left' (by simp)
  generalize b.extract i (i + c.size) = d at this
  cases d; cases c; exact congrArg ByteArray.mk (Array.toList_inj.1 this)

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  unfold String.fromUTF8?
  rw [dite_eq_left h]; rfl

theorem writeText_ok (s : String) (b : ByteArray) : ∃ l, (writeText s b).data.toList = b.data.toList ++ l ∧
    ∀ c i, At c i l → readText c i = some (s, i + l.length) := by
  obtain ⟨l, h1, h2⟩ := writeNat_ok s.toUTF8.size b
  refine ⟨l ++ s.toUTF8.data.toList, by rw [writeText, ByteArray.data_append, Array.toList_append, h1, List.append_assoc], fun c i hc => ?_⟩
  simp only [readText, h2 c i hc.left, extract_of_at hc.right, fromUTF8?_toUTF8, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [Nat.add_assoc]

/-- The number of a text, which gets one if it is new. -/
def Pen.id (p : Pen) (s : String) : Nat × Pen :=
  match p.ids[s]? with
  | some i => (i, p)
  | none => (p.texts.size, { p with texts := p.texts.push s, ids := p.ids.insert s p.texts.size })

theorem Pen.id_ok (p : Pen) (s : String) (h : p.Good) :
    (Pen.id p s).2.Good ∧ p.texts.toList <+: (Pen.id p s).2.texts.toList ∧ (Pen.id p s).2.texts[(Pen.id p s).1]? = some s ∧ (Pen.id p s).2.out = p.out := by
  unfold Pen.id
  split
  · next i hi => exact ⟨h, List.prefix_refl _, h _ _ hi, rfl⟩
  · refine ⟨fun t i ht => ?_, by simp, by simp, rfl⟩
    simp only [HashMap.getElem?_insert, beq_iff_eq] at ht
    split at ht
    · next he => cases ht; subst he; simp
    · have := h _ _ ht
      have hi := (Array.getElem?_eq_some_iff.1 this).1
      simp only [Array.getElem?_push]
      split
      · omega
      · exact this

@[inline] def text : Codec String where
  write s p := let (i, p) := Pen.id p s; nat.write i p
  read ts b i := match readNat b i with
    | some (n, j) => match ts[n]? with
      | some s => some (s, j)
      | none => none
    | none => none
  ok s p h := by
    obtain ⟨h1, h2, h3, h4⟩ := Pen.id_ok p s h
    obtain ⟨g1, g2, l, g3, g4⟩ := nat.ok (Pen.id p s).1 _ h1
    refine ⟨g1, h2.trans g2, l, by rw [← h4]; exact g3, fun ts b i ht hb => ?_⟩
    have ht' : ts[(Pen.id p s).1]? = some s := by
      obtain ⟨r, hr⟩ := g2.trans ht
      rw [← Array.getElem?_toList] at h3 ⊢
      rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h3).1]; exact h3
    have := g4 ts b i ht hb
    simp only [nat] at this
    simp [this, ht']

/-! ### Values of more than one part -/

@[inline] def pair (a : Codec α) (c : Codec β) : Codec (α × β) where
  write x p := c.write x.2 (a.write x.1 p)
  read ts b i := match a.read ts b i with
    | some (x, j) => match c.read ts b j with
      | some (y, k) => some ((x, y), k)
      | none => none
    | none => none
  ok x p h := by
    obtain ⟨g, h1, l, h2, h3⟩ := a.ok x.1 p h
    obtain ⟨g', h1', l', h2', h3'⟩ := c.ok x.2 _ g
    refine ⟨g', h1.trans h1', l ++ l', by rw [h2', h2, List.append_assoc], fun ts b i ht hb => ?_⟩
    simp [h3 ts b i (h1'.trans ht) hb.left, h3' ts b _ ht hb.right, Nat.add_assoc]

/-- One of two, with a byte that says which. -/
@[inline] def either (a : Codec α) (c : Codec β) : Codec (α ⊕ β) where
  write x p := match x with
    | .inl x => a.write x { p with out := p.out.push 0 }
    | .inr x => c.write x { p with out := p.out.push 1 }
  read ts b i := if h : i < b.size then
      if b[i] == 0 then match a.read ts b (i + 1) with
        | some (x, j) => some (.inl x, j)
        | none => none
      else match c.read ts b (i + 1) with
        | some (x, j) => some (.inr x, j)
        | none => none
    else none
  ok x p h := by
    cases x with
    | inl x =>
      obtain ⟨g, h1, l, h2, h3⟩ := a.ok x { p with out := p.out.push 0 } h
      refine ⟨g, h1, 0 :: l, by simp [h2], fun ts b i ht hb => ?_⟩
      obtain ⟨hi, hx⟩ := hb.byte
      simp [hi, hx, h3 ts b (i + 1) ht (hb.right (l := [0])), Nat.add_assoc, Nat.add_comm 1]
    | inr x =>
      obtain ⟨g, h1, l, h2, h3⟩ := c.ok x { p with out := p.out.push 1 } h
      refine ⟨g, h1, 1 :: l, by simp [h2], fun ts b i ht hb => ?_⟩
      obtain ⟨hi, hx⟩ := hb.byte
      simp [hi, hx, h3 ts b (i + 1) ht (hb.right (l := [1])), Nat.add_assoc, Nat.add_comm 1]

/-- A value that is made of another one. -/
@[inline] def of (c : Codec α) (to : β → α) (back : α → β) (h : ∀ x, back (to x) = x) : Codec β where
  write x p := c.write (to x) p
  read ts b i := match c.read ts b i with
    | some (x, j) => some (back x, j)
    | none => none
  ok x p hp := by
    obtain ⟨g, h1, l, h2, h3⟩ := c.ok (to x) p hp
    exact ⟨g, h1, l, h2, fun ts b i ht hb => by simp [h3 ts b i ht hb, h]⟩

@[inline] def unit : Codec Unit where
  write _ p := p
  read _ _ i := some ((), i)
  ok _ p h := ⟨h, List.prefix_refl _, [], by simp, fun _ _ _ _ _ => rfl⟩

@[inline] def bool : Codec Bool := (either unit unit).of (fun b => if b then .inr () else .inl ()) (fun | .inl _ => false | .inr _ => true) (by intro b; cases b <;> rfl)

@[inline] def option (c : Codec α) : Codec (Option α) :=
  (either unit c).of (fun | none => .inl () | some x => .inr x) (fun | .inl _ => none | .inr x => some x) (by intro x; cases x <;> rfl)

/-- Some values after each other, as in `read`. -/
@[specialize] def many (read : ByteArray → Nat → Option (α × Nat)) (b : ByteArray) : Nat → Nat → List α → Option (List α × Nat)
  | 0, i, out => some (out.reverse, i)
  | n + 1, i, out => match read b i with
    | some (x, j) => many read b n j (x :: out)
    | none => none

@[inline] def list (c : Codec α) : Codec (List α) where
  write xs p := xs.foldl (fun p x => c.write x p) (nat.write xs.length p)
  read ts b i := match readNat b i with
    | some (n, j) => many (c.read ts) b n j []
    | none => none
  ok xs p h := by
    obtain ⟨g, h1, l, h2, h3⟩ := nat.ok xs.length p h
    suffices ∀ (xs : List α) (p : Pen) (out : List α), p.Good → Reads (fun ts b i => many (c.read ts) b xs.length i out) (out.reverse ++ xs) p (xs.foldl (fun p x => c.write x p) p) by
      obtain ⟨g', h1', l', h2', h3'⟩ := this xs _ [] g
      refine ⟨g', h1.trans h1', l ++ l', by rw [h2', h2, List.append_assoc], fun ts b i ht hb => ?_⟩
      have := h3 ts b i (h1'.trans ht) hb.left
      simp only [nat] at this
      simpa [this, Nat.add_assoc] using h3' ts b _ ht hb.right
    clear h1 h2 h3 g h l p xs
    intro xs
    induction xs with
    | nil => exact fun p out h => ⟨h, List.prefix_refl _, [], by simp, fun _ _ _ _ _ => by simp [many]⟩
    | cons x xs ih =>
      intro p out h
      obtain ⟨g, h1, l, h2, h3⟩ := c.ok x p h
      obtain ⟨g', h1', l', h2', h3'⟩ := ih _ (x :: out) g
      refine ⟨g', h1.trans h1', l ++ l', by rw [List.foldl_cons, h2', h2, List.append_assoc], fun ts b i ht hb => ?_⟩
      simp only [List.length_cons, many, h3 ts b i (h1'.trans ht) hb.left]
      simpa [Nat.add_assoc] using h3' ts b _ ht hb.right

/-! ### A whole file: the texts, and then the value -/

def encode (c : Codec α) (x : α) : ByteArray :=
  let p := c.write x {}
  p.texts.foldl (fun b s => writeText s b) (writeNat p.texts.size .empty) ++ p.out

def decode (c : Codec α) (b : ByteArray) : Option α := do
  let (n, i) ← readNat b 0
  let (ts, j) ← many readText b n i []
  let (x, k) ← c.read ts.toArray b j
  -- Something else behind it would say that this is another file.
  if k == b.size then some x else none

private theorem texts_ok : ∀ (xs : List String) (b : ByteArray) (out : List String), ∃ l, (xs.foldl (fun b s => writeText s b) b).data.toList = b.data.toList ++ l ∧
    ∀ c i, At c i l → many readText c xs.length i out = some (out.reverse ++ xs, i + l.length)
  | [], b, out => ⟨[], by simp, fun c i _ => by simp [many]⟩
  | x :: xs, b, out => by
    obtain ⟨l, h1, h2⟩ := writeText_ok x b
    obtain ⟨l', h1', h2'⟩ := texts_ok xs (writeText x b) (x :: out)
    refine ⟨l ++ l', by rw [List.foldl_cons, h1', h1, List.append_assoc], fun c i hc => ?_⟩
    simp only [List.length_cons, many, h2 c i hc.left]
    simpa [Nat.add_assoc] using h2' c _ hc.right

/-- **What was written is read back**, whatever it is and however long. -/
theorem decode_encode (c : Codec α) (x : α) : decode c (encode c x) = some x := by
  obtain ⟨-, -, l, h1, h2⟩ := c.ok x {} (by intro s i h; simp at h)
  simp only [encode]
  generalize c.write x {} = p at h1 h2
  obtain ⟨m, g1, g2⟩ := writeNat_ok p.texts.size .empty
  obtain ⟨k, f1, f2⟩ := texts_ok p.texts.toList (writeNat p.texts.size .empty) []
  rw [Array.foldl_toList] at f1
  generalize hb : (p.texts.foldl (fun b s => writeText s b) (writeNat p.texts.size .empty) ++ p.out) = b
  have hb : b.data.toList = m ++ (k ++ l) := by
    rw [← hb]; simp only [ByteArray.data_append, Array.toList_append, f1, g1, h1]; simp
  have ha : At b 0 (m ++ (k ++ l)) := ⟨[], by simp [hb]⟩
  have hn := g2 b 0 ha.left
  have ht := f2 b _ ha.right.left
  have hx := h2 p.texts b _ (List.prefix_refl _) ha.right.right
  rw [Array.length_toList] at ht
  have hs : b.size = m.length + (k.length + l.length) := by
    have := congrArg List.length hb; simpa using this
  simp only [decode, hn, Option.bind_eq_bind, Option.bind_some, ht, List.reverse_nil, List.nil_append, Array.toArray_toList, hx]
  simp [hs]; omega

/-- info: 'Cli.Codec.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_encode

end Codec
end Cli
