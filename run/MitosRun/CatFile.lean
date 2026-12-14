module

@[expose] public section

/-!
`run/MitosRun/CatFile.lean`: what git's batch reader of objects prints (`readBlobs`), read back. For each object ID it
reads on its standard input, git prints a record `<oid> blob <size>\n<bytes>\n`, or a line that
says the object is missing or names another type. `parseBatch` reads the records of the object IDs
it was asked for, in order, and refuses anything else. `parseBatch_renderBatch` proves it reads
back the bytes that `renderBatch` writes.
-/

namespace MitosRun

/-- The line feed that ends a record's header and its bytes. -/
def lf : UInt8 := 10

/-- `n` in decimal, as ASCII bytes: the size field of a record's header. -/
def decBytes (n : Nat) : ByteArray :=
  ((Nat.toDigits 10 n).map fun c => c.toNat.toUInt8).toByteArray

/-- Whether `b` is an ASCII decimal digit. -/
def isDigitByte (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- The number that ASCII decimal digits spell. -/
def ofDigitBytes (l : List UInt8) : Nat :=
  l.foldl (fun n b => 10 * n + (b.toNat - 48)) 0

/-- What a record's header starts with: the object ID, then the type `blob`. -/
def headPrefix (oid : String) : ByteArray := (oid ++ " blob ").toUTF8

/-- The record git prints for the blob `oid` with the bytes `body`. -/
def renderRecord (oid : String) (body : ByteArray) : ByteArray :=
  headPrefix oid ++ decBytes body.size ++ [lf].toByteArray ++ body ++ [lf].toByteArray

/-- The records of `rs`, in order: what git's batch reader prints for their object IDs. -/
def renderBatch : List (String × ByteArray) → ByteArray
  | [] => ByteArray.empty
  | r :: rs => renderRecord r.1 r.2 ++ renderBatch rs

/-- The first line feed at or after `i` in `buf`, or `buf.size` when there is none. -/
def lfFrom (buf : ByteArray) (i : Nat) : Nat :=
  if h : i < buf.size then
    if buf[i] = lf then i else lfFrom buf (i + 1)
  else buf.size
termination_by buf.size - i

/-- The text of the line that starts at `i`, for a refusal. -/
def lineAt (buf : ByteArray) (i : Nat) : String :=
  String.fromUTF8? (buf.extract i (min (lfFrom buf i) (i + 200))) |>.getD "(not UTF-8)"

/-- The record of the blob `oid` at `pos` in `buf`: its bytes and where the next record starts. A
header that is not `<oid> blob <size>`, or bytes that do not end with a line feed, are refused. -/
def readRecord (oid : String) (buf : ByteArray) (pos : Nat) : Except String (ByteArray × Nat) :=
  let p := headPrefix oid
  let q := pos + p.size
  let e := lfFrom buf q
  let digits := (buf.extract q e).data.toList
  if buf.extract pos q = p ∧ e < buf.size ∧ digits ≠ [] ∧ digits.all isDigitByte then
    let s := e + 1
    let n := ofDigitBytes digits
    if h : s + n < buf.size then
      if buf[s + n] = lf then .ok (buf.extract s (s + n), s + n + 1)
      else .error s!"the record of {oid} does not end with a line feed"
    else .error s!"the record of {oid} is cut short"
  else .error s!"asked for {oid}, git printed: {lineAt buf pos}"

/-- The bytes of the blobs `oids`, in order, read from `buf` from `pos`; `acc` holds those read
before. Bytes after the last record are refused. -/
def parseBatchFrom (buf : ByteArray) : List String → Nat → Array ByteArray →
    Except String (List ByteArray)
  | [], pos, acc =>
    if pos = buf.size then .ok acc.toList else .error "git printed more records than asked for"
  | oid :: os, pos, acc =>
    match readRecord oid buf pos with
    | .ok (b, next) => parseBatchFrom buf os next (acc.push b)
    | .error e => .error e

/-- The bytes of the blobs `oids`, in order, from what git's batch reader printed for them. -/
def parseBatch (oids : List String) (buf : ByteArray) : Except String (List ByteArray) :=
  parseBatchFrom buf oids 0 #[]

/-! ## Reading back what is rendered -/

theorem size_decBytes_pos (n : Nat) : 0 < (decBytes n).size := by
  simp [decBytes, List.size_toByteArray, Nat.toDigits_ne_nil, List.length_pos_iff]

theorem lfFrom_eq {buf : ByteArray} {i : Nat} (k : Nat)
    (hk : ∀ j (h : i + j < buf.size), j < k → buf[i + j] ≠ lf)
    (hlt : i + k < buf.size) (hlf : buf[i + k] = lf) : lfFrom buf i = i + k := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero] at hlt hlf ⊢
    rw [lfFrom, dite_eq_left hlt, ite_eq_left hlf]
  | succ k ih =>
    have h0 : i < buf.size := by omega
    have hne : buf[i] ≠ lf := by simpa using hk 0 (by simpa using h0) (by omega)
    rw [lfFrom, dite_eq_left h0, ite_eq_right hne]
    have := ih (i := i + 1) (fun j h hj => by
        have := hk (j + 1) (by omega) (by omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hlf)
    omega

private theorem digit_of_mem {c : Char} (h : c ∈ Nat.toDigits 10 n) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨h1, h2⟩ := this
  rw [ge_iff_le, UInt32.le_iff_toNat_le] at h1
  rw [UInt32.le_iff_toNat_le] at h2
  simp only [Char.toNat]
  exact ⟨by simpa using h1, by simpa using h2⟩

theorem isDigitByte_of_mem {c : Char} (h : c ∈ Nat.toDigits 10 n) :
    isDigitByte c.toNat.toUInt8 = true := by
  have := digit_of_mem h
  simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.toNat < 256)]
  omega

theorem ofDigitBytes_decBytes (n : Nat) : ofDigitBytes (decBytes n).data.toList = n := by
  have key : ∀ (l : List Char) (a : Nat), (∀ c ∈ l, c.toNat < 256) →
      (l.map fun c => c.toNat.toUInt8).foldl (fun n b => 10 * n + (b.toNat - 48)) a =
        Nat.ofDigitChars 10 l a := by
    intro l
    induction l with
    | nil => simp
    | cons c cs ih =>
      intro a hl
      simp only [List.map_cons, List.foldl_cons, Nat.ofDigitChars_cons]
      rw [ih _ (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
      simp [Nat.toUInt8, Nat.mod_eq_of_lt (hl c (List.mem_cons_self))]
  simp only [ofDigitBytes, decBytes, List.toList_data_toByteArray]
  rw [key _ _ (fun c hc => by have := digit_of_mem hc; omega)]
  exact Nat.ofDigitChars_ten_toDigits

private theorem get_mid {a b c : ByteArray} (i : Nat) (h : i < (a ++ b ++ c).size)
    (h1 : a.size ≤ i) (h2 : i < a.size + b.size) : (a ++ b ++ c)[i] = b[i - a.size] := by
  rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right h1]

private theorem extract_mid {a b c : ByteArray} :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  have := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
  rw [Nat.add_zero] at this
  rw [ByteArray.append_assoc, this]
  exact ByteArray.extract_append_eq_left rfl

private theorem mem_decBytes {n : Nat} {j : Nat} (h : j < (decBytes n).size) :
    isDigitByte (decBytes n)[j] = true := by
  simp only [decBytes, List.getElem_toByteArray, List.getElem_map]
  exact isDigitByte_of_mem (List.getElem_mem _)

private theorem isDigitByte_lf : isDigitByte lf = false := by decide

/-- The record of `oid` with the bytes `body`, between any bytes before and after it, reads back
as `body`, and the next record starts right after it. -/
theorem readRecord_render (oid : String) (body pre rest : ByteArray) :
    readRecord oid (pre ++ renderRecord oid body ++ rest) pre.size =
      .ok (body, pre.size + (renderRecord oid body).size) := by
  generalize hbuf : pre ++ renderRecord oid body ++ rest = buf
  let P := headPrefix oid
  let D := decBytes body.size
  let L := [lf].toByteArray
  have hL : L.size = 1 := rfl
  have hR : (renderRecord oid body).size = P.size + D.size + 1 + body.size + 1 := by
    simp only [renderRecord, ByteArray.size_append, P, D, hL.symm.trans rfl]; rfl
  have hsize : buf.size = pre.size + P.size + D.size + 1 + body.size + 1 + rest.size := by
    subst hbuf; simp only [ByteArray.size_append, hR]; omega
  have f1 : buf.extract pre.size (pre.size + P.size) = P := by
    have : buf = pre ++ P ++ (D ++ L ++ body ++ L ++ rest) := by
      subst hbuf; simp only [renderRecord, ByteArray.append_assoc, P, D, L]
    subst this; exact extract_mid
  have f2 : lfFrom buf (pre.size + P.size) = pre.size + P.size + D.size := by
    have hb : buf = (pre ++ P) ++ D ++ (L ++ body ++ L ++ rest) := by
      subst hbuf; simp only [renderRecord, ByteArray.append_assoc, P, D, L]
    have hb' : buf = (pre ++ P ++ D) ++ L ++ (body ++ L ++ rest) := by
      subst hbuf; simp only [renderRecord, ByteArray.append_assoc, P, D, L]
    refine lfFrom_eq D.size (fun j h hj => ?_) (by omega) ?_
    · have hm : buf[pre.size + P.size + j] = D[j] := by
        subst hb
        rw [get_mid _ _ (by simp [ByteArray.size_append]) (by simp [ByteArray.size_append]; omega)]
        simp [ByteArray.size_append]
      rw [hm]; intro he
      have := mem_decBytes (n := body.size) hj
      simp only [D] at he; rw [he, isDigitByte_lf] at this; exact Bool.false_ne_true this
    · subst hb'
      rw [get_mid _ _ (by simp [ByteArray.size_append]) (by simp [ByteArray.size_append, hL])]
      simp [ByteArray.size_append, L, lf]
  have f3 : buf.extract (pre.size + P.size) (pre.size + P.size + D.size) = D := by
    have : buf = (pre ++ P) ++ D ++ (L ++ body ++ L ++ rest) := by
      subst hbuf; simp only [renderRecord, ByteArray.append_assoc, P, D, L]
    subst this; simpa [ByteArray.size_append] using extract_mid (a := pre ++ P) (b := D)
  have f6 : buf[pre.size + P.size + D.size + 1 + body.size]'(by omega) = lf := by
    have : buf = (pre ++ P ++ D ++ L ++ body) ++ L ++ rest := by
      subst hbuf; simp only [renderRecord, ByteArray.append_assoc, P, D, L]
    subst this
    rw [get_mid _ _ (by simp [ByteArray.size_append, hL]) (by simp [ByteArray.size_append, hL])]
    simp [ByteArray.size_append, L]
  have f7 : buf.extract (pre.size + P.size + D.size + 1)
      (pre.size + P.size + D.size + 1 + body.size) = body := by
    have : buf = (pre ++ P ++ D ++ L) ++ body ++ (L ++ rest) := by
      subst hbuf; simp only [renderRecord, ByteArray.append_assoc, P, D, L]
    subst this; simpa [ByteArray.size_append, hL] using extract_mid (a := pre ++ P ++ D ++ L)
  have hdig : D.data.toList.all isDigitByte = true := by
    rw [List.all_eq_true]; intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have := mem_decBytes (n := body.size) (j := j) (by simpa using hj)
    simpa [ByteArray.getElem_eq_getElem_data] using this
  have hne : D.data.toList ≠ [] := by
    have := size_decBytes_pos body.size
    rw [Ne, List.eq_nil_iff_length_eq_zero, Array.length_toList, ByteArray.size_data]
    exact Nat.pos_iff_ne_zero.mp this
  have hval : ofDigitBytes D.data.toList = body.size := ofDigitBytes_decBytes _
  unfold readRecord
  simp only [show headPrefix oid = P from rfl]
  simp only [f2, f3, hval]
  rw [ite_eq_left ⟨f1, by omega, hne, hdig⟩, dite_eq_left (by omega), ite_eq_left f6, f7, hR]
  congr 2; omega

theorem parseBatchFrom_render (rs : List (String × ByteArray)) (pre : ByteArray)
    (acc : Array ByteArray) :
    parseBatchFrom (pre ++ renderBatch rs) (rs.map (·.1)) pre.size acc =
      .ok (acc.toList ++ rs.map (·.2)) := by
  induction rs generalizing pre acc with
  | nil => simp [parseBatchFrom, renderBatch, ByteArray.append_empty]
  | cons r rs ih =>
    have hb : pre ++ renderBatch (r :: rs) = pre ++ renderRecord r.1 r.2 ++ renderBatch rs := by
      simp [renderBatch, ByteArray.append_assoc]
    simp only [List.map_cons, parseBatchFrom, hb, readRecord_render]
    have := ih (pre ++ renderRecord r.1 r.2) (acc.push r.2)
    rw [ByteArray.size_append] at this
    rw [this]; simp

/-- `parseBatch` reads back the bytes of the records `renderBatch` writes, in order. -/
theorem parseBatch_renderBatch (rs : List (String × ByteArray)) :
    parseBatch (rs.map (·.1)) (renderBatch rs) = .ok (rs.map (·.2)) := by
  have := parseBatchFrom_render rs ByteArray.empty #[]
  simpa [parseBatch, ByteArray.empty_append] using this

theorem parseBatchFrom_length {buf : ByteArray} {oids : List String} {pos : Nat}
    {acc : Array ByteArray} {bs : List ByteArray} (h : parseBatchFrom buf oids pos acc = .ok bs) :
    bs.length = acc.size + oids.length := by
  induction oids generalizing pos acc with
  | nil =>
    simp only [parseBatchFrom] at h
    split at h
    · cases h; simp
    · cases h
  | cons oid os ih =>
    simp only [parseBatchFrom] at h
    split at h
    · have := ih h; simp at this ⊢; omega
    · cases h

/-- What `parseBatch` reads holds one blob for each object ID asked for. -/
theorem parseBatch_length {oids : List String} {buf : ByteArray} {bs : List ByteArray}
    (h : parseBatch oids buf = .ok bs) : bs.length = oids.length := by
  simpa using parseBatchFrom_length h

end MitosRun
