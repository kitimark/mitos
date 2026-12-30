import Fmt.Table
/-! What `encode` writes, `decode` reads back; and a file that is cut, or with one byte changed after the head, is refused. -/
namespace Fmt

/-- The bytes `l` stand at position `p`. -/
def Has (b : ByteArray) (p : Nat) (l : List UInt8) : Prop := ∃ s, b.data.toList.drop p = l ++ s

variable {b : ByteArray}

theorem Has.append {p : Nat} {l m : List UInt8} (h : Has b p (l ++ m)) : Has b p l ∧ Has b (p + l.length) m := by
  obtain ⟨s, h⟩ := h
  refine ⟨⟨m ++ s, by simp [h]⟩, s, ?_⟩
  rw [← List.drop_drop, h]; simp

theorem Has.cons {p : Nat} {x : UInt8} {l : List UInt8} (h : Has b p (x :: l)) : ∃ hp : p < b.size, b[p] = x ∧ Has b (p + 1) l := by
  obtain ⟨s, h⟩ := h
  have hp : p < b.data.toList.length := by
    apply Classical.byContradiction; intro hn
    rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  refine ⟨by simpa using hp, ?_, s, ?_⟩
  · rw [List.drop_eq_getElem_cons hp] at h
    simp only [List.cons_append, List.cons.injEq] at h
    simpa [ByteArray.getElem_eq_getElem_data] using h.1
  · rw [← List.drop_drop, h]; simp

theorem Has.le {p : Nat} {l : List UInt8} (h : Has b p l) (hp : p ≤ b.size) : p + l.length ≤ b.size := by
  obtain ⟨s, h⟩ := h
  have := congrArg List.length h
  simp at this hp ⊢; omega

/-- `g` reads what `f` wrote, wherever it stands. -/
def Reads {α : Type} (b : ByteArray) (g : Get α) (l : List UInt8) (a : α) : Prop := ∀ p, p ≤ b.size → Has b p l → g p = some (a, p + l.length)

theorem getVar_put (n : Nat) : Reads b (getVar b) (putVar n) n := by
  intro p _ h
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
  unfold putVar at h ⊢
  split at h
  · next hn =>
    obtain ⟨hp, he, _⟩ := h.cons
    have : b[p].toNat = n := by rw [he]; simp; omega
    unfold getVar; simp [hp, this, hn]
  · next hn =>
    obtain ⟨hp, he, ht⟩ := h.cons
    have hx : b[p].toNat = n % 128 + 128 := by rw [he]; simp; omega
    have := ih (n / 128) (by omega) (p + 1) (by omega) ht
    unfold getVar
    simp only [hp, dite_true, hx, this, show ¬ n % 128 + 128 < 128 by omega, ite_false]
    rw [ite_eq_right hn, List.length_cons, show n % 128 + 128 - 128 + 128 * (n / 128) = n by omega, Nat.add_assoc, Nat.add_comm 1]

theorem Reads.then {α β : Type} {g : Get α} {f : α → Get β} {l m : List UInt8} {a : α} {c : β}
    (h : Reads b g l a) (k : Reads b (f a) m c) : Reads b (andThen g f) (l ++ m) c := by
  intro p hp hh
  have ⟨h1, h2⟩ := hh.append
  simp only [andThen, h p hp h1, k _ (h1.le hp) h2, List.length_append, Nat.add_assoc]

theorem Reads.done {α : Type} (a : α) : Reads b (pure' a) [] a := fun _ _ _ => rfl

theorem Reads.last {α β : Type} {g : Get α} {f : α → Get β} {l : List UInt8} {a : α} {c : β}
    (h : Reads b g l a) (k : Reads b (f a) [] c) : Reads b (andThen g f) l c := by
  simpa using h.then k

theorem getMany_put {α : Type} {g : Get α} {f : α → List UInt8} (as : List α) (h : ∀ a ∈ as, Reads b g (f a) a) (out : Array α) :
    Reads b (getMany g as.length out) (as.flatMap f) (out ++ as.toArray) := by
  induction as generalizing out with
  | nil => intro p _ _; simp [getMany]
  | cons a as ih =>
    intro p hp hh
    rw [List.flatMap_cons] at hh ⊢
    have ⟨h1, h2⟩ := hh.append
    simp only [List.length_cons, getMany, h a (by simp) p hp h1]
    rw [ih (fun a ha => h a (by simp [ha])) _ _ (h1.le hp) h2]
    simp [Nat.add_assoc]

theorem getText_put (s : String) : Reads b (getText b) (putText s) s := by
  intro p hp h
  have ⟨h1, h2⟩ := h.append
  have hn : s.toByteArray.data.toList.length = s.toByteArray.size := by simp
  have hle := h2.le (h1.le hp)
  rw [hn] at hle
  have he : b.extract (p + (putVar s.toByteArray.size).length) (p + (putVar s.toByteArray.size).length + s.toByteArray.size) = s.toByteArray := by
    obtain ⟨r, h2⟩ := h2
    apply ByteArray.ext; apply Array.toList_inj.1
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, h2, Nat.add_sub_cancel_left, ← hn, List.take_left']
    rfl
  have hs : String.fromUTF8? s.toByteArray = some s := by
    simp only [String.fromUTF8?]
    rw [dite_eq_left (by simpa [ByteArray.validateUTF8_eq_true_iff] using s.isValidUTF8)]
    rfl
  simp only [getText, andThen, getVar_put _ p hp h1, hle, ite_true, he, hs]
  simp [putText, hn, Nat.add_assoc]

section
variable {t : List String}

theorem getStr_put {s : String} (h : s ∈ t) : Reads b (getStr b t.toArray) (putStr t s) s := by
  refine (getVar_put _).last fun p _ _ => ?_
  have : t.toArray[t.idxOf s]? = some s := by
    have hi := List.idxOf_lt_length_iff.2 h
    simp [List.getElem?_eq_getElem hi]
  simp [this]

theorem getBool_put (x : Bool) : Reads b (getBool b) (putBool x) x := by
  refine (getVar_put _).last fun p _ _ => ?_
  cases x <;> rfl

theorem getOpt_put {α : Type} {g : Get α} {f : α → List UInt8} (o : Option α) (h : ∀ a ∈ o, Reads b g (f a) a) :
    Reads b (getOpt b g) (putOpt f o) o := by
  cases o with
  | none => exact (getVar_put _).last (.done _)
  | some a => exact (getVar_put _).then ((h a rfl).last (.done _))

theorem getList_put {l : List String} (h : ∀ s ∈ l, s ∈ t) : Reads b (getList b t.toArray) (putList t l) l :=
  (getVar_put _).then ((getMany_put l (fun s hs => getStr_put (h s hs)) #[]).last (by simpa using Reads.done l))

theorem getSide_put (x : Side) (h : ∀ s ∈ x.names, s ∈ t) : Reads b (getSide b t.toArray) (putSide t x) x := by
  cases x with
  | any => exact (getVar_put _).last (.done _)
  | name s => exact (getVar_put _).then ((getStr_put (h s (by simp [Side.names]))).last (.done _))
  | group s => exact (getVar_put _).then ((getStr_put (h s (by simp [Side.names]))).last (.done _))

theorem getSpan_put (x : String × Nat × Nat × String) (h1 : x.1 ∈ t) (h2 : x.2.2.2 ∈ t) : Reads b (getSpan b t.toArray) (putSpan t x) x :=
  (getStr_put h1).then ((getVar_put _).then ((getVar_put _).then ((getStr_put h2).last (.done _))))

theorem getRow_put (r : Row) (h : ∀ s ∈ r.names, s ∈ t) : Reads b (getRow b t.toArray) (putRow t r) r := by
  cases r with
  | link u r x y f n =>
    simp only [Row.names, List.forall_mem_cons] at h
    exact (getVar_put 1).then ((getStr_put h.1).then ((getStr_put h.2.1).then ((getStr_put h.2.2.1).then ((getStr_put h.2.2.2.1).then
      ((getStr_put h.2.2.2.2.1).then ((getVar_put n).last (.done _)))))))
  | hole u r x y w =>
    have hh := fun s hs => h s hs
    simp only [Row.names, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hh
    exact (getVar_put 2).then ((getStr_put (hh u (by simp))).then ((getStr_put (hh r (by simp))).then
      ((getSide_put x fun s hs => hh s (.inl (.inr hs))).then ((getSide_put y fun s hs => hh s (.inr hs)).then ((getStr_put (hh w (by simp))).last (.done _))))))
  | read u r w =>
    simp only [Row.names, List.forall_mem_cons] at h
    exact (getVar_put 3).then ((getStr_put h.1).then ((getStr_put h.2.1).then ((getStr_put h.2.2.1).last (.done _))))
  | name u r n f o g s =>
    refine (getVar_put 4).then ((getStr_put (h u (by simp [Row.names]))).then ((getStr_put (h r (by simp [Row.names]))).then
      ((getStr_put (h n (by simp [Row.names]))).then ((getOpt_put f fun a ha => getStr_put (h a ?_)).then ((getOpt_put o fun a ha => getStr_put (h a ?_)).then
      ((getBool_put g).then ((getOpt_put s fun a ha => getSpan_put a (h _ ?_) (h _ ?_)).last (.done _))))))))
    · simp only [Option.mem_def] at ha; simp [Row.names, ha]
    · simp only [Option.mem_def] at ha; simp [Row.names, ha]
    · simp only [Option.mem_def] at ha; simp [Row.names, ha]
    · simp only [Option.mem_def] at ha; simp [Row.names, ha]
  | group n o u f ns w r l =>
    refine (getVar_put 5).then ((getStr_put (h n (by simp [Row.names]))).then ((getOpt_put o fun a ha => getStr_put (h a ?_)).then
      ((getList_put fun s hs => h s (by simp [Row.names, hs])).then ((getOpt_put f fun a ha => getList_put fun s hs => h s ?_).then
      ((getOpt_put ns fun a ha => getList_put fun s hs => h s ?_).then ((getOpt_put w fun a ha => getList_put fun s hs => h s ?_).then
      ((getBool_put r).then ((getBool_put l).last (.done _)))))))))
    · simp only [Option.mem_def] at ha; simp [Row.names, ha]
    · simp only [Option.mem_def] at ha; simp [Row.names, ha, hs]
    · simp only [Option.mem_def] at ha; simp [Row.names, ha, hs]
    · simp only [Option.mem_def] at ha; simp [Row.names, ha, hs]
  | apart w ns =>
    simp only [Row.names, List.forall_mem_cons] at h
    exact (getVar_put 6).then ((getStr_put h.1).then ((getList_put h.2).last (.done _)))
  | call j => exact (getVar_put 7).then ((getStr_put (h j (by simp [Row.names]))).last (.done _))
  | lostCall x w =>
    simp only [Row.names, List.forall_mem_cons] at h
    exact (getVar_put 8).then ((getStr_put h.1).then ((getStr_put h.2.1).last (.done _)))
end

/-! ### The head -/

theorem sumFrom_eq (p : Nat) (h : UInt32) : sumFrom b p h = fold h (b.data.toList.drop p) := by
  fun_induction sumFrom b p h with
  | case1 p h hp ih =>
    have hp' : p < b.data.toList.length := by simpa using hp
    rw [ih, List.drop_eq_getElem_cons hp']
    simp [fold, ByteArray.getElem_eq_getElem_data]
  | case2 p h hp => rw [List.drop_eq_nil_of_le (by simp at hp ⊢; omega)]; rfl

theorem le4_get {p n : Nat} (hn : n < 4294967296) (h : Has b p (le4 n)) (hs : p + 4 ≤ b.size) : getLe4 b p hs = n := by
  obtain ⟨_, h0, h⟩ := h.cons
  obtain ⟨_, h1, h⟩ := h.cons
  obtain ⟨_, h2, h⟩ := h.cons
  obtain ⟨_, h3, h⟩ := h.cons
  simp only [getLe4]
  rw [h0, h1, show b[p+2] = _ from h2, show b[p+3] = _ from h3]
  simp
  omega

/-- **What was written is what is read.** `t` is any table that has each name of the rows. The limit is 4 GB, the four bytes of the size. -/
theorem decode_encode (t : List String) (rows : List Row) (ht : ∀ r ∈ rows, ∀ s ∈ r.names, s ∈ t) (hs : (encode t rows).length < 4294967296) :
    decode (encode t rows).toByteArray = some rows.toArray := by
  generalize hb : (encode t rows).toByteArray = b
  have hd : b.data.toList = encode t rows := by rw [← hb]; simp
  have hz : b.size = (body t rows).length + 12 := by rw [← hb]; simp [encode, le4]
  have hl : (body t rows).length + 12 < 4294967296 := by simpa [encode, le4] using hs
  have h0 : Has b 0 (encode t rows) := ⟨[], by simp [hd]⟩
  have ⟨hv, h⟩ := h0.append
  have ⟨hn, h⟩ := h.append
  have ⟨hf, hbody⟩ := h.append
  obtain ⟨_, a0, hv⟩ := hv.cons
  obtain ⟨_, a1, hv⟩ := hv.cons
  obtain ⟨_, a2, hv⟩ := hv.cons
  obtain ⟨_, a3, _⟩ := hv.cons
  simp only [List.length_cons, List.length_nil, le4] at hn hf hbody
  have h4 := le4_get (b := b) hl hn (by omega)
  have hsum : sumFrom b 12 2166136261 = fold 2166136261 (body t rows) := by
    rw [sumFrom_eq, hd]; congr 1
  have h8 := le4_get (b := b) (by exact UInt32.toNat_lt _) hf (by omega)
  have hpay : payload b = some rows.toArray := by
    have ⟨g1, h⟩ := hbody.append
    have ⟨g2, h⟩ := h.append
    have ⟨g3, g4⟩ := h.append
    have e1 := getVar_put _ _ (by omega) g1
    have l1 := g1.le (by omega)
    have e2 := getMany_put (b := b) t (fun s _ => getText_put s) #[] _ l1 g2
    have l2 := g2.le l1
    have e3 := getVar_put _ _ l2 g3
    have l3 := g3.le l2
    have e4 := getMany_put (b := b) rows (fun r hr => getRow_put r (ht r hr)) #[] _ l3 g4
    simp only [Array.empty_append] at e2 e4
    simp only [Nat.zero_add, Nat.reduceAdd] at e1 e2 e3 e4
    simp only [payload, e1, e2, e3, e4]
    rw [ite_eq_left]
    rw [hz]; simp [body]; omega
  unfold decode
  rw [dite_eq_left (by omega), ite_eq_left ⟨a0, a1, a2, a3, by rw [h4, hz], by rw [h8, hsum]⟩, hpay]

/-- A file that reads says its own size. -/
theorem decode_size {b : ByteArray} {rows : Array Row} (h : decode b = some rows) : ∃ hs : 12 ≤ b.size, getLe4 b 4 (by omega) = b.size := by
  unfold decode at h
  split at h
  · next hs => split at h
               · next hc => exact ⟨hs, hc.2.2.2.2.1⟩
               · cases h
  · cases h

/-- **Half of a file is never read**: if a file reads, no file that stops before its end does. -/
theorem decode_cut {b : ByteArray} {rows : Array Row} (h : decode b = some rows) (k : Nat) (hk : k < b.size) : decode (b.extract 0 k) = none := by
  match hd : decode (b.extract 0 k) with
  | none => rfl
  | some r =>
    obtain ⟨h1, e1⟩ := decode_size h
    obtain ⟨h2, e2⟩ := decode_size hd
    have : getLe4 (b.extract 0 k) 4 (by omega) = getLe4 b 4 (by omega) := by simp [getLe4, ByteArray.getElem_extract]
    rw [this, e1] at e2
    simp at e2; omega

theorem step_inj {h k : UInt32} {x : UInt32} (e : (h ^^^ x) * 16777619 = (k ^^^ x) * 16777619) : h = k := by
  have inv : ∀ y : UInt32, y * 16777619 * 899433627 = y := fun y => by rw [UInt32.mul_assoc]; exact UInt32.mul_one y
  have := congrArg (· * 899433627) e
  simp only [inv] at this
  exact (UInt32.xor_left_inj _).1 this

theorem fold_inj {l : List UInt8} {h k : UInt32} (e : fold h l = fold k l) : h = k := by
  induction l generalizing h k with
  | nil => exact e
  | cons x l ih => exact step_inj (ih e)

theorem fold_changed {l m : List UInt8} {x y : UInt8} {h : UInt32} (hx : x ≠ y) : fold h (l ++ x :: m) ≠ fold h (l ++ y :: m) := by
  intro e
  simp only [fold, List.foldl_append, List.foldl_cons] at e
  have := fold_inj (l := m) e
  have inv : ∀ y : UInt32, y * 16777619 * 899433627 = y := fun y => by rw [UInt32.mul_assoc]; exact UInt32.mul_one y
  have := congrArg (· * 899433627) this
  simp only [inv] at this
  exact hx (by simpa using congrArg UInt32.toUInt8 ((UInt32.xor_right_inj _).1 this))

/-- **One changed byte is always noticed**, after the 12 bytes of the head. -/
theorem decode_changed {b c : ByteArray} {rows : Array Row} (h : decode b = some rows) {l m : List UInt8} {x y : UInt8} (hx : x ≠ y)
    (hb : b.data.toList = l ++ x :: m) (hc : c.data.toList = l ++ y :: m) (hl : 12 ≤ l.length) : decode c = none := by
  match hd : decode c with
  | none => rfl
  | some r =>
    have get {d : ByteArray} {r : Array Row} (h : decode d = some r) : ∃ hs : 12 ≤ d.size, getLe4 d 8 (by omega) = (sumFrom d 12 2166136261).toNat := by
      unfold decode at h
      split at h
      · next hs => split at h
                   · next hc => exact ⟨hs, hc.2.2.2.2.2⟩
                   · cases h
      · cases h
    obtain ⟨h1, e1⟩ := get h
    obtain ⟨h2, e2⟩ := get hd
    have same (i : Nat) (hi : i < 12) : b[i] = c[i] := by
      simp only [ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList, hb, hc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    have : getLe4 b 8 (by omega) = getLe4 c 8 (by omega) := by simp [getLe4, same]
    rw [this, e2, sumFrom_eq, sumFrom_eq, hb, hc, List.drop_append_of_le_length hl, List.drop_append_of_le_length hl] at e1
    exact absurd (UInt32.toNat_inj.1 e1).symm (fold_changed hx)

#print axioms decode_encode
#print axioms decode_cut
#print axioms decode_changed
end Fmt
