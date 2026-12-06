import MitosGate.Base.Text

namespace MitosGate.IndexMod

open MitosGate.Base.Text

def byMod {α : Type} (xs : List α) (n k : Nat) : List α :=
  (xs.zipIdx.filter fun p => p.2 % n == k).map (·.1)

theorem mem_byMod_iff {α : Type} {xs : List α} {n k : Nat} {x : α} :
    x ∈ byMod xs n k ↔ ∃ i, xs[i]? = some x ∧ i % n = k := by
  unfold byMod
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨p, ⟨hzip, hmod⟩, rfl⟩
    exact ⟨p.2, (List.mem_zipIdx_iff_getElem?).1 hzip, hmod⟩
  · rintro ⟨i, hget, hmod⟩
    rcases List.getElem?_eq_some_iff.1 hget with ⟨hi, heq⟩
    refine ⟨(xs[i], i), ⟨(List.mk_mem_zipIdx_iff_getElem?).2 (List.getElem?_eq_some_iff.2 ⟨hi, rfl⟩), hmod⟩, heq⟩

theorem get_mem_byMod {α : Type} {xs : List α} {n : Nat} {i : Nat}
    (hi : i < xs.length) : xs[i] ∈ byMod xs n (i % n) :=
  (mem_byMod_iff (x := xs[i])).2 ⟨i, List.getElem?_eq_some_iff.2 ⟨hi, rfl⟩, rfl⟩

theorem byMod_ne_nil_of_length {α : Type} {xs : List α} {n k : Nat} (_hn : 0 < n) (hk : k < n)
    (hlen : n ≤ xs.length) : byMod xs n k ≠ [] := by
  have hklen : k < xs.length := Nat.lt_of_lt_of_le hk hlen
  have hmem : xs[k] ∈ byMod xs n (k % n) := get_mem_byMod hklen
  rw [Nat.mod_eq_of_lt hk] at hmem
  exact List.ne_nil_of_mem hmem

theorem exists_empty_byMod_of_short {α : Type} {xs : List α} {n : Nat}
    (hlen : xs.length < n) : ∃ k, k < n ∧ byMod xs n k = [] := by
  refine ⟨xs.length, hlen, ?_⟩
  apply List.eq_nil_iff_forall_not_mem.2
  intro x hmem
  rcases (mem_byMod_iff (x := x)).1 hmem with ⟨j, hget, hmod⟩
  rcases List.getElem?_eq_some_iff.1 hget with ⟨hj, _⟩
  have hjn : j < n := Nat.lt_trans hj hlen
  have hjmod : j % n = j := Nat.mod_eq_of_lt hjn
  exact absurd (hjmod.symm.trans hmod) (Nat.ne_of_lt hj)

theorem byMod_disjoint {α : Type} {xs : List α} {n : Nat} (hnd : xs.Nodup)
    {x : α} {k₁ k₂ : Nat}
    (h₁ : x ∈ byMod xs n k₁) (h₂ : x ∈ byMod xs n k₂) : k₁ = k₂ := by
  rcases (mem_byMod_iff (x := x)).1 h₁ with ⟨j, hget₁, hm₁⟩
  rcases (mem_byMod_iff (x := x)).1 h₂ with ⟨t, hget₂, hm₂⟩
  rcases List.getElem?_eq_some_iff.1 hget₁ with ⟨hj, hej⟩
  rcases List.getElem?_eq_some_iff.1 hget₂ with ⟨ht, het⟩
  have hjt : j = t := (hnd.getElem_inj (hi := hj) (hj := ht)).mp (hej.trans het.symm)
  subst hjt
  exact hm₁.symm.trans hm₂

theorem exactly_one_byMod {α : Type} {xs : List α} {n : Nat} (hn : 0 < n) (hnd : xs.Nodup)
    {x : α} (hx : x ∈ xs) :
    ∃ k, k < n ∧ x ∈ byMod xs n k ∧ ∀ k', k' < n → x ∈ byMod xs n k' → k' = k := by
  rcases List.mem_iff_getElem.1 hx with ⟨i, hi, rfl⟩
  refine ⟨i % n, Nat.mod_lt i hn, get_mem_byMod hi, ?_⟩
  intro k' hk' hmem
  exact byMod_disjoint hnd hmem (get_mem_byMod hi)

theorem byMod_nonempty_of_length {α : Type} (xs : List α) (n : Nat) (hn : 0 < n)
    (hlen : n ≤ xs.length) : ∀ k, k < n → byMod xs n k ≠ [] :=
  fun k hk => byMod_ne_nil_of_length (k := k) hn hk hlen

/-- `(i + 1) % n` wraps to `0` only on the last residue. -/
theorem succ_mod_eq (i n : Nat) (hn : 0 < n) :
    (i + 1) % n = if i % n = n - 1 then 0 else i % n + 1 := by
  have hlt : i % n < n := Nat.mod_lt i hn
  have hshift : (i + 1) % n = (i % n + 1) % n := by
    calc (i + 1) % n
        = (1 + i) % n := by rw [Nat.add_comm]
      _ = (1 + i % n) % n := (Nat.add_mod_mod 1 i n).symm
      _ = (i % n + 1) % n := by rw [Nat.add_comm]
  rw [hshift]
  by_cases h : i % n = n - 1
  · simp only [h]
    have : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hn
    rw [this]
    simp [Nat.mod_self]
  · have hlt1 : i % n + 1 < n := by omega
    simp [h, Nat.mod_eq_of_lt hlt1]

theorem byMod_sublist {α : Type} (xs : List α) (n k : Nat) : (byMod xs n k).Sublist xs := by
  unfold byMod
  have hs :
      (List.map Prod.fst (List.filter (fun p : α × Nat => p.2 % n == k) xs.zipIdx)).Sublist
        (List.map Prod.fst xs.zipIdx) :=
    List.Sublist.map _ List.filter_sublist
  simpa [List.zipIdx_map_fst] using hs

theorem byMod_nodup {α : Type} {xs : List α} (hnd : xs.Nodup) (n k : Nat) :
    (byMod xs n k).Nodup :=
  List.Nodup.sublist (byMod_sublist xs n k) hnd

private def shiftIdx {α : Type} (p : α × Nat) : α × Nat :=
  (p.1, p.2 + 1)

theorem byMod_cons_zero {α : Type} (x : α) (xs : List α) {n : Nat} (hn : 0 < n) :
    byMod (x :: xs) n 0 = x :: byMod xs n (n - 1) := by
  unfold byMod
  have hfilter :
      List.filter (fun p : α × Nat => p.2 % n == 0) ((x, 0) :: xs.zipIdx 1) =
        (x, 0) :: List.filter (fun p : α × Nat => p.2 % n == 0) (xs.zipIdx 1) := by
    simp [List.filter, Nat.mod_eq_of_lt hn]
  rw [List.zipIdx_cons, hfilter, List.map_cons]
  have hshift :
      List.filter (fun p : α × Nat => p.2 % n == 0) (xs.zipIdx 1) =
        List.map shiftIdx (List.filter (fun p : α × Nat => p.2 % n == n - 1) xs.zipIdx) := by
    rw [List.zipIdx_succ]
    simp only [List.filter_map]
    refine congrArg (List.map shiftIdx) (List.filter_congr ?_)
    intro p _
    show ((p.2 + 1) % n == 0) = (p.2 % n == n - 1)
    rw [succ_mod_eq p.2 n hn]
    by_cases h : p.2 % n = n - 1 <;> simp [h]
  rw [hshift, List.map_map]
  have hfst : Prod.fst ∘ shiftIdx (α := α) = Prod.fst := by
    funext p
    rfl
  simp [hfst]

theorem byMod_cons_succ {α : Type} (x : α) (xs : List α) {n k : Nat} (hk : k + 1 < n) :
    byMod (x :: xs) n (k + 1) = byMod xs n k := by
  unfold byMod
  have hn : 0 < n := Nat.lt_trans (Nat.succ_pos k) hk
  have hfilter :
      List.filter (fun p : α × Nat => p.2 % n == k + 1) ((x, 0) :: xs.zipIdx 1) =
        List.filter (fun p : α × Nat => p.2 % n == k + 1) (xs.zipIdx 1) := by
    simp [List.filter, Nat.mod_eq_of_lt hn]
  rw [List.zipIdx_cons, hfilter]
  have hshift :
      List.filter (fun p : α × Nat => p.2 % n == k + 1) (xs.zipIdx 1) =
        List.map shiftIdx (List.filter (fun p : α × Nat => p.2 % n == k) xs.zipIdx) := by
    rw [List.zipIdx_succ]
    simp only [List.filter_map]
    refine congrArg (List.map shiftIdx) (List.filter_congr ?_)
    intro p _
    show ((p.2 + 1) % n == k + 1) = (p.2 % n == k)
    rw [succ_mod_eq p.2 n hn]
    by_cases h : p.2 % n = n - 1
    · have hleft : ((0 : Nat) == k + 1) = false := by
        simp
      have hright : ((n - 1) == k) = false := by
        simp
        intro heq
        have : k + 1 = n := by
          rw [← heq]
          exact Nat.succ_pred_eq_of_pos hn
        omega
      simp [h, hleft, hright]
    · simp [h]
  rw [hshift, List.map_map]
  have hfst : Prod.fst ∘ shiftIdx (α := α) = Prod.fst := by
    funext p
    rfl
  simp [hfst]

theorem flatMap_range_nil {α : Type} (n : Nat) (f : Nat → List α) (h : ∀ k, f k = []) :
    (List.range n).flatMap f = [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, h, ih]

theorem flatMap_range_congr {α : Type} {n : Nat} {f g : Nat → List α}
    (h : ∀ k, k < n → f k = g k) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [ih fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)),
      h n (Nat.lt_succ_self n)]

theorem flatMap_range_cons {α : Type} (n : Nat) (f : Nat → List α) :
    (List.range (n + 1)).flatMap f = f 0 ++ (List.range n).flatMap (fun k => f (k + 1)) := by
  simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.succ_eq_add_one]

theorem byMod_join_perm {α : Type} (xs : List α) {n : Nat} (hn : 0 < n) :
    ((List.range n).flatMap (byMod xs n)).Perm xs := by
  induction xs generalizing n with
  | nil =>
    exact List.Perm.of_eq (flatMap_range_nil n (byMod [] n) fun _ => by simp [byMod])
  | cons x xs ih =>
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero 0)
    | succ m =>
      have htail :
          (List.range m).flatMap (fun k => byMod (x :: xs) (m + 1) (k + 1)) =
            (List.range m).flatMap (byMod xs (m + 1)) :=
        flatMap_range_congr fun k hk => byMod_cons_succ x xs (Nat.succ_lt_succ hk)
      have hjoin :
          (List.range (m + 1)).flatMap (byMod (x :: xs) (m + 1)) =
            x :: (byMod xs (m + 1) m ++ (List.range m).flatMap (byMod xs (m + 1))) := by
        rw [flatMap_range_cons, byMod_cons_zero x xs (Nat.succ_pos m), Nat.succ_sub_one, htail]
        simp
      have hrot :
          (byMod xs (m + 1) m ++ (List.range m).flatMap (byMod xs (m + 1))).Perm
            ((List.range (m + 1)).flatMap (byMod xs (m + 1))) := by
        simpa [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] using
          List.perm_append_comm (l₁ := byMod xs (m + 1) m)
            (l₂ := (List.range m).flatMap (byMod xs (m + 1)))
      exact (List.Perm.of_eq hjoin).trans
        ((List.Perm.cons x hrot).trans (List.Perm.cons x (ih (Nat.succ_pos m))))

theorem byMod_map {α β : Type} (f : α → β) (xs : List α) (n k : Nat) :
    byMod (xs.map f) n k = (byMod xs n k).map f := by
  unfold byMod
  rw [List.zipIdx_map, List.filter_map, List.map_map, List.map_map]
  rfl

theorem split_go_append (sep : Char) (p cs acc : List Char) (hp : sep ∉ p) :
    split.go sep (p ++ sep :: cs) acc = (acc.reverse ++ p) :: split.go sep cs [] := by
  induction p generalizing acc with
  | nil => simp [split.go]
  | cons c p ih =>
    have hne : c ≠ sep := fun h => hp (h ▸ List.mem_cons_self)
    have hp' : sep ∉ p := fun h => hp (List.mem_cons_of_mem c h)
    simp only [List.cons_append, split.go, hne, ↓reduceIte]
    rw [ih (c :: acc) hp']
    simp

theorem split_go_no_sep (sep : Char) (p acc : List Char) (hp : sep ∉ p) :
    split.go sep p acc = [acc.reverse ++ p] := by
  induction p generalizing acc with
  | nil => simp [split.go]
  | cons c p ih =>
    have hne : c ≠ sep := fun h => hp (h ▸ List.mem_cons_self)
    have hp' : sep ∉ p := fun h => hp (List.mem_cons_of_mem c h)
    simp only [split.go, hne, ↓reduceIte]
    rw [ih (c :: acc) hp']
    simp

theorem split_append_sep (sep : Char) (p cs : List Char) (hp : sep ∉ p) :
    split sep (p ++ sep :: cs) = p :: split sep cs := by
  simpa [split] using split_go_append sep p cs [] hp

theorem split_no_sep (sep : Char) (p : List Char) (hp : sep ∉ p) :
    split sep p = [p] := by
  simpa [split] using split_go_no_sep sep p [] hp

theorem split_join (sep : Char) (ps : List (List Char)) (hne : ps ≠ [])
    (hsep : ∀ p ∈ ps, sep ∉ p) :
    split sep (join sep ps) = ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    cases ps with
    | nil =>
      exact split_no_sep sep p (hsep p List.mem_cons_self)
    | cons q qs =>
      have hp : sep ∉ p := hsep p List.mem_cons_self
      have hrest : ∀ r ∈ q :: qs, sep ∉ r := fun r hr => hsep r (List.mem_cons_of_mem p hr)
      show split sep (p ++ sep :: join sep (q :: qs)) = p :: q :: qs
      rw [split_append_sep sep p _ hp, ih (by simp) hrest]

theorem parseNatStr_repr (n : Nat) : parseNatStr (Nat.repr n) = some n :=
  parseNat_repr n

def parseCanonNat (s : String) : Option Nat :=
  match parseNatStr s with
  | some n => if Nat.repr n == s then some n else none
  | none => none

theorem parseCanonNat_repr (n : Nat) : parseCanonNat (Nat.repr n) = some n := by
  simp [parseCanonNat, parseNatStr_repr]

theorem parseCanonNat_eq_some_iff (s : String) (n : Nat) :
    parseCanonNat s = some n ↔ s = Nat.repr n := by
  constructor
  · intro h
    unfold parseCanonNat at h
    cases hp : parseNatStr s with
    | none => simp [hp] at h
    | some m =>
      simp only [hp] at h
      split at h
      · rename_i heq
        have hmn : m = n := Option.some.inj h
        subst hmn
        exact (beq_iff_eq.mp heq).symm
      · simp at h
  · rintro rfl
    exact parseCanonNat_repr n

theorem char_not_mem_repr {n : Nat} {c : Char} (hc : c.isDigit = false) :
    c ∉ (Nat.repr n).toList := by
  rw [Nat.toList_repr]
  intro hmem
  have hd : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem
  rw [hc] at hd
  cases hd

structure Shard where
  modulus : Nat
  residue : Nat
  modulus_pos : 0 < modulus
  residue_lt : residue < modulus
  deriving DecidableEq, Repr

def Shard.mk? (n k : Nat) : Option Shard :=
  if hn : 0 < n then
    if hk : k < n then some ⟨n, k, hn, hk⟩ else none
  else
    none

def Shard.render (s : Shard) : String :=
  Nat.repr s.residue ++ "/" ++ Nat.repr s.modulus

def Shard.parse (s : String) : Option Shard :=
  match splitStr '/' s with
  | [a, b] =>
    match parseCanonNat a, parseCanonNat b with
    | some k, some n => Shard.mk? n k
    | _, _ => none
  | _ => none

theorem Shard.mk?_eq_some_iff (n k : Nat) (s : Shard) :
    Shard.mk? n k = some s ↔ s.modulus = n ∧ s.residue = k := by
  cases s with
  | mk m r hm hr =>
    unfold Shard.mk?
    constructor
    · intro h
      split at h
      · split at h
        · injection h with hmk
          cases hmk
          exact ⟨rfl, rfl⟩
        · simp at h
      · simp at h
    · rintro ⟨rfl, rfl⟩
      simp [hm, hr]

theorem Shard.parse_render (s : Shard) :
    Shard.parse s.render = some s := by
  have hr : '/' ∉ (Nat.repr s.residue).toList := char_not_mem_repr (by decide)
  have hm : '/' ∉ (Nat.repr s.modulus).toList := char_not_mem_repr (by decide)
  have hlist : s.render.toList = (Nat.repr s.residue).toList ++ '/' :: (Nat.repr s.modulus).toList := by
    simp [Shard.render, String.toList_append]
  have hsplit : splitStr '/' s.render = [Nat.repr s.residue, Nat.repr s.modulus] := by
    unfold splitStr
    rw [hlist, split_append_sep '/' _ _ hr, split_no_sep '/' _ hm]
    simp only [List.map_cons, List.map_nil, String.ofList_toList]
  simp only [Shard.parse, hsplit, parseCanonNat_repr]
  exact (Shard.mk?_eq_some_iff s.modulus s.residue s).2 ⟨rfl, rfl⟩

inductive Conclusion
  | success
  | other (raw : String)
  deriving DecidableEq, Repr

def Conclusion.parse : String → Conclusion
  | "success" => .success
  | "" => .other "unset"
  | s => .other s

def Conclusion.render : Conclusion → String
  | .success => "success"
  | .other raw => raw

def firstEmpty {α : Type} (xs : List α) (n : Nat) : Option Nat :=
  if xs.length < n then some xs.length else none

theorem firstEmpty_none_iff {α : Type} {xs : List α} {n : Nat} (hn : 0 < n) :
    firstEmpty xs n = none ↔ ∀ k, k < n → byMod xs n k ≠ [] := by
  constructor
  · intro h
    cases Nat.lt_or_ge xs.length n with
    | inl hlt =>
      simp [firstEmpty, hlt] at h
    | inr hge =>
      exact byMod_nonempty_of_length xs n hn hge
  · intro hall
    cases Nat.lt_or_ge xs.length n with
    | inl hlt =>
      rcases exists_empty_byMod_of_short hlt with ⟨k, hk, hempty⟩
      exact absurd hempty (hall k hk)
    | inr hge =>
      have hnot : ¬ xs.length < n := Nat.not_lt_of_le hge
      simp [firstEmpty, hnot]

namespace Fixture

theorem threeNamesOnePerResidue :
    byMod ["one", "three", "two"] 3 0 = ["one"] ∧
      byMod ["one", "three", "two"] 3 1 = ["three"] ∧
      byMod ["one", "three", "two"] 3 2 = ["two"] := by
  decide

theorem fourNamesByIndex :
    byMod ["one", "three", "two", "four"] 3 0 = ["one", "four"] ∧
      byMod ["one", "three", "two", "four"] 3 1 = ["three"] ∧
      byMod ["one", "three", "two", "four"] 3 2 = ["two"] := by
  decide

theorem oneModulusKeepsOrder :
    byMod ["b", "a"] 1 0 = ["b", "a"] := by
  decide

theorem shortListLeavesLastResidueEmpty :
    byMod ["one", "two"] 3 2 = ([] : List String) := by
  decide

theorem duplicateSitsInTwoResidues :
    "a" ∈ byMod ["a", "a"] 2 0 ∧ "a" ∈ byMod ["a", "a"] 2 1 := by
  decide

theorem shardParseCanonical :
    (Shard.parse "0/3").map Shard.render = some "0/3" ∧
      (Shard.parse "2/3").map Shard.render = some "2/3" ∧
      Shard.parse "00/3" = none ∧ Shard.parse "0/03" = none ∧
      Shard.parse "3/3" = none ∧ Shard.parse "0/0" = none ∧
      Shard.parse "0/3/1" = none := by
  decide

theorem conclusionRoundtrip :
    Conclusion.parse "success" = .success ∧
      Conclusion.render .success = "success" ∧
      Conclusion.parse "" = .other "unset" ∧
      Conclusion.parse "failure" = .other "failure" ∧
      Conclusion.render (.other "cancelled") = "cancelled" := by
  decide

theorem firstEmptyChecksShort :
    firstEmpty ["a", "b"] 3 = some 2 ∧
      firstEmpty ["a", "b", "c"] 3 = none := by
  decide

end Fixture

end MitosGate.IndexMod
