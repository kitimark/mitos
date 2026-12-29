module

public import Mitos.Find
meta import Mitos.Find

@[expose] public section

/-!
# The search always passes the check

So `ask` always has an answer. No theorem about an answer needs this file.
-/

namespace Mitos
open Std

variable {G : Graph} {q : Query} {starts : List State}

/-- `m'` has each mark of `m`, unchanged. -/
private def Marks.Le (m m' : Marks) : Prop := ∀ (t : State) (k : Mark), m[t]? = some k → m'[t]? = some k

/-! ### One round -/

private abbrev Hop := State × Link × State

/-- What the hops `hs` do to the marks `m` and to the list `new`. -/
private structure Grown (d : Nat) (hs : List Hop) (m : Marks) (new : Array State) (r : Marks × Array State) : Prop where
  le : m.Le r.1
  keeps : ∀ t ∈ new, t ∈ r.2
  mark : ∀ (t : State) (k : Mark), r.1[t]? = some k → m[t]? = some k ∨
    t ∈ r.2 ∧ k.depth = d ∧ ∃ s l, k.parent = some (s, l) ∧ (s, l, t) ∈ hs
  new : ∀ t ∈ r.2, t ∈ new ∨ m[t]? = none ∧ ∃ k : Mark, r.1[t]? = some k ∧ k.depth = d
  ends : ∀ s l t, (s, l, t) ∈ hs → ∃ k : Mark, r.1[t]? = some k

private theorem grown (d : Nat) (hs : List Hop) (m : Marks) (new : Array State) :
    Grown d hs m new (hs.foldl (fun acc h => visit d h.1 acc h.2) (m, new)) := by
  induction hs generalizing m new with
  | nil => exact ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => .inl h, fun _ h => .inl h, by simp⟩
  | cons h hs ih =>
    obtain ⟨s, l, t⟩ := h
    simp only [List.foldl_cons, visit]
    split
    · next hc =>
      have g := ih m new
      refine ⟨g.le, g.keeps, fun x k hx => (g.mark x k hx).imp id ?_, g.new, fun s' l' x hx => ?_⟩
      · rintro ⟨h1, h2, s', l', h3, h4⟩; exact ⟨h1, h2, s', l', h3, .tail _ h4⟩
      · rcases List.mem_cons.1 hx with hx | hx
        · cases hx
          exact ⟨_, g.le _ _ (HashMap.getElem?_eq_some_getElem (HashMap.contains_iff_mem.1 hc))⟩
        · exact g.ends _ _ _ hx
    · next hc =>
      have hn : m[t]? = none := HashMap.getElem?_eq_none (by simpa using hc)
      have g := ih (m.insert t ⟨d, some (s, l)⟩) (new.push t)
      have hle : m.Le (m.insert t ⟨d, some (s, l)⟩) := fun x k hx => by
        rw [HashMap.getElem?_insert]; split
        · next e => rw [← eq_of_beq e, hn] at hx; cases hx
        · exact hx
      have ht := g.le t ⟨d, some (s, l)⟩ (by simp)
      refine ⟨fun x k hx => g.le _ _ (hle _ _ hx), fun x hx => g.keeps _ (by simp [hx]), fun x k hx => ?_, fun x hx => ?_,
        fun s' l' x hx => ?_⟩
      · rcases g.mark x k hx with h | ⟨h1, h2, s', l', h3, h4⟩
        · rw [HashMap.getElem?_insert] at h; split at h
          · next e => cases eq_of_beq e; cases h; exact .inr ⟨g.keeps _ (by simp), rfl, s, l, rfl, List.mem_cons_self⟩
          · exact .inl h
        · exact .inr ⟨h1, h2, s', l', h3, .tail _ h4⟩
      · rcases g.new x hx with h | ⟨h, h'⟩
        · rcases Array.mem_push.1 h with h | rfl
          · exact .inl h
          · exact .inr ⟨hn, _, ht, rfl⟩
        · refine .inr ⟨?_, h'⟩
          cases hm : m[x]? with
          | none => rfl
          | some k => rw [hle _ _ hm] at h; cases h
      · rcases List.mem_cons.1 hx with hx | hx
        · cases hx; exact ⟨_, ht⟩
        · exact g.ends _ _ _ hx

private def hopsOf (G : Graph) (q : Query) (front : Array State) : List Hop :=
  front.toList.flatMap fun s => (G.next q s).map (s, ·)

private theorem mem_hopsOf {front : Array State} {s t : State} {l : Link} :
    (s, l, t) ∈ hopsOf G q front ↔ s ∈ front ∧ (l, t) ∈ G.next q s := by
  simp [hopsOf]

private theorem round_grown (d : Nat) (front : Array State) (m : Marks) :
    Grown (d + 1) (hopsOf G q front) m #[] (round G q d front m) := by
  have : round G q d front m = (hopsOf G q front).foldl (fun acc h => visit (d + 1) h.1 acc h.2) (m, #[]) := by
    simp [round, hopsOf, List.foldl_flatMap, List.foldl_map]
  exact this ▸ grown ..

/-! ### What holds before each round -/

private structure Fits (G : Graph) (q : Query) (starts : List State) (d : Nat) (front : Array State) (m : Marks) : Prop where
  start : ∀ s ∈ starts, ∃ k : Mark, m[s]? = some k ∧ k.depth = 0
  mark : ∀ (t : State) (k : Mark), m[t]? = some k → k.parent = none ∧ k.depth = 0 ∧ t ∈ starts ∨
    ∃ s l, k.parent = some (s, l) ∧ (l, t) ∈ G.next q s ∧ ∃ ks : Mark, m[s]? = some ks ∧ ks.depth + 1 = k.depth
  waits : ∀ s ∈ front, ∃ k : Mark, m[s]? = some k ∧ k.depth = d
  /-- Each state is still to be left, or each hop from it has its mark. -/
  left : ∀ (s : State) (k : Mark), m[s]? = some k → k.depth ≤ d ∧
    (s ∈ front ∨ ∀ l t, (l, t) ∈ G.next q s → ∃ kt : Mark, m[t]? = some kt ∧ kt.depth ≤ k.depth + 1)

private theorem Fits.round {d : Nat} {front : Array State} {m : Marks} (h : Fits G q starts d front m) :
    Fits G q starts (d + 1) (round G q d front m).2 (round G q d front m).1 := by
  have g := round_grown (G := G) (q := q) d front m
  refine ⟨fun s hs => ?_, fun t k ht => ?_, fun s hs => ?_, fun s k hs => ?_⟩
  · obtain ⟨k, hk, h0⟩ := h.start s hs; exact ⟨k, g.le _ _ hk, h0⟩
  · rcases g.mark t k ht with hm | ⟨-, hd, s, l, hp, hh⟩
    · refine (h.mark t k hm).imp id ?_
      rintro ⟨s, l, hp, hn, ks, hs, hd⟩; exact ⟨s, l, hp, hn, ks, g.le _ _ hs, hd⟩
    · obtain ⟨hf, hn⟩ := mem_hopsOf.1 hh
      obtain ⟨ks, hs, hds⟩ := h.waits s hf
      exact .inr ⟨s, l, hp, hn, ks, g.le _ _ hs, by omega⟩
  · exact (g.new s hs).elim (by simp) (·.2)
  · rcases g.mark s k hs with hm | ⟨hn, hd, -⟩
    · obtain ⟨hd, hl⟩ := h.left s k hm
      refine ⟨by omega, .inr fun l t ht => ?_⟩
      rcases hl with hf | hl
      · obtain ⟨kf, hkf, hdf⟩ := h.waits s hf
        rw [hm] at hkf; cases hkf
        obtain ⟨kt, hkt⟩ := g.ends s l t (mem_hopsOf.2 ⟨hf, ht⟩)
        refine ⟨kt, hkt, ?_⟩
        rcases g.mark t kt hkt with h' | ⟨-, h', -⟩
        · have := (h.left t kt h').1; omega
        · omega
      · obtain ⟨kt, hkt, hd'⟩ := hl l t ht; exact ⟨kt, g.le _ _ hkt, hd'⟩
    · exact ⟨by omega, .inl hn⟩

/-! ### There are enough rounds -/

/-- Each state that a hop can end at. -/
private def targets (G : Graph) (q : Query) : List State :=
  q.wires.flatMap fun w => G.ledger.links.map fun l => ⟨w.target, l.far w.given⟩

private theorem length_targets : (targets G q).length = q.wires.length * G.ledger.links.length := by
  simp [targets, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem mem_targets {s t : State} {l : Link} (h : (l, t) ∈ G.next q s) : t ∈ targets G q := by
  obtain ⟨hl, -, w, hw, -, -, -, rfl⟩ := G.mem_next.1 h
  exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨l, hl, rfl⟩⟩

/-- How many of them have no mark. -/
private def missing (ts : List State) (m : Marks) : Nat := ts.countP fun t => m[t]?.isNone

private theorem missing_le (ts : List State) {m m' : Marks} (h : m.Le m') : missing ts m' ≤ missing ts m := by
  refine List.countP_mono_left fun t _ hn => ?_
  cases hm : m[t]? with
  | none => rfl
  | some k => simp [h _ _ hm] at hn

private theorem missing_lt {ts : List State} {m m' : Marks} (h : m.Le m') {t : State} {k : Mark} (ht : t ∈ ts)
    (h0 : m[t]? = none) (h1 : m'[t]? = some k) : missing ts m' < missing ts m := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
  have ha := missing_le a h
  have hb := missing_le b h
  simp only [missing, List.countP_append, List.countP_cons, h0, h1] at ha hb ⊢
  simp; omega

private theorem Fits.rounds {n d : Nat} {front : Array State} {m : Marks} (h : Fits G q starts d front m)
    (hn : front = #[] ∨ missing (targets G q) m < n) : ∃ d', Fits G q starts d' #[] (rounds G q n d front m) := by
  induction n generalizing d front m with
  | zero => exact (hn.resolve_right (Nat.not_lt_zero _)) ▸ ⟨d, h⟩
  | succ n ih =>
    unfold Mitos.rounds
    split
    · next he => cases Array.isEmpty_iff.1 he; exact ⟨d, h⟩
    · next he =>
      refine ih h.round ?_
      have g := round_grown (G := G) (q := q) d front m
      by_cases hf : (Mitos.round G q d front m).2 = #[]
      · exact .inl hf
      · obtain ⟨t, ht⟩ := Array.exists_mem_of_ne_empty _ hf
        obtain ⟨h0, k, hk, -⟩ := (g.new t ht).resolve_left (by simp)
        rcases g.mark t k hk with h' | ⟨-, -, s, l, -, hh⟩
        · rw [h0] at h'; cases h'
        · have := missing_lt g.le (mem_targets (mem_hopsOf.1 hh).2) h0 hk
          exact .inr (Nat.lt_of_lt_of_le this (Nat.le_of_lt_succ (hn.resolve_left (by simpa using he))))

/-! ### The theorem -/

private theorem first_marks (starts : List State) (m : Marks) (t : State) :
    (starts.foldl (fun m s => m.insert s ⟨0, none⟩) m)[t]? = if t ∈ starts then some ⟨0, none⟩ else m[t]? := by
  induction starts generalizing m with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons, ih, HashMap.getElem?_insert, List.mem_cons, beq_iff_eq]
    by_cases h : t ∈ ss <;> by_cases h' : s = t <;> simp [h, h', eq_comm (a := t)]

private theorem search_fits (G : Graph) (q : Query) (starts : List State) : ∃ d, Fits G q starts d #[] (search G q starts) := by
  refine Fits.rounds ⟨fun s hs => ?_, fun t k h => ?_, fun s hs => ?_, fun s k h => ?_⟩ (.inr ?_)
  · exact ⟨_, by rw [first_marks, ite_eq_left hs], rfl⟩
  · rw [first_marks] at h; split at h
    · next hs => cases h; exact .inl ⟨rfl, rfl, hs⟩
    · simp at h
  · exact ⟨_, by rw [first_marks, ite_eq_left (by simpa using hs)], rfl⟩
  · rw [first_marks] at h; split at h
    · next hs => cases h; exact ⟨Nat.le_refl _, .inl (by simpa using hs)⟩
    · simp at h
  · exact Nat.lt_succ_of_le (length_targets (G := G) (q := q) ▸ List.countP_le_length)

/-- What the search finds passes each part of the check. -/
theorem search_passes (G : Graph) (q : Query) (starts : List State) :
    (rooted starts (search G q starts) && grounded G q starts (search G q starts) && closed G q (search G q starts)) = true := by
  obtain ⟨d, h⟩ := search_fits G q starts
  simp only [Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.2 fun s hs => ?_, List.all_eq_true.2 fun (t, k) ht => ?_⟩,
    List.all_eq_true.2 fun (s, k) hs => List.all_eq_true.2 fun (l, t) ht => ?_⟩
  · obtain ⟨k, hk, h0⟩ := h.start s hs; simp [hk, h0]
  · rcases h.mark t k (HashMap.mem_toList_iff_getElem?_eq_some.1 ht) with ⟨hp, h0, hs⟩ | ⟨s, l, hp, hn, ks, hs, hd⟩
    · simp [hp, h0, hs]
    · obtain ⟨hl, hT⟩ := G.mem_next.1 hn
      simp [hp, Graph.gives_iff, hl, hT, hs, hd]
  · obtain ⟨kt, hkt, hd⟩ := ((h.left s k (HashMap.mem_toList_iff_getElem?_eq_some.1 hs)).2.resolve_left (by simp)) l t ht
    simp [hkt, hd]

/-- **Each question has an answer.** -/
theorem ask_isSome (G : Graph) (q : Query) (starts : List State) : (ask G q starts).isSome = true := by
  simp only [ask, search_passes, dite_true, Option.isSome_some]

/-- info: 'Mitos.ask_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_isSome

/-! A shortest way can have more steps than there are links: here four wires follow the same one. -/

private def loop : Graph := .of { units := [], parts := [{ unit := "u", links := [⟨"r", "a", "a", ""⟩] }] }
private def chain : Query := { wires := [⟨"p0", "r", false, "p1"⟩, ⟨"p1", "r", false, "p2"⟩, ⟨"p2", "r", false, "p3"⟩,
  ⟨"p3", "r", false, "p4"⟩] }

#guard ((ask loop chain [⟨"p0", "a"⟩]).bind (·.marks[(⟨"p4", "a"⟩ : State)]?)).map (·.depth) == some 4

end Mitos
