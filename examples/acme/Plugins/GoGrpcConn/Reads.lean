module

public import Plugins.GoGrpcConn.Functions
public import Std.Data.HashMap

@[expose] public section

/-!
# A variable that is only read

One pass from the end of the file. For each name it keeps the next place that may set it, so one
comparison tells whether a block only reads a variable.
-/

namespace GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcConn Shared.Go

/-- From `i` to the end of its block, no token with the text of the one at `i` may set it. -/
def steady (ts : List Token) (i : Nat) : Bool :=
  (close ts i).any fun b => ts[i]?.any fun t =>
    allFrom (fun j => !(ts[j]?.any fun u => t.text == u.text) || !sets ts j) (i + 1) b

/-- `next` gives for a name the first place from `i` on that may set it. -/
def Next (ts : List Token) (i : Nat) (next : Std.HashMap (List Char) Nat) : Prop :=
  ∀ x b, (∀ j, i ≤ j → j < b → TextIs ts j x → sets ts j = false) ↔
    ∀ p, next[x]? = some p → b ≤ p

theorem Next.succ {ts : List Token} {i : Nat} {t : Token} {next : Std.HashMap (List Char) Nat}
    (h : Next ts (i + 1) next) (ht : ts[i]? = some t) :
    Next ts i (if sets ts i then next.insert t.text i else next) := by
  intro x b
  have split : (∀ j, i ≤ j → j < b → TextIs ts j x → sets ts j = false) ↔
      (i < b → t.text = x → sets ts i = false) ∧ ∀ p, next[x]? = some p → b ≤ p := by
    rw [← h x b]
    constructor
    · exact fun hj => ⟨fun hb hx => hj i (Nat.le_refl i) hb ⟨t, ht, hx⟩,
        fun j h1 h2 h3 => hj j (by omega) h2 h3⟩
    · rintro ⟨h0, hj⟩ j h1 h2 ⟨u, hu, hx⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [ht] at hu
        cases hu
        exact h0 h2 hx
      · exact hj j h1 h2 ⟨u, hu, hx⟩
  rw [split]
  cases hs : sets ts i
  · simp
  · simp only [ite_true, Std.HashMap.getElem?_insert, beq_iff_eq]
    by_cases hx : t.text = x
    · simp only [hx, ite_true, Option.some.injEq, forall_eq', forall_const, reduceCtorEq]
      refine ⟨fun h => Nat.le_of_not_lt fun hb => (h.1 hb).elim, fun hb => ⟨fun h => ?_, ?_⟩⟩
      · omega
      · have := (h x b).1 fun j h1 h2 => by omega
        exact this
    · simp [hx]

/-- The marks of the first `i` tokens, in order, each with `steady`. -/
def File.facts (f : File) : (i : Nat) → List Mark → Std.HashMap (List Char) Nat →
    List (Mark × Bool) → List (Mark × Bool)
  | i + 1, m :: ms, next, out =>
    match f.tokens[i]? with
    | none => f.facts i ms next out
    | some t =>
      let ok := match f.close i with
        | none => false
        | some b =>
          match next[t.text]? with
          | none => true
          | some p => decide (b ≤ p)
      f.facts i ms (if m.sets then next.insert t.text i else next) ((m, ok) :: out)
  | _, _, _, out => out

def factAt (ts : List Token) (i : Nat) : Mark × Bool := (markAt ts i, steady ts i)

theorem File.Right.facts {f : File} (h : f.Right) (i : Nat) (hi : i ≤ f.tokens.size)
    (next : Std.HashMap (List Char) Nat) (out : List (Mark × Bool))
    (hn : Next f.tokens.toList i next) :
    f.facts i ((List.range i).map (markAt f.tokens.toList)).reverse next out =
      (List.range i).map (factAt f.tokens.toList) ++ out := by
  induction i generalizing next out with
  | zero => simp [File.facts]
  | succ i ih =>
    have ha : f.tokens[i]? = some f.tokens[i] := by simp [Nat.lt_of_succ_le hi]
    have ht : f.tokens.toList[i]? = some f.tokens[i] := by rw [Array.getElem?_toList, ha]
    have ok : (match f.close i with
        | none => false
        | some b =>
          match next[f.tokens[i].text]? with
          | none => true
          | some p => decide (b ≤ p)) = steady f.tokens.toList i := by
      unfold steady
      rw [h.close]
      cases Models.GoScope.close f.tokens.toList i with
      | none => rfl
      | some b =>
        have := hn f.tokens[i].text b
        rw [Option.any_some, ht, Option.any_some, Bool.eq_iff_iff, allFrom_iff]
        have e : (∀ j, i + 1 ≤ j → j < b → (!(f.tokens.toList[j]?.any fun u =>
            f.tokens[i].text == u.text) || !GoGrpcConn.sets f.tokens.toList j) = true) ↔
            ∀ j, i + 1 ≤ j → j < b → TextIs f.tokens.toList j f.tokens[i].text →
              GoGrpcConn.sets f.tokens.toList j = false := by
          refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
          cases hs : GoGrpcConn.sets f.tokens.toList j
          · simp
          · simp only [Bool.not_true, Bool.or_false, Bool.not_eq_true', reduceCtorEq, imp_false,
              TextIs]
            cases f.tokens.toList[j]? with
            | none => simp
            | some u => simp [eq_comm (a := u.text)]
        rw [e, this]
        generalize next[f.tokens[i].text]? = o
        cases o with
        | none => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
        | some p =>
          exact ⟨fun h q hq => (by cases hq; exact of_decide_eq_true h),
            fun h => decide_eq_true (h p rfl)⟩
    rw [List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, File.facts, ha, ok, List.map_append, List.append_assoc]
    exact (ih (by omega) _ _ (hn.succ ht)).trans rfl

theorem Next.start (ts : List Token) : Next ts ts.length ∅ := by
  intro x b
  simp only [Std.HashMap.getElem?_empty, reduceCtorEq, false_implies, implies_true, iff_true]
  rintro j h1 - ⟨t, ht, -⟩
  have := (List.getElem?_eq_some_iff.1 ht).1
  omega

end GoGrpcConn
