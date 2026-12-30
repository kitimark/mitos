import Flow
open Flow
/-- `var f; f = target; f()`: place 0 is `f`, function 1 is `target`. -/
def F1 : Facts := { holds := [(0, 1)], copies := [], fns := #[{}, {}], calls := #[{ fn := 0 }] }
#eval check F1 { sets := #[[1], []] }  -- true
#eval check F1 { sets := #[[], []] }   -- false
/-- The theorem is not empty: this run is there, and it makes the call. -/
example : ∃ s : State Unit, Runs F1 (fun _ => 0) s ∧ (0, 1) ∈ s.made :=
  ⟨_, .step (.step .start (.put () 1 (by simp [F1]))) (.call 0 { fn := 0 } () 1 (by simp [F1]) rfl (by simp [State.set])), by simp⟩
/-- A solution that lacks a call that happens is refused, whatever else is in it. -/
example {F : Facts} {S : Sol} {Loc : Type} [DecidableEq Loc] {α : Loc → Nat} {s : State Loc} {c f k} (r : Runs F α s)
    (h : (c, f) ∈ s.made) (hk : F.calls[c]? = some k) (hn : f ∉ S.at k.fn) : check F S = false := by
  cases hc : check F S with
  | false => rfl
  | true => exact absurd (calls_known hc r h hk) hn
