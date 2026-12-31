module

public section

/-!
# How good an answer is

A case is asked in two directions, and each answer is judged by what the program really did.
-/

namespace Coverage

/-- What `mitos` said about the way from `start` to `target`. -/
inductive Said where
  | yes | no | unknown | error
  /-- "No, as far as TypeScript resolves". `named` says that it names a place of the case that was not resolved. -/
  | resolved (named : Bool)
  deriving DecidableEq, Repr

inductive Result where
  /-- There is a way, and `mitos` says so. -/
  | reached
  /-- There is none, and `mitos` says so. -/
  | apart
  /-- There is none, and `mitos` says that there is none as far as a type checker resolves. -/
  | resolved
  /-- `mitos` says that it does not know. -/
  | open_
  /-- `mitos` has a way that is not there. -/
  | tooWide
  /-- `mitos` says that there is no way, and there is one. The worst result. -/
  | missed
  /-- `mitos` said nothing that can be used. -/
  | error
  deriving DecidableEq, Repr

def Result.all : List Result := [.reached, .apart, .resolved, .open_, .tooWide, .missed, .error]

def Result.word : Result → String
  | .reached => "reached" | .apart => "apart" | .resolved => "resolved" | .open_ => "open" | .tooWide => "too-wide" | .missed => "missed" | .error => "error"

def Result.ofWord? (w : String) : Option Result := all.find? (·.word == w)

#guard Result.all.all fun r => Result.ofWord? r.word == some r

/-- `gets` is what the program did. -/
def judge (gets : Bool) : Said → Result
  | .yes => if gets then .reached else .tooWide
  | .no => if gets then .missed else .apart
  | .unknown => .open_
  -- These words alone are no excuse for a way that is there. With its place a person can find it, and then they are as good as "I do not know".
  | .resolved named => if !gets then .resolved else if named then .open_ else .missed
  | .error => .error

def Result.right : Result → Bool
  | .reached | .apart => true
  | _ => false

/-- A lower number is a worse result. -/
def Result.rank : Result → Nat
  | .error | .missed => 0
  | .tooWide => 1
  | .open_ => 2
  | .resolved => 3
  | .apart | .reached => 4

/-- Another result that is not as good. `missed` and `error` have one rank, and each of them in place of the other is worse too: a wrong answer
is no gain over none, and none is no gain over a wrong one. -/
def Result.worse (old now : Result) : Bool := now.rank < old.rank || now != old && now.rank == 0

/-- `missed` is said exactly when the program gets there and `mitos` says that it cannot, or that no way is resolved and no place of the case is. -/
theorem judge_missed (gets : Bool) (s : Said) : judge gets s = .missed ↔ gets = true ∧ (s = .no ∨ s = .resolved false) := by
  cases gets <;> cases s <;> simp [judge]

/-- `resolved` is said only where the program does not get there, so a case that has to be "no" is worse if `mitos` says "can be" there. -/
theorem judge_resolved (gets : Bool) (s : Said) : judge gets s = .resolved ↔ gets = false ∧ ∃ named, s = .resolved named := by
  cases gets <;> rcases s with _ | _ | _ | _ | _ | _ <;> simp [judge]

#guard Result.worse .apart .resolved && Result.worse .resolved .open_ && !Result.worse .open_ .resolved

/-- An answer is right only with the right word. `open` never is. -/
theorem judge_right (gets : Bool) (s : Said) : (judge gets s).right = true ↔ s = if gets then .yes else .no := by
  cases gets <;> rcases s with _ | _ | _ | _ | _ | _ <;> simp [judge, Result.right]

/-- The results of `ask start --to target` and of `ask target --back`. -/
structure Results where
  to : Result
  back : Result
  deriving DecidableEq, Repr

inductive Change where
  | new | same | better | worse
  /-- Another result that is as good, because the case itself changed: `apart` in place of `reached`. -/
  | other
  deriving DecidableEq, Repr

def change (before : Option Results) (now : Results) : Change := match before with
  | none => .new
  | some old =>
    if now = old then .same
    else if old.to.worse now.to || old.back.worse now.back then .worse
    else if old.to.rank < now.to.rank ∨ old.back.rank < now.back.rank then .better
    else .other

/-- A loss in one direction is never hidden by a gain in the other. -/
theorem change_worse (old now : Results) :
    change (some old) now = .worse ↔ old.to.worse now.to ∨ old.back.worse now.back := by
  unfold change
  by_cases h : now = old
  · simp [h, Result.worse]
  · grind

/-- A way that `mitos` misses now and did not miss before is always worse, whatever was stored. -/
theorem missed_worse (old : Result) (h : old ≠ .missed) : old.worse .missed = true := by
  cases old <;> simp_all [Result.worse, Result.rank]

/-- `same` is said only of the stored results, so each other word is a difference. -/
theorem change_same (before : Option Results) (now : Results) : change before now = .same ↔ before = some now := by
  cases before <;> grind [change]

end Coverage
