module

public import Mitos.Ledger

@[expose] public section

/-!
# The steps of a question, and what they reach
-/

set_option autoImplicit false

namespace Mitos

/-- Where a walk stands: a named point of the question, and the names that it carries. -/
structure State where
  point : String
  vars : List String
  deriving DecidableEq, Hashable, Repr

/-- A part of a name: fixed text, a carried part, or a part of the far end of the link just taken. -/
inductive Term where
  | lit (text : String) | var (i : Nat) | far (i : Nat)
  deriving DecidableEq, Repr

def Term.eval (vars far : List String) : Term → String
  | .lit s => s | .var i => vars.getD i "" | .far i => far.getD i ""

/-- One row of a question, and only data: from this point, look here, and go there. A row back to its own
point is recursion. -/
structure Step where
  source : String
  rel : String
  given : End := .src
  look : List Term
  target : String
  carry : List Term
  deriving DecidableEq, Repr

abbrev Steps := List Step

def Step.ask (st : Step) (s : State) : Ask := ⟨st.rel, st.given, st.look.map (·.eval s.vars [])⟩

def Step.next (st : Step) (s : State) (l : Link) : State :=
  ⟨st.target, st.carry.map (·.eval s.vars (l.far st.given))⟩

structure Hop where
  before : State
  link : Link
  after : State
  deriving DecidableEq, Hashable, Repr

/-- What is true in the code, or a ledger's part of it. Everything below is about any such set. -/
abbrev World := Link → Prop

def IsHop (T : Steps) (W : World) (h : Hop) : Prop :=
  W h.link ∧ ∃ st ∈ T, st.source = h.before.point ∧ h.link.fits (st.ask h.before) = true ∧
    h.after = st.next h.before h.link

/-- The meaning of a question. The whole specification of the engine is this type. -/
inductive Reach (T : Steps) (W : World) (start : State) : State → Prop where
  | here : Reach T W start start
  | hop {h : Hop} : Reach T W start h.before → IsHop T W h → Reach T W start h.after

theorem IsHop.mono {T : Steps} {V W : World} {h : Hop} (hs : IsHop T V h) (hl : W h.link) :
    IsHop T W h := ⟨hl, hs.2⟩

/-- No step can ask that something is missing, so a new fact never removes an answer. -/
theorem Reach.mono {T : Steps} {V W : World} {start s : State} (hVW : ∀ l, V l → W l)
    (h : Reach T V start s) : Reach T W start s := by
  induction h with
  | here => exact .here
  | hop _ hh ih => exact .hop ih (hh.mono (hVW _ hh.1))

end Mitos
