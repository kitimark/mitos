import Mitos.Leads
import Mitos.Search
open Mitos Std
namespace DesignA

/-- How a reader knows a link. `written`: the source names it here. `fits`: the type fits. `guess`: something general, or a name alone. -/
inductive Basis where
  | written | fits | guess
  deriving DecidableEq, Repr
/-- One rule of a reader. `says` is what an agent reads if an answer rests on it. -/
structure Rule where
  id : String
  basis : Basis
  says : String

/-- What a reader asked of the machine, with the hash of what it got. It is the key, and it says which files were read. -/
inductive Asked where
  | file (path : String) (hash : UInt64)
  | absent (path : String)
  | folder (path : String) (hash : UInt64)
  | command (run : List String) (dir : String) (hash : UInt64)
  deriving DecidableEq

/-- What `Found` gets. The core does not change: a link and a hole stay as they are, and these tables say more of some. -/
structure More where
  rules : HashMap String Rule := {}
  /-- The rule of each link that is not `written`. -/
  weak : HashMap (String × Name × Name) String := {}
  /-- By `why`: the rule that a hole stands for. Without one, nobody could follow the place. -/
  assumed : HashMap String String := {}
  /-- By `why`: the place to read. -/
  place : HashMap String String := {}
  programs : List (Name × String) := []
  asked : List Asked := []

def More.rule? (m : More) (l : Link) : Option Rule := m.weak[(l.rel, l.src, l.dst)]?.bind (m.rules[·]?)
/-- A rule that is not described is a guess. -/
def More.basis (m : More) (l : Link) : Basis := match m.weak[(l.rel, l.src, l.dst)]? with
  | none => .written
  | some r => (m.rules[r]?).elim .guess (·.basis)
def More.isAssumed (m : More) (h : Hole) : Bool := m.assumed.contains h.why

/-- Whether names can be missing. -/
inductive Missing where
  | none
  | noneIf (assumed : List Hole)
  | canBe (gaps assumed : List Hole)

def missingOf (m : More) (hs : List Hole) : Missing :=
  match hs.partition m.isAssumed with
  | ([], []) => .none
  | (as, []) => .noneIf as
  | (as, gs) => .canBe gs as

/-- The words "none missing" are only there if the core names no hole at all. -/
theorem missing_none {m : More} {hs : List Hole} : missingOf m hs = .none ↔ hs = [] := by
  simp only [missingOf, List.partition_eq_filter_filter]
  constructor
  · intro h
    split at h
    · next e =>
      simp only [Prod.mk.injEq, List.filter_eq_nil_iff] at e
      refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      have := e.1 x hx; have := e.2 x hx; simp_all
    · cases h
    · cases h
  · rintro rfl; rfl

/-- And "none, if" only if each of them is an assumption that is shown. -/
theorem missing_noneIf {m : More} {hs as : List Hole} (h : missingOf m hs = .noneIf as) : ∀ x ∈ hs, x ∈ as ∧ m.isAssumed x = true := by
  simp only [missingOf, List.partition_eq_filter_filter] at h
  split at h
  · cases h
  · next e =>
    cases h
    simp only [Prod.mk.injEq] at e
    intro x hx
    have := List.filter_eq_nil_iff.1 e.2 x hx
    have hm : m.isAssumed x = true := by simpa using this
    exact ⟨e.1 ▸ List.mem_filter.2 ⟨hx, hm⟩, hm⟩
  · cases h

/-! The far end can say "no" too when a walk stays in one program. Today `Reach.back` asks for a question that skips nothing. -/

theorem flip_skip {q : Query} {s t : State} {l : Link} (hs : q.skip s = false) (h : Takes q s t l) : Takes q.flip t s l := by
  obtain ⟨-, w, hw, hp, hr, hn, ht⟩ := h
  refine ⟨hs, w.flip, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [Wire.flip, ht], hr, ?_, ?_⟩
  · cases hb : w.back <;> simp_all [Wire.flip, Wire.given, Link.near, Link.far, End.other]
  · cases s; cases hb : w.back <;> simp_all [Wire.flip, Wire.given, Link.near, Link.far, End.other]

theorem back_skip {q : Query} {W : World} {a b : State} (ha : q.skip a = false) (h : Reach q W [a] b) :
    Reach q.flip W [b] a ∧ q.skip b = false := by
  obtain ⟨n, h⟩ := h
  induction h with
  | here hs => simp at hs; subst hs; exact ⟨.here List.mem_cons_self, ha⟩
  | hop _ hl ht ih => exact ⟨((Reach.here List.mem_cons_self).hop hl (flip_skip ih.2 ht)).trans ih.1, ht.1⟩

#print axioms missing_none
#print axioms missing_noneIf
#print axioms back_skip
end DesignA
