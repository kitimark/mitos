import Mitos.Answer
import Mitos.Find
/-! The data and the boundaries of the design. It compiles. `Mitos` here is the core of today. -/
namespace Design
open Mitos

/-! ### What a reader writes: one part for each unit -/
abbrev RuleId := String
structure Place where
  path : String
  line : Nat := 0
  deriving DecidableEq, Hashable, Repr

/-- As `Mitos.Link`, with the rule that found it. Neither the place nor the rule is part of what is true. -/
structure Link where
  rel : String
  src : Name
  dst : Name
  at_ : Place
  by_ : RuleId
  deriving DecidableEq, Hashable, Repr

/-- As `Mitos.Hole`. The rule says if it opens an answer or is a written sentence. `detail` is only for what differs from place to place. -/
structure Gap where
  rel : String
  src : Region := .any
  dst : Region := .any
  at_ : Place
  by_ : RuleId
  detail : String := ""
  deriving DecidableEq, Hashable, Repr

/-- What the type checker says that a written word is. -/
inductive Means where
  | name (n : Name)  -- something with a name in Mitos
  | other            -- a local variable, a field, a word of another library
  | unknown          -- the type checker does not know
  deriving DecidableEq, Repr

structure Mention where
  at_ : Place
  word : String
  means : Means
  /-- The declaration around it. -/
  inside : Name
  test : Bool := false
  deriving Repr

structure FileRead where
  path : String
  hash : UInt64
  compiles : Bool := true
  deriving Repr

structure Part where
  unit : String
  basis : String               -- "Go's type checker (go1.27.5, linux/amd64)"
  files : List FileRead        -- in place of the line `read`
  rels : List String
  links : List Link := []
  gaps : List Gap := []
  mentions : List Mention := []

/-! ### `uses`: each written word is accounted for -/
structure Hit where
  at_ : Place
  word : String
  /-- It stands in a comment or in a string. -/
  text : Bool := false
  deriving Repr

structure Written where
  users : List Mention := []
  tests : List Mention := []
  text : List Hit := []
  /-- No type checker says what it is. The answer is open at these lines, and nowhere else. -/
  unread : List Hit := []

inductive Fate where | user (m : Mention) | other | text | unread

/-- `alike` has the name that was asked for, and what counts as one with it. -/
def fate (ms : List Mention) (alike : List Name) (h : Hit) : Fate :=
  match ms.filter fun m => m.at_ == h.at_ && m.word == h.word with
  | [] => if h.text then .text else .unread
  | here => match here.find? fun m => match m.means with | .name n => alike.contains n | _ => false with
    | some m => .user m
    | none => if here.any (·.means == .unknown) then .unread else .other

/-- No hit goes away without a word: it is `other` only if the type checker said so for each word like it on this line. -/
theorem fate_other {ms : List Mention} {alike : List Name} {h : Hit} (e : fate ms alike h = .other) :
    ∃ m ∈ ms, m.at_ = h.at_ ∧ m.word = h.word ∧ (m.means = .other ∨ ∃ n, m.means = .name n ∧ n ∉ alike) := by
  unfold fate at e
  split at e
  · split at e <;> cases e
  · next hne =>
    split at e
    · cases e
    · next hf =>
      split at e
      · cases e
      · next hu =>
        obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
        have hk := List.mem_filter.1 hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        have h1 := List.find?_eq_none.1 hf m hm
        refine ⟨m, hk.1, hk.2.1, hk.2.2, ?_⟩
        cases hd : m.means with
        | other => exact .inl rfl
        | name n => exact .inr ⟨n, rfl, by simpa [hd] using h1⟩
        | unknown => exact absurd (List.any_eq_true.2 ⟨m, hm, by simp [hd]⟩) hu
#print axioms fate_other

/-! ### The answer: one type for `uses`, `ask` and `ask --to`, one printer for text and one for JSON -/
inductive Grade where | written | fits | wide deriving DecidableEq, Repr
structure Row where
  name : Name
  at_ : Place
  code : String
structure Group where
  grade : Grade
  through : String        -- "fmt.Stringer.String, one of 275 types"
  rows : List Row
structure Doubt where
  by_ : RuleId
  says : String
  at_ : List Place        -- the nearest three
  count : Nat
  next : String
inductive Word where | yes | no | unknown | list deriving Repr
structure Reply where
  asked : String
  word : Word
  opens : List Doubt      -- "can be missing"
  cited : List Doubt      -- "none missing, unless"
  groups : List Group     -- surest first
  tests : List Row
  text : List Row
  basis : List String
  next : List String

/-! ### 1963: two programs that share a library. Only the wires and `skip` change. -/
def l (a b : Name) (r := "uses") : Mitos.Link := ⟨r, a, b, ""⟩
def ledger : Ledger := { units := ["m"], parts := [{ unit := "m", read := ["uses", "can-be", "sends", "serves"], links := [
  l "cmd/p.main" "lib.Go", l "cmd/q.main" "lib.Go", l "lib.Go" "lib.H.Run", l "lib.H.Run" "cmd/p.T.Run" "can-be", l "lib.H.Run" "cmd/q.T.Run" "can-be",
  l "cmd/q.T.Run" "cmd/q.only_q", l "cmd/p.T.Run" "/q.Q/Do" "sends", l "cmd/q.serve" "/q.Q/Do" "serves"] }] }
/-- "code" is in the program that was asked about. After an operation the code can be in any program. -/
def program (imports : Name → Bool) : Query where
  wires := [⟨"code", "uses", false, "code"⟩, ⟨"code", "can-be", false, "code"⟩, ⟨"code", "sends", false, "operation"⟩, ⟨"operation", "serves", true, "code elsewhere"⟩,
    ⟨"code elsewhere", "uses", false, "code elsewhere"⟩, ⟨"code elsewhere", "can-be", false, "code elsewhere"⟩]
  skip s := s.point == "code" && !imports s.name
def reached (q : Query) : List Name := ((ask (.of ledger) q [⟨"code", "cmd/p.main"⟩]).map fun a => a.states.map (·.name)).getD []
#guard (reached (program fun _ => true)).contains "cmd/q.only_q"
#guard !(reached (program fun n => !n.startsWith "cmd/q")).contains "cmd/q.only_q"
#guard (reached (program fun n => !n.startsWith "cmd/q")).contains "cmd/q.serve"
end Design
