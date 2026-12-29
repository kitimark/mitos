module

@[expose] public section

/-!
The client requests one of two comments. The histories below are an offline reference
for a snapshot of one PR's owner comments, after the trusted adapter's identity and
application checks. They grant no authority to a client or to a PR checkout.
-/

namespace PR

inductive Action where
  | land | hold
  deriving Repr, DecidableEq

def Action.body : Action → String
  | .land => "/land"
  | .hold => "/hold"

structure Request where
  action : Action
  number : Nat
  post : Bool
  deriving Repr, DecidableEq

def Request.argv (r : Request) : List String :=
  let n := toString r.number
  let args := match r.action with
    | .land => ["land", n]
    | .hold => ["hold", n]
  args ++ if r.post then ["--post"] else []

/-- Only accept the canonical positive decimal target, with no extra positionals or flags. -/
def parse (args : List String) : Option Request := do
  let raw ← args[1]?
  let n ← raw.toNat?
  guard (n > 0)
  let actions : List Action := [.land, .hold]
  (actions.flatMap fun a => [Request.mk a n false, Request.mk a n true]).find? (·.argv == args)

theorem parse_exact {args : List String} {r : Request} (h : parse args = some r) :
    r.argv = args ∧ 0 < r.number := by
  simp only [parse, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨_, _, _, _, _, hg, hs⟩
  have he := List.find?_some hs
  refine ⟨eq_of_beq he, ?_⟩
  have hm := List.mem_of_find?_eq_some hs
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨_, _, rfl | rfl⟩ := hm <;> simpa [guard, Nat.pos_iff_ne_zero] using hg

/-- In particular, a default preview cannot produce a request with permission to post. -/
theorem post_explicit {args : List String} {r : Request} (h : parse args = some r)
    (write : r.post = true) : "--post" ∈ args := by
  rw [← (parse_exact h).1]
  simp [Request.argv, write]

inductive LandWord where
  | land | hold
  deriving DecidableEq, Repr

/-- Match land.py's exact outer whitespace set, including CR and LF. -/
def landWord (body : String) : Option LandWord :=
  match body.trimAscii.toString with
  | "/land" => some .land
  | "/hold" => some .hold
  | _ => none

structure Comment where
  id : Nat
  body : String
  edited : Bool
  deriving DecidableEq, Repr

/-- An edited original cannot start Land. A later hold or retry still withdraws it,
even when that later comment was edited. Keep both facts in Land's projection. -/
def landHistory (rows : List Comment) : List (Nat × LandWord × Bool) :=
  rows.filterMap fun c => (landWord c.body).map (c.id, ·, c.edited)

def visible (id : Nat) (rows : List Comment) : Bool :=
  let history := landHistory rows
  history.contains (id, .land, false) && history.all (·.1 ≤ id)

theorem visible_iff {id : Nat} {rows : List Comment} :
    visible id rows ↔ (id, .land, false) ∈ landHistory rows ∧
      ∀ e ∈ landHistory rows, e.1 ≤ id := by
  simp [visible]

/-- Inserting a comment that is no Land word, at any position, preserves the entire Land
history, edited or not. -/
theorem other_preserves_land (xs ys : List Comment) {c : Comment}
    (h : landWord c.body = none) :
    landHistory (xs ++ c :: ys) = landHistory (xs ++ ys) := by
  simp [landHistory, h]

theorem other_preserves_visible (id : Nat) (xs ys : List Comment) {c : Comment}
    (h : landWord c.body = none) :
    visible id (xs ++ c :: ys) = visible id (xs ++ ys) := by
  simp only [visible, other_preserves_land xs ys h]

end PR
