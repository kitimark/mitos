module

public import Mitos.Ledger

@[expose] public section

/-!
# A question is a table of wires, and the walk that it means
-/

namespace Mitos

/-- "From a `source`, follow `rel` to a `target`." With `back`, the link points the other way. -/
structure Wire where
  source : String
  rel : String
  back : Bool := false
  target : String
  deriving DecidableEq, Repr

def Wire.given (w : Wire) : End := if w.back then .dst else .src
def Wire.flip (w : Wire) : Wire := ⟨w.target, w.rel, !w.back, w.source⟩

/-- Where a walk stands: a kind of thing, and its name. -/
structure State where
  point : String
  name : Name
  deriving DecidableEq, Hashable, Repr

structure Query where
  wires : List Wire
  /-- States that the walk does not enter, for "is there a way around this?". -/
  skip : State → Bool := fun _ => false

/-- The relations that the question can follow. -/
def Query.rels (q : Query) : List String := (q.wires.map (·.rel)).eraseDups

/-- The same question from the other end. -/
def Query.flip (q : Query) : Query := ⟨q.wires.map Wire.flip, q.skip⟩

def Query.without (q : Query) (m : State) : Query := ⟨q.wires, fun s => q.skip s || s == m⟩

/-- The link `l` takes the question `q` from `s` to `t`. -/
def Takes (q : Query) (s t : State) (l : Link) : Prop :=
  q.skip t = false ∧ ∃ w ∈ q.wires, w.source = s.point ∧ l.rel = w.rel ∧ l.near w.given = s.name ∧
    t = ⟨w.target, l.far w.given⟩

instance (q : Query) (s t : State) (l : Link) : Decidable (Takes q s t l) := by
  unfold Takes; exact inferInstance

/-- `ReachIn q W starts n t`: there is a way of `n` true links to `t`. This and `Takes` are the specification. -/
inductive ReachIn (q : Query) (W : World) (starts : List State) : Nat → State → Prop where
  | here {s} : s ∈ starts → ReachIn q W starts 0 s
  | hop {n s t l} : ReachIn q W starts n s → W l → Takes q s t l → ReachIn q W starts (n + 1) t

def Reach (q : Query) (W : World) (starts : List State) (t : State) : Prop := ∃ n, ReachIn q W starts n t

end Mitos
