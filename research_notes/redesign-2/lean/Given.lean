module
public import Mitos.Answer
public import Mitos.Sound
public import Mitos.Search
meta import Mitos.Search
@[expose] public section
/-! What an answer says, with the core as it is today: gaps and assumptions, groups of certainty, programs. -/
namespace Redesign
open Mitos

/-! ### Assumptions: holes that do not open an answer, but that it has to name -/
variable {G : Graph} {q : Query} {starts : List State}

/-- A lookup of this answer falls into `h`. The same test as `Answer.holes`. -/
def hit (a : Answer G q starts) (h : Hole) : Bool :=
  q.wires.any fun w => w.rel == h.rel && a.states.any fun s => w.source == s.point && (h.side w.given).has G.ledger.inGroup s.name

/-- The assumptions that an answer has to name. -/
def assumed (a : Answer G q starts) (as : List Hole) : List Hole := as.filter (hit a)

/-- Each true link is known, or in a gap, or under an assumption. -/
def Spoken (L : Ledger) (as : List Hole) (rels : List String) (W : World) : Prop :=
  ∀ l, W l → l.rel ∈ rels → l ∈ L.links ∨ (∃ h ∈ L.holes rels, h.covers L.inGroup l = true) ∨ ∃ h ∈ as, h.covers L.inGroup l = true

/-- **`missing: none, if <the named assumptions>`.** What such an answer lacks, the code lacks, unless a true link lies under an assumption that the
answer names. An assumption that it does not name does not matter. -/
theorem none_missing (a : Answer G q starts) (hc : a.complete = true) {as : List Hole} {W : World} (hs : Spoken G.ledger as a.rels W)
    (hn : ∀ h ∈ assumed a as, ∀ l, W l → h.covers G.ledger.inGroup l = false) {t : State} (ht : t ∉ a.states) : ¬ Reach q W starts t := by
  rintro ⟨n, r⟩
  suffices H : ReachIn q (· ∈ G.ledger.links) starts n t from
    ht (a.mem_states.2 ((a.least H).imp fun _ x => x.1))
  clear ht
  induction r with
  | here h => exact .here h
  | @hop n s t l _ hl ht ih =>
    have hs' : s ∈ a.states := a.mem_states.2 ((a.least ih).imp fun _ x => x.1)
    refine .hop ih ?_ ht
    rcases hs l hl (a.followed hs' ht) with h | h | ⟨h, hh, hv⟩
    · exact h
    · exact a.has_link hc (W := (· = l)) (by rintro x rfl -; exact .inr h) hs' rfl ht
    · have : hit a h = true := by
        obtain ⟨-, w, hw, hp, hr, hn, -⟩ := ht
        have hv' := hv
        simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hv'
        refine List.any_eq_true.2 ⟨w, hw, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        refine ⟨(hv'.1.1.trans hr).symm, s, hs', hp, ?_⟩
        cases hb : w.back <;> simp_all [Wire.given, Hole.side, Link.near]
      have := hn h (List.mem_filter.2 ⟨hh, this⟩) l hl
      rw [hv] at this; cases this

/-! ### Certainty: the same walk over fewer links -/

/-- The ledger with only the links that `keep` lets through, such as those that the source names. -/
def only (L : Ledger) (keep : Link → Bool) : Ledger := { L with parts := L.parts.map fun p => { p with links := p.links.filter keep } }

theorem mem_only {L : Ledger} {keep} {l : Link} : l ∈ (only L keep).links ↔ l ∈ L.links ∧ keep l = true := by
  simp only [only, Ledger.links, List.flatMap_map, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨p, hp, hl, hk⟩; exact ⟨⟨p, hp, hl⟩, hk⟩
  · rintro ⟨⟨p, hp, hl⟩, hk⟩; exact ⟨p, hp, hl, hk⟩

/-- **A name is in a group exactly if a way of only such links leads there.** -/
theorem group_iff {L : Ledger} {keep : Link → Bool} (a : Answer (.of (only L keep)) q starts) {t : State} :
    t ∈ a.states ↔ Reach q (fun l => l ∈ L.links ∧ keep l = true) starts t := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := a.mem_states.1 h
    exact ⟨_, a.sound (fun _ _ _ _ hm hp => mem_only.1 (a.parent_mem hm hp)) hk⟩
  · rintro ⟨n, r⟩
    exact a.mem_states.2 ((a.least (G := .of (only L keep)) (r.mono fun l h => mem_only.2 h)).imp fun _ x => x.1)

/-! ### Programs (#1963): the program is a part of the point, and `skip` drops what it does not have. The core does not change. -/

structure Prog where
  name : String
  /-- Whether this program has the name: its package is imported, maybe through others, or it is no name of a package that is read. -/
  has : Name → Bool

def Prog.point (p : Prog) (point : String) : String := s!"{point} in {p.name}"

/-- Each wire once for each program. Only over a thing that is no code, such as an operation, does a walk get into another program. -/
def inPrograms (ps : List Prog) (isCode : String → Bool) (ws : List Wire) : Query where
  wires := ws.flatMap fun w => match isCode w.source, isCode w.target with
    | true, true => ps.map fun p => { w with source := p.point w.source, target := p.point w.target }
    | true, false => ps.map fun p => { w with source := p.point w.source }
    | false, true => ps.map fun p => { w with target := p.point w.target }
    | false, false => [w]
  skip s := ps.any fun p => s.point.endsWith s!" in {p.name}" && !p.has s.name

/-- **The program takes no way away that can happen**, if each link that a run takes ends in what the program has. -/
theorem program_keeps {ws : List Wire} {has : State → Bool} {W : World} {t : State} (h : ∀ s t l, W l → Takes { wires := ws } s t l → has t = true)
    (r : Reach { wires := ws } W starts t) : Reach { wires := ws, skip := fun s => !has s } W starts t := by
  obtain ⟨n, r⟩ := r
  induction r with
  | here hs => exact .here hs
  | hop _ hl ht ih => exact ih.hop hl ⟨by simp [h _ _ _ hl ht], ht.2⟩

private def L63 : Ledger where
  units := ["m"]
  parts := [{ unit := "m", read := ["uses", "can-be", "sends", "serves"]
              links := [⟨"uses", "cmd/p.main", "lib.Go", ""⟩, ⟨"uses", "lib.Go", "lib.H.Run", ""⟩, ⟨"can-be", "lib.H.Run", "cmd/p.T.Run", ""⟩,
                ⟨"can-be", "lib.H.Run", "cmd/q.T.Run", ""⟩, ⟨"uses", "cmd/q.T.Run", "cmd/q.only_q", ""⟩, ⟨"uses", "cmd/p.T.Run", "cmd/p.only_p", ""⟩,
                ⟨"sends", "cmd/p.only_p", "S/Op", ""⟩, ⟨"serves", "cmd/q.srv", "S/Op", ""⟩] }]
private def ws63 : List Wire := [⟨"code", "uses", false, "code"⟩, ⟨"code", "can-be", false, "code"⟩, ⟨"code", "sends", false, "op"⟩, ⟨"op", "serves", true, "code"⟩]
private def reached (q : Query) (s : State) : List String := ((ask (.of L63) q [s]).map (·.states.map (·.name))).getD []
private def ps63 : List Prog := [⟨"cmd/p", fun n => !n.startsWith "cmd/q."⟩, ⟨"cmd/q", fun n => !n.startsWith "cmd/p."⟩]
-- Today: YES, and wrong.
#guard (reached { wires := ws63 } ⟨"code", "cmd/p.main"⟩).contains "cmd/q.only_q"
-- With programs: NO, and the way over the operation into the other program stays.
#guard let r := reached (inPrograms ps63 (· == "code") ws63) ⟨"code in cmd/p", "cmd/p.main"⟩
  !r.contains "cmd/q.only_q" && r.contains "cmd/q.srv" && r.contains "cmd/p.only_p"

#print axioms none_missing
#print axioms group_iff
#print axioms program_keeps
end Redesign
