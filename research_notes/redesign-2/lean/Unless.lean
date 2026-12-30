import Mitos.Answer
import Mitos.Sound

/-! What an answer says, and when it is right. To review it, read `Says`, `Part.Told`, `Gap.Idle`, `Missing` and the statements. -/

namespace Redesign
open Mitos Std

/-! ### The rule book: one row for each thing that a reader can say -/

/-- How much a link rests on. -/
inductive Grade where
  | written  -- the code names it at this place
  | fits     -- a type or a stored value fits, so it can run here. Nobody saw that it does
  | wide     -- it fits only by a name, by a form, through a test double, or through something that takes everything
  deriving DecidableEq, Repr

def Grade.num : Grade → Nat | .written => 0 | .fits => 1 | .wide => 2

inductive Effect where
  | finds (g : Grade)  -- it makes links
  | unless             -- a written sentence says that no link is missing here
  | opens              -- a link can be missing at this place, and a look at it settles that
  deriving DecidableEq, Repr

structure Rule where
  id : String
  /-- The sentence of an answer, such as "the library calls more than the methods that its parameter names". -/
  says : String
  effect : Effect
  /-- What to do next, with `{at}` for the place. -/
  next : String := ""
  /-- Where the sentence was seen to fail. `mitos why <id>` prints it. -/
  broke : List String := []
  deriving Repr

/-! ### Truth. A place or a rule is no part of it. -/

abbrev Says := String → Name → Name → Prop
def Says.world (S : Says) : World := fun l => S l.rel l.src l.dst
def Has (ls : List Link) (l : Link) : Prop := ∃ k ∈ ls, k.rel = l.rel ∧ k.src = l.src ∧ k.dst = l.dst

/-- **Trusted**, for each part: a true link is in the part, or one of its gaps has it. -/
def _root_.Mitos.Part.Told (g : Groups) (p : Part) (S : Says) : Prop :=
  ∀ l, S.world l → l.rel ∈ p.read → Has p.links l ∨ ∃ h ∈ p.holes, h.covers g l = true

/-- The sentence of a gap holds: it hides no link. -/
def Idle (L : Ledger) (S : Says) (h : Hole) : Prop := ∀ l, S.world l → h.covers L.inGroup l = true → Has L.links l

/-! ### The first line of an answer -/

variable {G : Graph} {q : Query} {starts : List State}

/-- What the answer says of names that it lacks. -/
inductive Missing where
  | none
  | unless (gs : List Hole)
  | can (places : List Hole) (gs : List Hole)

def missing (opens : Hole → Bool) (a : Answer G q starts) : Missing :=
  match a.holes.filter opens, a.holes.filter (!opens ·) with
  | [], [] => .none
  | [], g :: gs => .unless (g :: gs)
  | p :: ps, gs => .can (p :: ps) gs

theorem Takes.of_ends {s t : State} {l k : Link} (h : Takes q s t l) (hr : k.rel = l.rel) (hs : k.src = l.src) (hd : k.dst = l.dst) : Takes q s t k := by
  obtain ⟨h0, w, hw, hp, h1, h2, h3⟩ := h
  refine ⟨h0, w, hw, hp, hr.trans h1, ?_, ?_⟩
  · rw [← h2]; cases w.given <;> simp [Link.near, hs, hd]
  · rw [h3]; congr 1; unfold Link.far; cases w.given <;> simp [Link.near, End.other, hs, hd]

theorem accounted (L : Ledger) (rels : List String) (S : String → Says) (ht : ∀ p ∈ L.given rels, p.Told L.inGroup (S p.unit))
    {u : String} {l : Link} (hu : u ∈ L.units) (hl : (S u).world l) (hr : l.rel ∈ rels) :
    Has L.links l ∨ ∃ h ∈ L.holes rels, h.covers L.inGroup l = true := by
  -- Put the place of a known link in, and the theorem of today does the rest.
  have h := L.accounted rels (fun u x => (S u).world x ∧ (Has L.links x → x ∈ L.links) ∧ ∀ p ∈ L.parts, Has p.links x → x ∈ p.links) ?_
  · by_cases hk : ∃ k, (Has L.links l → k ∈ L.links) ∧ k.rel = l.rel ∧ k.src = l.src ∧ k.dst = l.dst ∧ ∀ p ∈ L.parts, Has p.links k → k ∈ p.links
    · obtain ⟨k, -, h1, h2, h3, h4⟩ := hk
      have hall : Has L.links k → k ∈ L.links := by
        rintro ⟨x, hx, e⟩
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
        exact List.mem_flatMap.2 ⟨p, hp, h4 p hp ⟨x, hx, e⟩⟩
      rcases h k ⟨u, hu, by simpa [Says.world, h1, h2, h3] using hl, hall, h4⟩ (h1 ▸ hr) with h | ⟨o, ho, hc⟩
      · exact .inl ⟨k, h, h1, h2, h3⟩
      · exact .inr ⟨o, ho, by simpa [Hole.covers, h1, h2, h3] using hc⟩
    · by_cases hn : Has L.links l
      · exact .inl hn
      · refine absurd ⟨l, fun h => absurd h hn, rfl, rfl, rfl, fun p hp hx => absurd ?_ hn⟩ hk
        obtain ⟨x, hx, e⟩ := hx; exact ⟨x, List.mem_flatMap.2 ⟨p, hp, hx⟩, e⟩
  · rintro p hp x ⟨hx, -, h2⟩ hr
    exact (ht p hp x hx hr).imp (h2 p (List.mem_filter.1 hp).1) id

/-- All that the code can say of its units. -/
def Code (G : Graph) (S : String → Says) : World := fun l => ∃ u ∈ G.ledger.units, (S u).world l

/-- **What is not in an answer is not in the code, unless a cited sentence is false.** -/
theorem none_unless (a : Answer G q starts) (S : String → Says) (ht : ∀ p ∈ a.given, p.Told G.ledger.inGroup (S p.unit))
    (hi : ∀ g ∈ a.holes, ∀ u ∈ G.ledger.units, Idle G.ledger (S u) g) {t : State} (h : t ∉ a.states) :
    ¬ Reach q (Code G S) starts t := by
  rintro ⟨n, r⟩
  suffices H : ReachIn q (· ∈ G.ledger.links) starts n t from
    h (a.mem_states.2 ((a.least H).imp fun _ x => x.1))
  clear h
  induction r with
  | here hs => exact .here hs
  | hop r hl hT ih =>
    rename_i s t l
    obtain ⟨u, hu, hl⟩ := hl
    have hs : s ∈ a.states := a.mem_states.2 ((a.least ih).imp fun _ x => x.1)
    have known : Has G.ledger.links l := by
      rcases accounted G.ledger a.rels S ht hu hl (a.followed hs hT) with h | ⟨g, hg, hc⟩
      · exact h
      · refine hi g (List.mem_filter.2 ⟨hg, ?_⟩) u hu l hl hc
        obtain ⟨-, w, hw, hp, hr, hn, -⟩ := hT
        simp only [Hole.covers, Bool.and_eq_true, beq_iff_eq] at hc
        refine List.any_eq_true.2 ⟨w, hw, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        refine ⟨(hc.1.1.trans hr).symm, s, hs, hp, ?_⟩
        cases hb : w.back <;> simp_all [Wire.given, Hole.side, Link.near]
    obtain ⟨k, hk, h1, h2, h3⟩ := known
    exact .hop ih hk (Takes.of_ends hT h1 h2 h3)

/-- The word `none` needs only that the parts tell the truth, -/
theorem missing_none {opens : Hole → Bool} {a : Answer G q starts} (hm : missing opens a = .none) (S : String → Says)
    (ht : ∀ p ∈ a.given, p.Told G.ledger.inGroup (S p.unit)) {t : State} (h : t ∉ a.states) : ¬ Reach q (Code G S) starts t := by
  refine none_unless a S ht (fun g hg => ?_) h
  unfold missing at hm
  split at hm <;> try cases hm
  next h1 h2 => cases ho : opens g
                · have := List.filter_eq_nil_iff.1 h2 g hg; simp [ho] at this
                · exact absurd ho (List.filter_eq_nil_iff.1 h1 g hg)

/-- and `unless` needs the sentences that it prints, and no other. -/
theorem missing_unless {opens : Hole → Bool} {a : Answer G q starts} {gs : List Hole} (hm : missing opens a = .unless gs) (S : String → Says)
    (ht : ∀ p ∈ a.given, p.Told G.ledger.inGroup (S p.unit)) (hi : ∀ g ∈ gs, ∀ u ∈ G.ledger.units, Idle G.ledger (S u) g)
    {t : State} (h : t ∉ a.states) : ¬ Reach q (Code G S) starts t := by
  refine none_unless a S ht (fun g hg => ?_) h
  unfold missing at hm
  split at hm <;> try cases hm
  next h1 h2 => refine hi g (h2 ▸ List.mem_filter.2 ⟨hg, ?_⟩)
                cases ho : opens g
                · rfl
                · exact absurd ho (List.filter_eq_nil_iff.1 h1 g hg)

/-- **A link is never dropped in silence.** A part that leaves links out and has a gap over each of them still tells the truth. -/
theorem told_drop {g : Groups} {p : Part} {S : Says} (h : p.Told g S) (keep : Link → Bool) (new : List Hole)
    (hn : ∀ l ∈ p.links, keep l = false → ∃ o ∈ new, o.covers g l = true) :
    ({ p with links := p.links.filter keep, holes := new ++ p.holes } : Part).Told g S := by
  intro l hl hr
  rcases h l hl hr with ⟨k, hk, h1, h2, h3⟩ | ⟨o, ho, hc⟩
  · cases hb : keep k
    · obtain ⟨o, ho, hc⟩ := hn k hk hb
      exact .inr ⟨o, List.mem_append_left _ ho, by simpa [Hole.covers, h1, h2, h3] using hc⟩
    · exact .inl ⟨k, List.mem_filter.2 ⟨hk, hb⟩, h1, h2, h3⟩
  · exact .inr ⟨o, List.mem_append_right _ ho, hc⟩

/-! ### The second line: how sure a name is. The same walk, over fewer links. -/

def only (G : Graph) (keep : Link → Bool) : Graph :=
  .of { G.ledger with parts := G.ledger.parts.map fun p => { p with links := p.links.filter keep } }

theorem mem_only {keep : Link → Bool} {l : Link} : l ∈ (only G keep).ledger.links ↔ l ∈ G.ledger.links ∧ keep l = true := by
  simp only [only, Graph.of, Ledger.links, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hl⟩; have := List.mem_filter.1 hl; exact ⟨⟨p, hp, this.1⟩, this.2⟩
  · rintro ⟨⟨p, hp, hl⟩, hk⟩; exact ⟨_, ⟨p, hp, rfl⟩, List.mem_filter.2 ⟨hl, hk⟩⟩

/-- A name of this group is reached as soon as the links of this grade or better are true. No other link has to be. -/
theorem sure {keep : Link → Bool} (b : Answer (only G keep) q starts) {W : World} (hW : ∀ l ∈ G.ledger.links, keep l = true → W l)
    {t : State} (h : t ∈ b.states) : Reach q W starts t := by
  obtain ⟨k, hk⟩ := b.mem_states.1 h
  exact ⟨_, b.sound (fun t k s l hk hp => let h := mem_only.1 (b.parent_mem hk hp); hW l h.1 h.2) hk⟩

/-- A name that is not in it has no way by such links: "only through ..." is true of the facts. -/
theorem only_through {keep : Link → Bool} (b : Answer (only G keep) q starts) {t : State} (h : t ∉ b.states) :
    ¬ Reach q (fun l => l ∈ G.ledger.links ∧ keep l = true) starts t := fun ⟨_, r⟩ =>
  h (b.mem_states.2 ((b.least (r.mono fun _ h => mem_only.2 h)).imp fun _ x => x.1))

/-! ### A step that cannot happen, such as one into a package that this program does not import -/

theorem skip_safe {W : World} (out : State → Bool) (h : ∀ t, Reach q W starts t → out t = false) {t : State} :
    Reach { q with skip := fun s => q.skip s || out s } W starts t ↔ Reach q W starts t := by
  constructor
  · rintro ⟨n, r⟩; refine ⟨n, ?_⟩
    induction r with
    | here hs => exact .here hs
    | hop _ hl ht ih => exact .hop ih hl ⟨by have := ht.1; simp at this; exact this.1, ht.2⟩
  · rintro ⟨n, r⟩; refine ⟨n, ?_⟩
    induction r with
    | here hs => exact .here hs
    | hop r hl ht ih => exact .hop ih hl ⟨by simp [ht.1, h _ ⟨_, .hop r hl ht⟩], ht.2⟩

/-! ### It is not empty: 1959, form 1 -/

def rules : List Rule := [
  { id := "go.names", says := "the code names it", effect := .finds .written },
  { id := "go.lib-any", says := "a library finds a method of a value that a function with type parameters gave it", effect := .unless, next := "read {at}", broke := ["#1959, form 1"] }]
def opens (h : Hole) : Bool := !rules.any fun r => r.id == h.why && r.effect == .unless
def L1959 : Ledger := { units := ["m"], parts := [{ unit := "m", read := ["uses"], links := [⟨"uses", "x.start", "x.show", "x.go:4"⟩], holes := [{ rel := "uses", src := .name "x.show", why := "go.lib-any" }] }] }
def ask1959 : Query := { wires := [⟨"code", "uses", false, "code"⟩] }
def shown (o : Option String) : String := o.getD "failed"

def head (L : Ledger) (s : String) : Option String := do
  let m := HashMap.ofList [((⟨"code", s⟩ : State), ({ depth := 0 } : Mark)), (⟨"code", "x.show"⟩, { depth := 1, parent := some (⟨"code", s⟩, ⟨"uses", s, "x.show", "x.go:4"⟩) })]
  if h : (rooted [⟨"code", s⟩] m && grounded (.of L) ask1959 [⟨"code", s⟩] m && closed (.of L) ask1959 m) = true then
    return match missing opens (⟨m, h⟩ : Answer (.of L) ask1959 [⟨"code", s⟩]) with
      | .none => "none" | .unless gs => s!"none, unless {gs.map (·.why)}" | .can ps _ => s!"can be: {ps.map (·.why)}"
  else none

/-- info: some "none, unless [go.lib-any]" -/
#guard_msgs in #eval head L1959 "x.start"
/-- info: some "none" -/
#guard_msgs in #eval head { L1959 with parts := L1959.parts.map ({ · with holes := [] }) } "x.start"
/-- info: some "can be: [x.go:9 does not compile]" -/
#guard_msgs in #eval head { L1959 with parts := L1959.parts.map ({ · with holes := [{ rel := "uses", src := .name "x.show", why := "x.go:9 does not compile" }] }) } "x.start"
/-- info: some "can be: [nobody read `uses` in m]" -/
#guard_msgs in #eval head { L1959 with parts := L1959.parts.map ({ · with read := [] }) } "x.start"

/-- The sentence is what stands between the answer and the truth: `start` does reach `target` if the library calls `String`. -/
def S1959 : Says := fun r a b => r = "uses" ∧ ((a = "x.start" ∧ b = "x.show") ∨ (a = "x.show" ∧ b = "x.T.String"))
example : ∀ p ∈ L1959.parts, p.Told L1959.inGroup S1959 := by
  simp only [L1959, List.mem_singleton]
  rintro p rfl l ⟨hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ -
  · exact .inl ⟨_, List.mem_singleton.2 rfl, hr.symm, h1.symm, h2.symm⟩
  · exact .inr ⟨_, List.mem_singleton.2 rfl, by simp [Hole.covers, Region.has, hr, h1]⟩
example : ¬ Idle L1959 S1959 { rel := "uses", src := .name "x.show", why := "go.lib-any" } := fun h => by
  obtain ⟨k, hk, -, h1, -⟩ := h ⟨"uses", "x.show", "x.T.String", ""⟩ ⟨rfl, .inr ⟨rfl, rfl⟩⟩ (by simp [Hole.covers, Region.has])
  simp [L1959, Ledger.links] at hk; subst hk; simp at h1
end Redesign

#print axioms Redesign.missing_none
#print axioms Redesign.missing_unless
#print axioms Redesign.told_drop
#print axioms Redesign.sure
#print axioms Redesign.only_through
#print axioms Redesign.skip_safe
