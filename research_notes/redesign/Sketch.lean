import Std.Data.HashMap

/-!
# Mitos as a ledger and a walk

A *reader* is any program that knows a language or a tool. It writes links, and it says what it could
not read. The *ledger* keeps both. A question is a start and a few *steps*. One *walk* answers every
question, and one theorem says what "complete" means for all of them.

Modules in the real tree, in import order:

| Module            | Owns                                      | Knows about         |
|-------------------|-------------------------------------------|---------------------|
| `Mitos.Ledger`    | links, holes, reports, units, admission   | nothing             |
| `Mitos.Index`     | lookup by one end of a link               | Ledger              |
| `Mitos.Walk`      | steps, hops, what reachable means         | Ledger              |
| `Mitos.Answer`    | the checked answer and its extent         | Walk, Index         |
| `Mitos.Questions` | the step tables, which are data           | Walk                |
| `Mitos.Show`      | text and JSON of one answer, with a limit | Answer              |
-/

set_option autoImplicit false

namespace Mitos

/-! ## Mitos.Ledger -/

/-- What a link joins: a function, a wire operation, a module, a CI lane. Its parts are compared whole. -/
abbrev Name := List String

/-- Bytes of one file at one Git blob, with their text. -/
structure Place where
  repo : String
  path : String
  blob : String
  start : Nat
  len : Nat
  text : String
  deriving DecidableEq, Hashable, Repr

/-- One fact. `unit` is what the reader was run on, such as one Lake package or one Go build. -/
structure Link where
  unit : String
  rel : String
  src : Name
  dst : Name
  place : Place
  reader : String
  deriving DecidableEq, Hashable, Repr

/-- The end of a link that a lookup already has. -/
inductive End where
  | src | dst
  deriving DecidableEq, Hashable, Repr

def Link.near (l : Link) : End → Name
  | .src => l.src | .dst => l.dst

def Link.far (l : Link) : End → Name
  | .src => l.dst | .dst => l.src

/-- The only kind of lookup: every link of a relation with this name at this end. -/
structure Ask where
  rel : String
  given : End
  name : Name
  deriving DecidableEq, Hashable, Repr

def Link.fits (l : Link) (a : Ask) : Bool := l.rel == a.rel && l.near a.given == a.name

/-- Links that the reader may have missed. An end that is `none` can be any name. -/
structure Hole where
  src : Option Name := none
  dst : Option Name := none
  why : String
  deriving DecidableEq, Repr

def Hole.end (h : Hole) : End → Option Name
  | .src => h.src | .dst => h.dst

def Hole.covers (h : Hole) (l : Link) : Bool := h.src.all (· == l.src) && h.dst.all (· == l.dst)

def Hole.touches (h : Hole) (a : Ask) : Bool := (h.end a.given).all (· == a.name)

/-- Who stands behind a report. A model may add links and may never close a question. -/
inductive Maker where
  | tool | text | person | model
  deriving DecidableEq, Repr

/-- "I read `rel` in `unit` from these inputs. Every link is in the ledger or under one of my holes."
That sentence is trusted, and tests check it. `inputs` is the digest of the reader and of what it read. -/
structure Report where
  unit : String
  rel : String
  /-- Each reader behind this report. An answer names them. -/
  readers : List String
  maker : Maker
  inputs : String
  holes : List Hole := []
  deriving DecidableEq, Repr

/-- Two readers of one relation in one unit give one report, with the holes of both. So a hole that only the
second one knows still opens an answer. -/
def Report.merge (p q : Report) : Report :=
  { p with readers := p.readers ++ q.readers, inputs := p.inputs ++ q.inputs, holes := p.holes ++ q.holes }

theorem Report.merge_covers {p q : Report} {l : Link}
    (h : (∃ x ∈ p.holes, x.covers l = true) ∨ ∃ x ∈ q.holes, x.covers l = true) :
    ∃ x ∈ (p.merge q).holes, x.covers l = true := by
  rcases h with ⟨x, hx, hc⟩ | ⟨x, hx, hc⟩ <;> exact ⟨x, by simp [Report.merge, hx], hc⟩

/-- A reader has to earn "I missed nothing". Until a second tool has checked it for this relation, its report
has a hole that touches every lookup. -/
def Report.untested (p : Report) : Report :=
  { p with holes := ⟨none, none, "no second tool has checked this reader"⟩ :: p.holes }

/-- `units` is what an answer is about. A relation that nobody reported on in one of them is a hole. A Go
build has no Lean imports, and that too has to be said: the runner's table of kinds is a reader. -/
structure Ledger where
  units : List String
  reports : List Report
  links : List Link

def Ledger.report? (L : Ledger) (unit rel : String) : Option Report :=
  L.reports.find? fun p => p.unit == unit && p.rel == rel && p.maker != .model

/-- Why a lookup may lack a link. `hole := none` means that nobody read this relation in this unit. -/
structure Doubt where
  unit : String
  rel : String
  hole : Option Hole
  deriving DecidableEq, Repr

def Ledger.doubts (L : Ledger) (a : Ask) : List Doubt :=
  L.units.flatMap fun u =>
    match L.report? u a.rel with
    | none => [⟨u, a.rel, none⟩]
    | some p => (p.holes.filter (·.touches a)).map fun h => ⟨u, a.rel, some h⟩

/-! ### Admission and age -/

def Place.reads (p : Place) (file : ByteArray) : Bool :=
  (file.extract p.start (p.start + p.len)).data == p.text.toUTF8.data

/-- The bytes stand at the pinned blob, the unit is one of the ledger, and its reader reported on it. Each unit and
relation has one report that counts, so none is passed over in silence. -/
def Ledger.Ok (blob : String → Option ByteArray) (L : Ledger) : Prop :=
  ((L.reports.filter (·.maker != .model)).map fun p => (p.unit, p.rel)).Nodup ∧ ∀ l ∈ L.links, (blob l.place.blob).any l.place.reads = true ∧ l.unit ∈ L.units ∧
    ∃ p ∈ L.reports, p.unit = l.unit ∧ p.rel = l.rel ∧ l.reader ∈ p.readers

instance (blob : String → Option ByteArray) (L : Ledger) : Decidable (L.Ok blob) := by
  unfold Ledger.Ok; infer_instance

/-- The one way into the store. -/
def admit (blob : String → Option ByteArray) (L : Ledger) : Except String { L : Ledger // L.Ok blob } :=
  if h : L.Ok blob then .ok ⟨L, h⟩ else .error "a link has no text, unit or report behind it, or two reports speak for one relation"

/-- After an edit, a report whose inputs changed no longer counts, and its links go with it. The unit
stays, so an old report turns into "nobody read this". -/
def Ledger.current (digest : Report → String) (L : Ledger) : Ledger :=
  let ps := L.reports.filter fun p => digest p == p.inputs
  { L with
    reports := ps
    links := L.links.filter fun l => ps.any fun p => p.unit == l.unit && p.rel == l.rel && p.readers.contains l.reader }

/-- A reader is a separate program in any language. This is all that Mitos knows of one. -/
structure Reader where
  name : String
  maker : Maker
  rels : List String
  run : (unit : String) → IO (List Report × List Link)

/-! ## Mitos.Index -/

abbrev Index := Std.HashMap Ask (List Link)

def Index.look (I : Index) (a : Ask) : List Link := I.getD a []

def Index.put (I : Index) (e : End) (l : Link) : Index :=
  let a : Ask := ⟨l.rel, e, l.near e⟩
  I.insert a (l :: I.look a)

def index : List Link → Index
  | [] => ∅
  | l :: ls => ((index ls).put .src l).put .dst l

theorem mem_look_put {I : Index} {e : End} {l x : Link} {a : Ask} :
    x ∈ (I.put e l).look a ↔ (x = l ∧ a = ⟨l.rel, e, l.near e⟩) ∨ x ∈ I.look a := by
  simp only [Index.put, Index.look, Std.HashMap.getD_insert, beq_iff_eq]
  split
  · next h => subst h; simp
  · next h => simp only [show ¬ a = _ from fun h' => h h'.symm, and_false, false_or]

/-- The index gives what a scan of the whole ledger gives. -/
theorem mem_look {ls : List Link} {a : Ask} {x : Link} :
    x ∈ (index ls).look a ↔ x ∈ ls ∧ x.fits a = true := by
  induction ls with
  | nil => simp [index, Index.look]
  | cons l ls ih =>
    obtain ⟨r, e, n⟩ := a
    simp only [index, mem_look_put, ih, Link.fits, Bool.and_eq_true, beq_iff_eq, Ask.mk.injEq,
      List.mem_cons]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h, h'⟩)
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact ⟨.inr h, h'⟩
    · rintro ⟨rfl | h, h₁, h₂⟩
      · cases e
        · exact .inr (.inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩)
        · exact .inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩
      · exact .inr (.inr ⟨h, h₁, h₂⟩)

/-! ## Mitos.Walk -/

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
  deriving DecidableEq, Repr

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

/-- One way, as its list of hops, last hop first. -/
inductive Path (T : Steps) (W : World) (start : State) : List Hop → State → Prop where
  | here : Path T W start [] start
  | hop {h : Hop} {hs : List Hop} : Path T W start hs h.before → IsHop T W h →
      Path T W start (h :: hs) h.after

theorem reach_iff_path {T : Steps} {W : World} {start s : State} :
    Reach T W start s ↔ ∃ hs, Path T W start hs s := by
  constructor
  · intro h
    induction h with
    | here => exact ⟨[], .here⟩
    | hop _ hh ih => exact let ⟨hs, hp⟩ := ih; ⟨_, .hop hp hh⟩
  · rintro ⟨hs, h⟩
    induction h with
    | here => exact .here
    | hop _ hh ih => exact .hop ih hh

/-- Take away any links, such as all those of one reader. The ways left are those that used none of them. -/
theorem withdraw_exact {T : Steps} {W : World} {keep : Link → Prop} {start s : State} {hs : List Hop} :
    Path T (fun l => W l ∧ keep l) start hs s ↔ Path T W start hs s ∧ ∀ h ∈ hs, keep h.link := by
  constructor
  · intro h
    induction h with
    | here => exact ⟨.here, by simp⟩
    | hop _ hh ih => exact ⟨.hop ih.1 (hh.mono hh.1.1), by simpa using ⟨hh.1.2, ih.2⟩⟩
  · rintro ⟨h, hk⟩
    induction h with
    | here => exact .here
    | hop _ hh ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hk
      exact .hop (ih hk.2) (hh.mono ⟨hh.1, hk.1⟩)

/-! ## Mitos.Answer

The search is not trusted. A small check accepts what it found, so a faster search needs no new proof. -/

def expand (I : Index) (T : Steps) (s : State) : List Hop :=
  (T.filter (·.source == s.point)).flatMap fun st =>
    (I.look (st.ask s)).map fun l => ⟨s, l, st.next s l⟩

theorem mem_expand {T : Steps} {ls : List Link} {s : State} {h : Hop} :
    h ∈ expand (index ls) T s ↔ h.before = s ∧ IsHop T (· ∈ ls) h := by
  simp only [expand, List.mem_flatMap, List.mem_filter, List.mem_map, mem_look, IsHop, beq_iff_eq]
  constructor
  · rintro ⟨st, ⟨hst, hp⟩, l, ⟨hl, hf⟩, rfl⟩
    exact ⟨rfl, hl, st, hst, hp, hf, rfl⟩
  · rintro ⟨rfl, hl, st, hst, hp, hf, ha⟩
    exact ⟨st, ⟨hst, hp⟩, h.link, ⟨hl, hf⟩, by rw [← ha]⟩

/-- Breadth first, up to `fuel` states. Nothing is proved about it, on purpose. -/
def search (I : Index) (T : Steps) : (fuel : Nat) → (todo seen : List State) → List Hop
  | 0, _, _ | _, [], _ => []
  | n + 1, s :: todo, seen =>
    let hs := expand I T s
    let new := ((hs.map (·.after)).eraseDups).filter (!seen.contains ·)
    hs ++ search I T n (todo ++ new) (seen ++ new)

/-- Every hop is a real one from a state that is already reached. -/
def grounded (I : Index) (T : Steps) : List State → List Hop → Bool
  | _, [] => true
  | seen, h :: hs => seen.contains h.before && (expand I T h.before).contains h &&
      grounded I T (h.after :: seen) hs

/-- No hop is left to add. -/
def closed (I : Index) (T : Steps) (states : List State) (hs : List Hop) : Bool :=
  states.all fun s => (expand I T s).all hs.contains

/-- Every way to every end, kept as one graph of hops. -/
structure Answer where
  start : State
  hops : List Hop
  /-- `false` when the search stopped at its limit. -/
  whole : Bool
  doubts : List Doubt

def statesOf (start : State) (hs : List Hop) : List State := start :: hs.map (·.after)

def Answer.states (a : Answer) : List State := statesOf a.start a.hops

/-- The lookups that an answer rests on, the empty ones included. -/
def asksOf (T : Steps) (states : List State) : List Ask :=
  states.flatMap fun s => (T.filter (·.source == s.point)).map (·.ask s)

theorem mem_asksOf {T : Steps} {ss : List State} {a : Ask} :
    a ∈ asksOf T ss ↔ ∃ s ∈ ss, ∃ st ∈ T, st.source = s.point ∧ st.ask s = a := by
  simp [asksOf, and_assoc]

def ask (L : Ledger) (T : Steps) (start : State) (fuel : Nat := 10000) : Option Answer :=
  let I := index L.links
  let hs := search I T fuel [start] [start]
  let ss := statesOf start hs
  if grounded I T [start] hs then
    some ⟨start, hs, closed I T ss hs, ((asksOf T ss).flatMap L.doubts).eraseDups⟩
  else none

/-- `complete` is a claim about the code, under the reports that the answer names. -/
def Answer.complete (a : Answer) : Bool := a.whole && a.doubts.isEmpty

/-- The (unit, relation) pairs whose reports a complete answer leans on. -/
def Answer.leansOn (a : Answer) (L : Ledger) (T : Steps) : List (String × String) :=
  L.units.flatMap fun u => ((asksOf T a.states).map (·.rel)).eraseDups.map (u, ·)

/-! ### What the proofs say -/

/-- The trusted sentence of one report: each true link is in the ledger or under a hole. -/
def Accounted (L : Ledger) (W : World) (x : String × String) : Prop :=
  ∀ p, L.report? x.1 x.2 = some p → ∀ l, W l → l.unit = x.1 → l.rel = x.2 →
    l ∈ L.links ∨ ∃ h ∈ p.holes, h.covers l = true

def InScope (L : Ledger) (W : World) : Prop := ∀ l, W l → l.unit ∈ L.units

/-- A world that fits all that the readers said. -/
def Agrees (L : Ledger) (W : World) : Prop :=
  (∀ l ∈ L.links, W l) ∧ InScope L W ∧ ∀ u ∈ L.units, ∀ r, Accounted L W (u, r)

theorem grounded_sound {ls : List Link} {T : Steps} {W : World} {start : State} :
    ∀ {hs : List Hop} {seen : List State}, grounded (index ls) T seen hs = true →
      (∀ h ∈ hs, W h.link) → (∀ s ∈ seen, Reach T W start s) →
      ∀ h ∈ hs, Reach T W start h.before ∧ IsHop T (· ∈ ls) h
  | [], _, _, _, _ => by simp
  | h :: hs, seen, hg, hW, hseen => by
    simp only [grounded, Bool.and_eq_true, List.contains_iff_mem, mem_expand, true_and] at hg
    obtain ⟨⟨hb, hh⟩, hg⟩ := hg
    have hr := hseen _ hb
    simp only [List.mem_cons, forall_eq_or_imp] at hW ⊢
    refine ⟨⟨hr, hh⟩, grounded_sound hg hW.2 ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨.hop hr (hh.mono hW.1), hseen⟩

theorem ask_parts {L : Ledger} {T : Steps} {start : State} {n : Nat} {a : Answer}
    (h : ask L T start n = some a) :
    a.start = start ∧ grounded (index L.links) T [start] a.hops = true ∧
      a.whole = closed (index L.links) T a.states a.hops ∧
      a.doubts = ((asksOf T a.states).flatMap L.doubts).eraseDups := by
  simp only [ask] at h
  split at h
  · next hg => cases h; exact ⟨rfl, hg, rfl, rfl⟩
  · cases h

/-- **Sound.** An answer is true in the code as soon as the links on it are, whatever the holes. -/
theorem ask_sound {L : Ledger} {T : Steps} {start : State} {n : Nat} {a : Answer} {W : World}
    (h : ask L T start n = some a) (hW : ∀ x ∈ a.hops, W x.link) :
    (∀ s ∈ a.states, Reach T W start s) ∧ ∀ x ∈ a.hops, IsHop T W x ∧ x.link ∈ L.links := by
  obtain ⟨rfl, hg, -, -⟩ := ask_parts h
  have key := grounded_sound (W := W) (start := a.start) hg hW (by simpa using .here)
  refine ⟨?_, fun x hx => ⟨(key x hx).2.mono (hW x hx), (key x hx).2.1⟩⟩
  simp only [Answer.states, statesOf, List.mem_cons, forall_eq_or_imp, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨.here, fun x hx => .hop (key x hx).1 ((key x hx).2.mono (hW x hx))⟩

/-- An ask with no doubt has every true link, given the reports on its relation. -/
theorem no_doubt {L : Ledger} {W : World} {q : Ask} {l : Link} (hs : InScope L W)
    (hd : L.doubts q = []) (ha : ∀ u ∈ L.units, Accounted L W (u, q.rel)) (hl : W l)
    (hf : l.fits q = true) : l ∈ L.links := by
  have hx := hs l hl
  simp only [Link.fits, Bool.and_eq_true, beq_iff_eq] at hf
  have h := List.flatMap_eq_nil_iff.1 hd _ hx
  split at h
  · cases h
  · next p hp =>
    simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    refine (ha _ hx p hp l hl rfl hf.1).resolve_right ?_
    rintro ⟨o, ho, hc⟩
    refine h o ho ?_
    simp only [Hole.covers, Bool.and_eq_true] at hc
    rw [Hole.touches, ← hf.2]
    cases q.given
    · exact hc.1
    · exact hc.2

/-- **Complete.** Given only the reports that the answer names, nothing in the code is left out. -/
theorem ask_complete {L : Ledger} {T : Steps} {start : State} {n : Nat} {a : Answer} {W : World}
    (h : ask L T start n = some a) (hc : a.complete = true) (hs : InScope L W)
    (ha : ∀ x ∈ a.leansOn L T, Accounted L W x) :
    (∀ s, Reach T W start s → s ∈ a.states) ∧
      ∀ x, Reach T W start x.before → IsHop T W x → x ∈ a.hops := by
  obtain ⟨rfl, -, hw, hd⟩ := ask_parts h
  simp only [Answer.complete, Bool.and_eq_true, List.isEmpty_iff] at hc
  rw [hc.1] at hw
  have hd' : ∀ q ∈ asksOf T a.states, L.doubts q = [] := by
    intro q hq
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hdq
    have : d ∈ a.doubts := by
      rw [hd, List.mem_eraseDups]; exact List.mem_flatMap.2 ⟨q, hq, hdq⟩
    simp [hc.2] at this
  have step : ∀ x : Hop, x.before ∈ a.states → IsHop T W x → x ∈ a.hops := by
    rintro x hx ⟨hl, st, hst, hp, hf, hn⟩
    have hq : st.ask x.before ∈ asksOf T a.states := mem_asksOf.2 ⟨_, hx, st, hst, hp, rfl⟩
    have hm := no_doubt hs (hd' _ hq) (fun u hu => ha _ (List.mem_flatMap.2 ⟨u, hu,
      List.mem_map.2 ⟨_, List.mem_eraseDups.2 (List.mem_map.2 ⟨_, hq, rfl⟩), rfl⟩⟩)) hl hf
    have hx' := List.all_eq_true.1 (List.all_eq_true.1 hw.symm _ hx) x
      (mem_expand.2 ⟨rfl, hm, st, hst, hp, hf, hn⟩)
    exact List.contains_iff_mem.1 hx'
  have reach : ∀ s, Reach T W a.start s → s ∈ a.states := by
    intro s hr
    induction hr with
    | here => exact List.mem_cons_self
    | hop _ hh ih => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, step _ ih hh, rfl⟩)
  exact ⟨reach, fun x hx hh => step x (reach _ hx) hh⟩

theorem exists_later (ls : List Link) : ∃ n, ∀ l ∈ ls, l.place.start < n := by
  induction ls with
  | nil => exact ⟨0, by simp⟩
  | cons l ls ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (l.place.start + 1), ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, fun x hx => by have := hn x hx; omega⟩

/-- A hole that an answer names is a real one: some link that the readers did not deny would add a hop. -/
theorem doubt_matters {L : Ledger} {q : Ask} {d : Doubt} (hs : ∀ l ∈ L.links, l.unit ∈ L.units)
    (hd : d ∈ L.doubts q) :
    ∃ l, l ∉ L.links ∧ l.fits q = true ∧ Agrees L fun x => x ∈ L.links ∨ x = l := by
  obtain ⟨n, hn⟩ := exists_later L.links
  simp only [Ledger.doubts, List.mem_flatMap] at hd
  obtain ⟨u, hx, hd⟩ := hd
  obtain ⟨o, ho⟩ : ∃ o : Hole, o.touches q = true ∧ ∀ p, L.report? u q.rel = some p → o ∈ p.holes := by
    split at hd
    · next hp => exact ⟨⟨none, none, ""⟩, by cases h : q.given <;> simp [Hole.touches, Hole.end, h],
        by simp [hp]⟩
    · next p hp =>
      simp only [List.mem_map, List.mem_filter] at hd
      obtain ⟨o, ⟨ho, ht⟩, -⟩ := hd
      exact ⟨o, ht, by rintro _ h; cases hp.symm.trans h; exact ho⟩
  let l : Link :=
    { unit := u, rel := q.rel, reader := "",
      src := if q.given = .src then q.name else o.src.getD []
      dst := if q.given = .dst then q.name else o.dst.getD []
      place := ⟨"", "", "", n, 0, ""⟩ }
  have hf : l.fits q = true := by
    simp only [Link.fits, Bool.and_eq_true, beq_iff_eq]
    refine ⟨rfl, ?_⟩
    cases h : q.given <;> simp [l, Link.near, h]
  have hc : o.covers l = true := by
    obtain ⟨ho, -⟩ := ho
    simp only [Hole.touches, Hole.end] at ho
    cases h : q.given <;> rw [h] at ho <;> cases h1 : o.src <;> cases h2 : o.dst <;>
      simp_all [Hole.covers, l]
  refine ⟨l, fun h => absurd (hn l h) (by simp [l]), hf, fun x => .inl, ?_, ?_⟩
  · rintro x (h | rfl)
    · exact hs x h
    · exact hx
  · rintro u' - r' p hp x (h | rfl) hu hr'
    · exact .inl h
    · simp only at hp hu hr'
      subst hu hr'
      exact .inr ⟨o, ho.2 p hp, hc⟩

/-- **`complete` is exact.** A whole answer says it when, and only when, no world that fits what the
readers said has another hop. The other world may hold a link that no real program has, so a hole can still turn out
to hide nothing. -/
theorem complete_iff {L : Ledger} {T : Steps} {start : State} {n : Nat} {a : Answer}
    (hs : ∀ l ∈ L.links, l.unit ∈ L.units) (h : ask L T start n = some a)
    (hw : a.whole = true) :
    a.complete = true ↔
      ∀ W, Agrees L W → ∀ x, Reach T W start x.before → IsHop T W x → x ∈ a.hops := by
  refine ⟨fun hc W hW => (ask_complete h hc hW.2.1
    fun x hx => by
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact hW.2.2 u hu r).2, fun H => ?_⟩
  simp only [Answer.complete, hw, Bool.true_and, List.isEmpty_iff]
  rw [List.eq_nil_iff_forall_not_mem]
  intro d hd
  rw [(ask_parts h).2.2.2, List.mem_eraseDups] at hd
  obtain ⟨q, hq, hd⟩ := List.mem_flatMap.1 hd
  obtain ⟨s, hsa, st, hst, hp, rfl⟩ := mem_asksOf.1 hq
  obtain ⟨l, hl, hf, hW⟩ := doubt_matters hs hd
  have held : ∀ x ∈ a.hops, x.link ∈ L.links :=
    fun x hx => ((ask_sound h (W := fun _ => True) fun _ _ => trivial).2 x hx).2
  have hr := (ask_sound h (W := fun x => x ∈ L.links ∨ x = l) fun x hx => .inl (held x hx)).1 s hsa
  exact hl (held _ (H _ hW ⟨s, l, st.next s l⟩ hr ⟨.inr rfl, st, hst, hp, hf, rfl⟩))

/-! ### The search always passes its own check -/

theorem grounded_append {I : Index} {T : Steps} : ∀ (hs r : List Hop) (seen : List State),
    grounded I T seen (hs ++ r) =
      (grounded I T seen hs && grounded I T ((hs.map (·.after)).reverse ++ seen) r)
  | [], _, _ => by simp [grounded]
  | h :: hs, r, seen => by simp [grounded, grounded_append hs r, Bool.and_assoc]

theorem expand_before {I : Index} {T : Steps} {s : State} {h : Hop} (hh : h ∈ expand I T s) :
    h.before = s := by
  simp only [expand, List.mem_flatMap, List.mem_map] at hh
  obtain ⟨_, _, _, _, rfl⟩ := hh; rfl

theorem grounded_expand {I : Index} {T : Steps} {s : State} : ∀ (hs : List Hop) (seen : List State),
    s ∈ seen → (∀ h ∈ hs, h ∈ expand I T s) → grounded I T seen hs = true
  | [], _, _, _ => rfl
  | h :: hs, seen, hs', hh => by
    have h1 := hh h (by simp)
    have hb := expand_before h1
    simp only [grounded, Bool.and_eq_true, List.contains_iff_mem, hb]
    exact ⟨⟨hs', h1⟩, grounded_expand hs _ (by simp [hs']) fun x hx => hh x (by simp [hx])⟩

theorem search_grounded {I : Index} {T : Steps} : ∀ (n : Nat) (todo seen got : List State),
    (∀ s ∈ todo, s ∈ got) → grounded I T got (search I T n todo seen) = true
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, s :: todo, seen, got, h => by
    simp only [search, grounded_append, Bool.and_eq_true]
    refine ⟨grounded_expand _ _ (h s (by simp)) fun _ hx => hx, search_grounded n _ _ _ ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_reverse] at hx ⊢
    rcases hx with hx | hx
    · exact .inr (h x (by simp [hx]))
    · exact .inl (List.mem_eraseDups.1 (List.mem_filter.1 hx).1)

/-- Every question gets an answer. -/
theorem search_passes (L : Ledger) (T : Steps) (start : State) (fuel : Nat) :
    (ask L T start fuel).isSome = true := by
  have := search_grounded (I := index L.links) (T := T) fuel [start] [start] [start] fun _ h => h
  simp [ask, this]

/-! ### The text check: a tool that leaves something out cannot do it in silence

`Accounted` trusts a reader that says "I missed nothing". For a relation whose links are spelled in the
source, that trust is not needed. A plain text scan lists every spot where the name is written. Each spot
has to be a link, or be named by the reader as something else. The rest become holes. -/

/-- A place in `unit` where the text spells `name`. -/
structure Spot where
  unit : String
  rel : String
  name : Name
  place : Place
  deriving DecidableEq, Repr

def Spot.isLink (s : Spot) (l : Link) : Bool :=
  l.unit == s.unit && l.rel == s.rel && l.dst == s.name && l.place == s.place

/-- The spots that nobody explained. `other` holds those that a reader says are something else. -/
def Ledger.loose (L : Ledger) (spots other : List Spot) : List Spot :=
  spots.filter fun s => !other.contains s && !L.links.any s.isLink

def Spot.hole (s : Spot) : Hole := ⟨none, some s.name, s!"{s.place.path} spells it and no reader explains it"⟩

/-- **No trust in what a reader left out.** If the links given are right, the spots called something else
are, and true links are spelled, then holes at the loose spots account for every link. -/
theorem text_accounts {L : Ledger} {W : World} {u r : String} {spots other : List Spot}
    (right : ∀ l ∈ L.links, W l)
    (rightOther : ∀ s ∈ other, ∀ l, W l → s.isLink l = false)
    (spelled : ∀ l, W l → l.unit = u → l.rel = r → (⟨u, r, l.dst, l.place⟩ : Spot) ∈ spots)
    (one : ∀ l l', W l → W l' → l.unit = l'.unit → l.rel = l'.rel → l.dst = l'.dst →
      l.place = l'.place → l = l')
    (holes : ∀ p, L.report? u r = some p → ∀ s ∈ L.loose spots other, s.hole ∈ p.holes) :
    Accounted L W (u, r) := by
  intro p hp l hl hu hr
  have hs := spelled l hl hu hr
  by_cases h : (⟨u, r, l.dst, l.place⟩ : Spot) ∈ L.loose spots other
  · exact .inr ⟨_, holes p hp _ h, by simp [Spot.hole, Hole.covers]⟩
  · left
    have ho : (⟨u, r, l.dst, l.place⟩ : Spot) ∉ other := fun hm => by
      have := rightOther _ hm l hl
      simp [Spot.isLink, hu, hr] at this
    simp only [Ledger.loose, List.mem_filter, hs, true_and, Bool.and_eq_true, Bool.not_eq_true',
      not_and, Bool.not_eq_false, List.any_eq_true] at h
    obtain ⟨l', hl', hq⟩ := h (by simpa using ho)
    simp only [Spot.isLink, Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
    exact one l l' hl (right _ hl') (hu.trans h1.symm) (hr.trans h2.symm) h3.symm h4.symm ▸ hl'

/-- One true link that is neither given nor under a hole shows that a report is false. So a second tool, or
a person with one example, can refute a reader. -/
theorem report_refuted {L : Ledger} {W : World} {p : Report} {l : Link}
    (hp : L.report? l.unit l.rel = some p) (hl : W l) (h : l ∉ L.links)
    (hh : ∀ x ∈ p.holes, x.covers l = false) : ¬ Accounted L W (l.unit, l.rel) := fun ha => by
  rcases ha p hp l hl rfl rfl with h' | ⟨x, hx, hc⟩
  · exact h h'
  · simp [hh x hx] at hc

/-! ## Mitos.Questions

A question is data, so a new protocol or a new language changes no proof. -/

structure Question where
  name : String
  says : String
  steps : Steps
  /-- The points that count as answers. -/
  ends : List String
  /-- The points that have to lead on. One that does not is an answer too: "no check reads this file". -/
  mustLead : List String := []

/-- What was reached, had to lead on, and did not. It is printed before the answers. -/
def Answer.stuck (a : Answer) (q : Question) : List State :=
  (a.states.filter fun s => q.mustLead.contains s.point && !a.hops.any (·.before == s)).eraseDups

theorem Answer.mem_stuck {a : Answer} {q : Question} {s : State} :
    s ∈ a.stuck q ↔ s ∈ a.states ∧ s.point ∈ q.mustLead ∧ ∀ h ∈ a.hops, h.before ≠ s := by
  simp [Answer.stuck, List.mem_eraseDups]

/-- "I changed this file. What has to build or run, and when does CI do it?" -/
def checks : Question where
  name := "checks"
  says := "can be affected by this file"
  ends := ["runs"]
  mustLead := ["file", "module", "check"]
  steps := [
    ⟨"file", "holds", .src, [.var 0], "module", [.far 0]⟩,
    ⟨"file", "names-path", .dst, [.var 0], "file", [.far 0]⟩,
    ⟨"file", "reads-file", .dst, [.var 0], "check", [.far 0]⟩,
    ⟨"module", "imports", .dst, [.var 0], "module", [.far 0]⟩,
    ⟨"module", "builds", .dst, [.var 0], "check", [.far 0]⟩,
    ⟨"check", "runs-on", .src, [.var 0], "runs", [.var 0, .far 0]⟩]

/-- "Which code can answer this call?" The links `calls` and `can-be` belong to languages, and `sends`,
`serves` and `declares` to a protocol. Client and server meet at the wire name alone. -/
def trace : Question where
  name := "trace"
  says := "can handle this call"
  ends := ["handler", "contract"]
  mustLead := ["operation"]
  steps := [
    ⟨"function", "calls", .src, [.var 0], "function", [.far 0]⟩,
    ⟨"function", "can-be", .src, [.var 0], "function", [.far 0]⟩,
    ⟨"function", "sends", .src, [.var 0], "operation", [.far 0, .far 1]⟩,
    ⟨"operation", "declares", .dst, [.var 0, .var 1], "contract", [.far 0]⟩,
    ⟨"operation", "serves", .dst, [.var 0, .var 1], "handler", [.far 0]⟩]

/-! ## Mitos.Show -/

/-- The end points, then how sure the list is. A cut list says how much is missing. -/
structure Page where
  shown : List State
  more : Nat
  deriving Repr

def Answer.page (a : Answer) (q : Question) (limit : Nat) : Page :=
  let all := (a.states.filter fun s => q.ends.contains s.point).eraseDups
  ⟨all.take limit, all.length - limit⟩

theorem page_counts (a : Answer) (q : Question) (limit : Nat) :
    (a.page q limit).shown.length + (a.page q limit).more =
      ((a.states.filter fun s => q.ends.contains s.point).eraseDups).length := by
  simp only [Answer.page, List.length_take]; omega

/-- The first line that an agent reads. -/
def Answer.verdict (a : Answer) (L : Ledger) (T : Steps) : String :=
  if a.complete then
    s!"Complete in {L.units.length} units, given " ++ ", ".intercalate
      ((a.leansOn L T).filterMap fun x => (L.report? x.1 x.2).map (·.readers)).flatten.eraseDups
  else if !a.whole then "Open: the search stopped at its limit"
  else "Open: " ++ "; ".intercalate (a.doubts.map fun d =>
    s!"{d.rel} in {d.unit}: " ++ (d.hole.map (·.why)).getD "nobody read this")

/-! ## Examples -/

namespace Examples

def here (path : String) (start : Nat := 0) : Place := ⟨"mitos", path, "b9fee9a5", start, 0, ""⟩

def link (unit rel : String) (src dst : Name) (path : String := "") : Link :=
  ⟨unit, rel, src, dst, here path, "test"⟩

def report (unit rel : String) (holes : List Hole := []) : Report :=
  ⟨unit, rel, ["test"], .tool, "", holes⟩

/-! A change in core reaches a mutant case that only the nightly compiles (the case of #1656). -/

def core : List Link := [
  link "core" "holds" ["core/Rules.lean"] ["core:Rules"],
  link "core" "builds" ["lake build in core"] ["core:Rules"],
  link "mutants" "imports" ["mutants:gaps_ignored"] ["core:Rules"],
  link "mutants" "builds" ["mitos-mutants"] ["mutants:gaps_ignored"],
  link "ci" "runs-on" ["lake build in core"] ["pull request"],
  link "ci" "runs-on" ["mitos-mutants"] ["nightly only"]]

def rels (q : Question) : List String := (q.steps.map (·.rel)).eraseDups

/-- Every reader reported on everything that `q` asks, but for the pairs in `holes` and `silent`. -/
def ledger (q : Question) (units : List String) (links : List Link)
    (holes : List ((String × String) × Hole) := []) (silent : List (String × String) := []) : Ledger where
  units := units
  links := links
  reports := ((units.flatMap fun u => (rels q).map (u, ·)).filter (!silent.contains ·)).map fun x =>
    report x.1 x.2 ((holes.filter (·.1 == x)).map (·.2))

def full : Ledger := ledger checks ["core", "mutants", "ci"] core

/-- The same tree when nobody read the imports of the mutant cases. -/
def unread : Ledger := ledger checks ["core", "mutants", "ci"] (core.filter fun l => l.unit != "mutants")
  (silent := [("mutants", "imports")])

def startAt : State := ⟨"file", ["core/Rules.lean"]⟩

def summary (L : Ledger) (q : Question) (s : State) : Option (List (List String) × Bool × List Doubt) :=
  (ask L q.steps s).map fun a => ((a.page q 20).shown.map (·.vars), a.complete, a.doubts)

#guard summary full checks startAt ==
  some ([["lake build in core", "pull request"], ["mitos-mutants", "nightly only"]], true, [])

#guard summary unread checks startAt ==
  some ([["lake build in core", "pull request"]], false, [⟨"mutants", "imports", none⟩])

#guard (ask full checks.steps startAt).map (·.verdict full checks.steps) ==
  some "Complete in 3 units, given test"

#guard (ask unread checks.steps startAt).map (·.verdict unread checks.steps) ==
  some "Open: imports in mutants: nobody read this"

/-- A check that no CI lane runs, and a file that nothing holds, do not vanish. -/
def forgotten : Ledger := ledger checks ["core", "mutants", "ci"]
  (core.filter fun l => !(l.rel == "runs-on" && l.src == ["mitos-mutants"]))

def stuckAt (L : Ledger) (q : Question) (s : State) : List (List String) :=
  ((ask L q.steps s).map fun a => (a.stuck q).map (·.vars)).getD []

#guard stuckAt full checks startAt == []
#guard stuckAt forgotten checks startAt == [["mitos-mutants"]]
#guard stuckAt full checks ⟨"file", ["new.lean"]⟩ == [["new.lean"]]

/-- Two readers of the imports of `mutants`: only the second one has a hole. The merged report keeps it. -/
def twice : Report := (report "mutants" "imports").merge (report "mutants" "imports" [{ why := "huge file" }])
#guard ({ full with reports := twice :: full.reports.filter fun p => (p.unit, p.rel) != ("mutants", "imports") } : Ledger).doubts
  ⟨"imports", .dst, ["core:Rules"]⟩ == [⟨"mutants", "imports", some { why := "huge file" }⟩]

-- Unmerged, they are refused at the door.
#guard !decide (({ full with links := [], reports := report "mutants" "imports" :: full.reports } : Ledger).Ok fun _ => none)
#guard decide (({ full with links := [] } : Ledger).Ok fun _ => none)

-- An untested reader never gives a complete answer.
#guard (ask { full with reports := full.reports.map (·.untested) } checks.steps startAt).map (·.complete) == some false

/-! The text check. The scan spells `Get` twice, and one spot has no explanation. -/

def spot (n : Nat) : Spot := ⟨"go", "calls", ["go:C.Get"], here "a.go" n⟩
def scanned : Ledger := ⟨["go"], [], [⟨"go", "calls", ["go:f"], ["go:C.Get"], here "a.go" 2, "types"⟩]⟩
#guard scanned.loose [spot 2, spot 11] [] == [spot 11]
#guard scanned.loose [spot 2, spot 11] [spot 11] == []

/-! A Go client gets its client from an interface, and a TypeScript server answers it. The steps are the
same for both languages. The wrapper `app.Sync` needs no rule of its own. -/

def wire : Name := ["repo.Service", "Generate"]

def calls : List Link := [
  link "go" "calls" ["go:app.Sync"] ["go:Client.Generate"],
  link "go" "can-be" ["go:Client.Generate"] ["go:client.Generate"],
  link "go" "sends" ["go:client.Generate"] wire,
  link "proto" "declares" ["repo.proto"] wire,
  link "ts" "serves" ["ts:Server.generate"] wire]

def rpc (holes : List Hole) : Ledger :=
  ledger trace ["go", "ts", "proto"] calls (holes.map (("ts", "serves"), ·))

/-- This server is registered under a name that its reader could not work out. -/
def unknownName : Hole := { src := some ["ts:Other.generate"], why := "the service name is computed" }

/-- This one is another method for certain, so it cannot matter here. -/
def otherMethod : Hole := { dst := some ["repo.Service", "List"], why := "the handler is computed" }

def sync : State := ⟨"function", ["go:app.Sync"]⟩

#guard summary (rpc []) trace sync == some ([["repo.proto"], ["ts:Server.generate"]], true, [])
#guard summary (rpc [otherMethod]) trace sync == some ([["repo.proto"], ["ts:Server.generate"]], true, [])
#guard summary (rpc [unknownName]) trace sync ==
  some ([["repo.proto"], ["ts:Server.generate"]], false, [⟨"ts", "serves", some unknownName⟩])

/-- Recursion ends on a cycle, and a small limit shows in the answer. -/
def ring : List Link := [link "go" "calls" ["a"] ["b"], link "go" "calls" ["b"] ["a"]]

#guard (ask (ledger trace ["go"] ring) trace.steps ⟨"function", ["a"]⟩).map (fun a => (a.hops.length, a.whole)) == some (2, true)
#guard (ask (ledger trace ["go"] ring) trace.steps ⟨"function", ["a"]⟩ 1).map (fun a => (a.hops.length, a.whole)) == some (1, false)

end Examples

end Mitos

#print axioms Mitos.complete_iff
#print axioms Mitos.ask_sound
#print axioms Mitos.ask_complete
#print axioms Mitos.withdraw_exact
#print axioms Mitos.search_passes
#print axioms Mitos.text_accounts
