module

public import Mitos.Index
public import Mitos.Walk

@[expose] public section

/-!
# The checked answer, and what "complete" means

The search is not trusted. A small check accepts what it found, so a faster search needs no new proof.
-/

set_option autoImplicit false

namespace Mitos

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
    some ⟨start, hs, closed I T ss hs, ((asksOf T ss).eraseDups.flatMap L.doubts).eraseDups⟩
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
    l ∈ L.links ∨ ∃ h ∈ p.holes, h.covers L.groups l = true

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
      a.doubts = ((asksOf T a.states).eraseDups.flatMap L.doubts).eraseDups := by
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
      rw [hd, List.mem_eraseDups]; exact List.mem_flatMap.2 ⟨q, List.mem_eraseDups.2 hq, hdq⟩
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

theorem exists_later (ls : List Link) : ∃ n, ∀ l ∈ ls, l.place.line < n := by
  induction ls with
  | nil => exact ⟨0, by simp⟩
  | cons l ls ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (l.place.line + 1), ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, fun x hx => by have := hn x hx; omega⟩

/-- A hole that an answer names is a real one: some link that the readers did not deny would add a hop. -/
theorem doubt_matters {L : Ledger} {q : Ask} {d : Doubt} (hs : ∀ l ∈ L.links, l.unit ∈ L.units) (ho : L.Open)
    (hd : d ∈ L.doubts q) :
    ∃ l, l ∉ L.links ∧ l.fits q = true ∧ Agrees L fun x => x ∈ L.links ∨ x = l := by
  obtain ⟨n, hn⟩ := exists_later L.links
  simp only [Ledger.doubts, List.mem_flatMap] at hd
  obtain ⟨u, hx, hd⟩ := hd
  obtain ⟨src, dst, hf, hc⟩ : ∃ src dst, (match q.given with | .src => src | .dst => dst) = q.name ∧
      ∀ p, L.report? u q.rel = some p → ∃ h ∈ p.holes, h.src.all (· == src) = true ∧ h.allows L.groups dst = true := by
    split at hd
    · next hp => exact ⟨q.name, q.name, by cases q.given <;> rfl, by simp [hp]⟩
    · next p hp =>
      simp only [List.mem_map, List.mem_filter] at hd
      obtain ⟨o, ⟨hm, ht⟩, -⟩ := hd
      obtain ⟨m, hm'⟩ := ho p (List.mem_of_find?_eq_some hp) o hm
      cases h : q.given <;> simp only [Hole.touches, h] at ht
      · exact ⟨q.name, m, rfl, by rintro _ h; cases hp.symm.trans h; exact ⟨o, hm, ht, hm'⟩⟩
      · refine ⟨o.src.getD [], q.name, rfl, ?_⟩
        rintro _ h; cases hp.symm.trans h
        exact ⟨o, hm, by cases o.src <;> simp, ht⟩
  let l : Link := { unit := u, rel := q.rel, reader := "", src, dst, place := ⟨"", n⟩ }
  refine ⟨l, fun h => absurd (hn l h) (by simp [l]), ?_, fun x => .inl, ?_, ?_⟩
  · simp only [Link.fits, Bool.and_eq_true, beq_iff_eq]
    refine ⟨rfl, ?_⟩
    cases h : q.given <;> simp_all [l, Link.near]
  · rintro x (h | rfl)
    · exact hs x h
    · exact hx
  · rintro u' - r' p hp x (h | rfl) hu hr'
    · exact .inl h
    · simp only [l] at hp hu hr'
      subst hu hr'
      obtain ⟨o, hm, h1, h2⟩ := hc p hp
      exact .inr ⟨o, hm, by simp [Hole.covers, l, h1, h2]⟩

/-- **`complete` is exact.** A whole answer says it when, and only when, no world that fits what the
readers said has another hop. The other world may hold a link that no real program has, so a hole can still turn out
to hide nothing. -/
theorem complete_iff {L : Ledger} {T : Steps} {start : State} {n : Nat} {a : Answer}
    (hs : ∀ l ∈ L.links, l.unit ∈ L.units) (ho : L.Open) (h : ask L T start n = some a)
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
  obtain ⟨s, hsa, st, hst, hp, rfl⟩ := mem_asksOf.1 (List.mem_eraseDups.1 hq)
  obtain ⟨l, hl, hf, hW⟩ := doubt_matters hs ho hd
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

end Mitos
