module

public import Mitos.Walk

@[expose] public section

/-!
# A ledger that is ready for questions: the links at each name
-/

namespace Mitos
open Std

abbrev Index := HashMap (String × End × Name) (List Link)

def Index.look (I : Index) (k : String × End × Name) : List Link := I.getD k []

def Index.put (e : End) (I : Index) (l : Link) : Index :=
  let k := (l.rel, e, l.near e)
  I.insert k (l :: I.look k)

/-- The links that are in `I`, and these. -/
def Index.over (I : Index) (ls : List Link) : Index := ls.foldr (fun l I => Index.put .dst (Index.put .src I l) l) I

def index (ls : List Link) : Index := Index.over ∅ ls

theorem mem_look_put {I : Index} {e : End} {l x : Link} {k} :
    x ∈ (Index.put e I l).look k ↔ (x = l ∧ k = (l.rel, e, l.near e)) ∨ x ∈ I.look k := by
  simp only [Index.put, Index.look, HashMap.getD_insert, beq_iff_eq]
  split
  · next h => subst h; simp
  · next h => simp only [show ¬ k = _ from fun h' => h h'.symm, and_false, false_or]

theorem mem_look_over {I : Index} {ls : List Link} {x : Link} {r : String} {e : End} {n : Name} :
    x ∈ (I.over ls).look (r, e, n) ↔ (x ∈ ls ∧ x.rel = r ∧ x.near e = n) ∨ x ∈ I.look (r, e, n) := by
  induction ls with
  | nil => simp [Index.over]
  | cons l ls ih =>
    simp only [Index.over, List.foldr_cons] at ih ⊢
    simp only [mem_look_put, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h, h'⟩ | h)
      · exact .inl ⟨.inl rfl, rfl, rfl⟩
      · exact .inl ⟨.inl rfl, rfl, rfl⟩
      · exact .inl ⟨.inr h, h'⟩
      · exact .inr h
    · rintro (⟨rfl | h, h₁, h₂⟩ | h)
      · cases e
        · exact .inr (.inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩)
        · exact .inl ⟨rfl, h₁.symm, rfl, h₂.symm⟩
      · exact .inr (.inr (.inl ⟨h, h₁, h₂⟩))
      · exact .inr (.inr (.inr h))

theorem mem_look {ls : List Link} {x : Link} {r : String} {e : End} {n : Name} :
    x ∈ (index ls).look (r, e, n) ↔ x ∈ ls ∧ x.rel = r ∧ x.near e = n := by
  rw [index, mem_look_over]; simp [Index.look]

/-- A ledger made ready once, for any number of questions. -/
structure Graph where
  ledger : Ledger
  idx : Index
  idx_ok : ∀ {x r e n}, x ∈ idx.look (r, e, n) ↔ x ∈ ledger.links ∧ x.rel = r ∧ x.near e = n
  /-- What a name can be looked up by, such as its last word. It is only there to find the names of a group faster. -/
  keyOf : Name → List String := fun _ => []
  /-- Keys of which each name in the group has one, or `none` if nobody knows any. -/
  keysOf : String → Option (List String) := fun _ => none
  keys_ok : ∀ g ks n, keysOf g = some ks → ledger.inGroup g n = true → ∃ k ∈ keyOf n, k ∈ ks := by simp

def Graph.of (L : Ledger) : Graph := { ledger := L, idx := index L.links, idx_ok := mem_look }

/-- Whether a source gave this link. It is looked for among the links at `n`. The check asks once for each state,
about the link that leads there, so a name with many links is looked through once and not once for each of them. -/
def Graph.gives (G : Graph) (n : Name) (l : Link) : Bool :=
  let e := if l.src == n then End.src else .dst
  (G.idx.look (l.rel, e, l.near e)).contains l

theorem Graph.gives_iff {G : Graph} {n : Name} {l : Link} : G.gives n l = true ↔ l ∈ G.ledger.links := by
  simp [gives, G.idx_ok]

def Graph.next (G : Graph) (q : Query) (s : State) : List (Link × State) :=
  (q.wires.filter (·.source == s.point)).flatMap fun w =>
    (G.idx.look (w.rel, w.given, s.name)).filterMap fun l =>
      let t : State := ⟨w.target, l.far w.given⟩
      if q.skip t then none else some (l, t)

theorem Graph.mem_next {G : Graph} {q s t l} :
    (l, t) ∈ G.next q s ↔ l ∈ G.ledger.links ∧ Takes q s t l := by
  simp only [Graph.next, List.mem_flatMap, List.mem_filter, List.mem_filterMap, G.idx_ok, Takes, beq_iff_eq]
  constructor
  · rintro ⟨w, ⟨hw, hp⟩, x, ⟨hl, hr, hn⟩, h⟩
    split at h
    · cases h
    · next hk => cases h; exact ⟨hl, by simpa using hk, w, hw, hp, hr, hn, rfl⟩
  · rintro ⟨hl, hk, w, hw, hp, hr, hn, rfl⟩
    exact ⟨w, ⟨hw, hp⟩, l, ⟨hl, hr, hn⟩, by simp [hk]⟩

end Mitos
