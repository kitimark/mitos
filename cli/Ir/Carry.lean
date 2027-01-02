module

public import Ir.Facts
public import Cli.Found.Basic

public section

/-!
# What is done to the facts on their way from the program to the ledger

Each function here changes the facts, and has a theorem that nothing is lost by it.
-/

namespace Ir.Carry
open Mitos

/-- The name of a group, for the ones who were read together. -/
def owned (who g : String) : String := s!"{who}: {g}"
def ownedRegion (who : String) : Region → Region | .group g => .group (owned who g) | r => r

/-- **The groups of these facts are theirs alone.** Two languages that are read apart both have a group such as `functions that are used as a value, and methods`, each with its own
names. The ledger asks all who describe a group whether a name is in it (`Cli.Gathered.ledger`), so under one name nobody would be in both, and each hole there would hide nothing. -/
def own (who : String) (fs : List Cli.Fact) : List Cli.Fact := fs.map fun
  | .hole u h => .hole u { h with src := ownedRegion who h.src, dst := ownedRegion who h.dst }
  | .group g => .group { g with name := owned who g.name, of := g.of.map (owned who) }
  | f => f

/-- Two that were read apart have no group in common. No language has a `:` in its name. -/
theorem owned_apart {a b g k : String} (ha : ':' ∉ a.toList) (hb : ':' ∉ b.toList) (h : owned a g = owned b k) : a = b := by
  have h := congrArg (fun s : String => s.toList.takeWhile (· != ':')) h
  have head {x y : String} (hx : ':' ∉ x.toList) : (owned x y).toList.takeWhile (· != ':') = x.toList := by
    have e : (owned x y).toList = x.toList ++ ':' :: (' ' :: y.toList) := by simp [owned, toString]
    rw [e, List.takeWhile_append_of_pos (fun c hc => by simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hx hc)]
    simp
  exact String.toList_inj.1 (by simpa only [head ha, head hb] using h)

theorem own_covers {who : String} {fs : List Cli.Fact} {r : Region} {n : String} (h : Told.Covers fs r n) : Told.Covers (own who fs) (ownedRegion who r) n := by
  cases r with
  | any => trivial
  | name _ => exact h
  | group g => obtain ⟨ns, hg, hn⟩ := h; exact ⟨ns, List.mem_map.2 ⟨_, hg, rfl⟩, hn⟩

/-- What the facts say of two names, they still say. -/
theorem own_told {who : String} {fs : List Cli.Fact} {rel a b : String} (h : Told fs rel a b) : Told (own who fs) rel a b := by
  rcases h with ⟨u, l, hl, h⟩ | ⟨u, o, ho, hr, ha, hb⟩
  · exact .inl ⟨u, l, List.mem_map.2 ⟨_, hl, rfl⟩, h⟩
  · exact .inr ⟨u, _, List.mem_map.2 ⟨_, ho, rfl⟩, hr, own_covers ha, own_covers hb⟩

/-- info: 'Ir.Carry.own_told' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_told

/-! ### What the facts say, and that it is still said -/

/-- The relations that a walk follows from what it came to. -/
@[expose] def followed : List String := ["uses", "gives", "keeps", "runs it", "can-be"]

/-- All names of these languages. -/
@[expose] def ours : String := "names of this program"

/-- These facts still say what `f` says for a walk: a link between the same two, a hole at the same place, and who is in a group. Where a hole leads may have changed, since a walk
that stands at a hole is open whatever is behind it. -/
def Says (fs : List Cli.Fact) : Cli.Fact → Prop
  | .link _ l => l.rel ∈ "takes" :: followed → ∃ u l', .link u l' ∈ fs ∧ l'.rel = l.rel ∧ l'.src = l.src ∧ l'.dst = l.dst
  | .hole _ h => h.rel = "uses" ∨ h.rel = "runs it" → ∃ u h', .hole u h' ∈ fs ∧ h'.rel = h.rel ∧ (h'.src = h.src ∨ h.src = .any ∧ h'.src = .group ours)
  | .group g => ∀ k ns o, g = { name := k, names := some ns, own := o } → ∃ o', .group { name := k, names := some ns, own := o' } ∈ fs
  | _ => True

/-- Nothing that `A` says is lost in `B`. -/
def Kept (A B : List Cli.Fact) : Prop := ∀ f ∈ A, Says B f

theorem says_mem {fs : List Cli.Fact} {f} (h : f ∈ fs) : Says fs f := by
  cases f <;> simp only [Says] <;> intros <;> first | trivial | skip
  · exact ⟨_, _, h, rfl, rfl, rfl⟩
  · exact ⟨_, _, h, rfl, .inl rfl⟩
  · rename_i e; subst e; exact ⟨_, h⟩

theorem Says.mono {A B : List Cli.Fact} {f} (s : ∀ x ∈ A, x ∈ B) (h : Says A f) : Says B f := by
  cases f <;> simp only [Says] at * <;> intros
  · obtain ⟨u, l, hl, e⟩ := h ‹_›; exact ⟨u, l, s _ hl, e⟩
  · obtain ⟨u, l, hl, e⟩ := h ‹_›; exact ⟨u, l, s _ hl, e⟩
  · obtain ⟨o, hl⟩ := h _ _ _ ‹_›; exact ⟨o, s _ hl⟩

theorem Kept.says {B C : List Cli.Fact} {f} (k : Kept B C) (h : Says B f) : Says C f := by
  cases f <;> simp only [Says] at * <;> intros
  · rename_i r
    obtain ⟨u, l, hl, e, e1, e2⟩ := h r
    obtain ⟨u', l', hl', e', e1', e2'⟩ := k _ hl (e ▸ r)
    exact ⟨u', l', hl', e'.trans e, e1'.trans e1, e2'.trans e2⟩
  · rename_i r
    obtain ⟨u, o, ho, e, s⟩ := h r
    obtain ⟨u', o', ho', e', s'⟩ := k _ ho (e ▸ r)
    refine ⟨u', o', ho', e'.trans e, ?_⟩
    rcases s with s | ⟨s, t⟩
    · rw [s] at s'; exact s'
    · rcases s' with s' | ⟨s', -⟩
      · exact .inr ⟨s, s'.trans t⟩
      · rw [t] at s'; cases s'
  · rename_i e
    obtain ⟨o, hg⟩ := h _ _ _ e
    exact k _ hg _ _ _ rfl

/-- One change after the other. -/
theorem Kept.trans {A B C : List Cli.Fact} (h : Kept A B) (k : Kept B C) : Kept A C := fun f hf => k.says (h f hf)

/-- If what is made of each fact still says it, nothing is lost. -/
theorem kept_flatMap {A : List Cli.Fact} {g : Cli.Fact → List Cli.Fact} (h : ∀ f ∈ A, Says (g f) f) : Kept A (A.flatMap g) := fun f hf =>
  (h f hf).mono fun _ hx => List.mem_flatMap.2 ⟨f, hf, hx⟩

theorem kept_map {A : List Cli.Fact} {g : Cli.Fact → Cli.Fact} (h : ∀ f ∈ A, Says [g f] f) : Kept A (A.map g) := fun f hf =>
  (h f hf).mono fun _ hx => List.mem_map.2 ⟨f, hf, (List.mem_singleton.1 hx).symm⟩

theorem Kept.left {A B : List Cli.Fact} (C) (h : Kept A B) : Kept A (C ++ B) := fun f hf => (h f hf).mono fun _ => List.mem_append_right _
theorem Kept.right {A B : List Cli.Fact} (C) (h : Kept A B) : Kept A (B ++ C) := fun f hf => (h f hf).mono fun _ => List.mem_append_left _

/-- A hole that has another end, another unit or another reason is the same hole for a walk. -/
theorem says_hole {u u' : String} {h h' : Hole} (r : h'.rel = h.rel) (s : h'.src = h.src) : Says [.hole u' h'] (.hole u h) := fun _ => ⟨_, _, List.mem_cons_self, r, .inl s⟩

/-! ### Each change -/

/-- What an interceptor of gRPC calls (`relays`) is only for a question that starts there, since each operation leads to its own handler. What a library keeps is no such thing. -/
def isRelay (relays : Std.HashMap String (List String)) (a b : String) : Bool := (relays.getD a []).contains b
def relayed (relays : Std.HashMap String (List String)) (facts : List Cli.Fact) : List Cli.Fact := if relays.isEmpty then facts else facts.map fun
  | .link u l => .link u (if l.rel != "takes" && l.rel != "keeps" && isRelay relays l.src l.dst then { l with rel := "takes" } else l)
  | f => f

/-- The groups that a hole starts at. -/
def atGroups (facts : List Cli.Fact) : Std.HashSet String :=
  facts.foldl (init := (∅ : Std.HashSet String)) fun m f => match f with | .hole _ { src := .group g, .. } => m.insert g | _ => m

/-- Those of these words that lead nowhere by these facts. A row says what a library does with words of its own, such as `serves HTTP`. -/
def leaves (words : Std.HashSet String) (facts : List Cli.Fact) : Std.HashSet String :=
  let words := facts.foldl (init := words) fun m f => match f with | .hole _ { src := .name n, .. } => m.erase n | .link _ l => if l.rel = "takes" then m else m.erase l.src | _ => m
  if words.isEmpty then words else
  let sets := atGroups facts
  facts.foldl (init := words) fun m f => match f with | .group { name, names := some ns, .. } => if sets.contains name then ns.foldl (·.erase ·) m else m | _ => m

/-- Without the links of words that lead nowhere, so that nobody has to see them, and without the holes of `quiet`. No question is about such a word, so what is only for a question that
starts there goes too. -/
def dropped (words quiet : Std.HashSet String) (facts : List Cli.Fact) : List Cli.Fact :=
  let ends := leaves words facts
  facts.filter fun | .link _ l => !ends.contains l.dst && !ends.contains l.src | .hole _ h => !quiet.contains h.why | _ => true

/-- Nothing goes on from this name for a walk that comes to it: no link, and no hole that is at it. A hole that is anywhere is not counted. -/
def Leaf (relay : String → String → Bool) (facts : List Cli.Fact) (n : String) : Prop :=
  (∀ u l, .link u l ∈ facts → l.rel ≠ "takes" → l.rel = "keeps" ∨ relay l.src l.dst = false → l.src ≠ n) ∧ ∀ u h, .hole u h ∈ facts → h.src ≠ .any → ¬ Told.Covers facts h.src n

theorem foldl_erase {α : Type} {g : Std.HashSet String → α → Std.HashSet String} (sub : ∀ m x n, n ∈ g m x → n ∈ m) :
    ∀ {xs : List α} {m : Std.HashSet String} {n}, n ∈ xs.foldl g m → n ∈ m ∧ ∀ x ∈ xs, ∃ m', n ∈ g m' x
  | [], _, _, h => ⟨h, by simp⟩
  | x :: xs, m, n, h => by
    obtain ⟨h1, h2⟩ := foldl_erase sub (xs := xs) h
    exact ⟨sub _ _ _ h1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ ⟨_, h1⟩) (h2 y)⟩

theorem foldl_sets {facts : List Cli.Fact} {g : String} {u h} (hh : .hole u h ∈ facts) (e : h.src = .group g) :
    g ∈ atGroups facts := by
  unfold atGroups
  suffices ∀ (fs : List Cli.Fact) (m : Std.HashSet String), (g ∈ m ∨ .hole u h ∈ fs) → g ∈ fs.foldl (init := m) fun m f => match f with | .hole _ { src := .group g, .. } => m.insert g | _ => m from
    this _ _ (.inr hh)
  intro fs
  induction fs with
  | nil => intro m h; simpa using h
  | cons f fs ih =>
    intro m hm
    rw [List.foldl_cons]
    apply ih
    rcases hm with hm | hm
    · left; split
      · exact Std.HashSet.mem_insert.2 (.inr hm)
      · exact hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · left
        obtain ⟨r, s, d, w⟩ := h
        simp only at e; subst e
        exact Std.HashSet.mem_insert_self
      · exact .inr hm

/-- **A word that is dropped leads nowhere.** -/
theorem leaves_leaf {words : Std.HashSet String} {facts : List Cli.Fact} {n : String} (h : n ∈ leaves words facts) {relay} : Leaf relay facts n := by
  unfold leaves at h
  dsimp only at h
  split at h
  · rename_i e; exact absurd h (by simp [Std.HashSet.isEmpty_iff_forall_not_mem.1 e n])
  obtain ⟨h1, h2⟩ := foldl_erase (by
    intro m f n hn; split at hn
    · split at hn
      · exact (foldl_erase (g := (·.erase ·)) (fun _ _ _ h => Std.HashSet.mem_of_mem_erase h) hn).1
      · exact hn
    · exact hn) h
  obtain ⟨-, h3⟩ := foldl_erase (by
    intro m f n hn; split at hn
    · exact Std.HashSet.mem_of_mem_erase hn
    · split at hn
      · exact hn
      · exact Std.HashSet.mem_of_mem_erase hn
    · exact hn) h1
  constructor
  · rintro u l hl r - rfl
    obtain ⟨m, hm⟩ := h3 _ hl
    simp [r] at hm
  · intro u h hh hs hc
    cases e : h.src with
    | any => exact hs e
    | name k =>
      rw [e] at hc
      obtain ⟨m, hm⟩ := h3 _ hh
      obtain ⟨r, s, d, w⟩ := h
      simp only at e; subst e
      cases (hc : k = n)
      simp at hm
    | group g =>
      rw [e] at hc
      obtain ⟨ns, hg, hn⟩ := hc
      obtain ⟨m, hm⟩ := h2 _ hg
      dsimp only at hm
      rw [ite_eq_left (Std.HashSet.contains_iff_mem.2 (foldl_sets hh e))] at hm
      obtain ⟨m', hm'⟩ := (foldl_erase (g := (·.erase ·)) (fun _ _ _ h => Std.HashSet.mem_of_mem_erase h) hm).2 n hn
      simp at hm'

theorem Leaf.mono {relay} {A B : List Cli.Fact} {n} (s : ∀ u l, .link u l ∈ A → l.rel ≠ "takes" → l.rel = "keeps" ∨ relay l.src l.dst = false → .link u l ∈ B)
    (o : ∀ f ∈ A, (∀ u l, f ≠ .link u l) → f ∈ B) (h : Leaf relay B n) : Leaf relay A n :=
  ⟨fun u l hl r k => h.1 u l (s u l hl r k) r k, fun u k hk hs hc => h.2 u k (o _ hk (by simp)) hs (by
    cases e : k.src with
    | group g => rw [e] at hc; obtain ⟨ns, hg, hn⟩ := hc; exact ⟨ns, o _ hg (by simp), hn⟩
    | _ => rw [e] at hc; exact hc)⟩

theorem leaves_sub {words : Std.HashSet String} {facts : List Cli.Fact} {n : String} (h : n ∈ leaves words facts) : n ∈ words := by
  unfold leaves at h
  dsimp only at h
  have sub {n} {m : Std.HashSet String} (hn : n ∈ facts.foldl (init := m) fun m f => match f with | .hole _ { src := .name n, .. } => m.erase n | .link _ l => if l.rel = "takes" then m else m.erase l.src | _ => m) : n ∈ m := (foldl_erase (by
    intro m f n hn; split at hn
    · exact Std.HashSet.mem_of_mem_erase hn
    · split at hn
      · exact hn
      · exact Std.HashSet.mem_of_mem_erase hn
    · exact hn) hn).1
  split at h
  · exact sub h
  · exact sub (foldl_erase (by
      intro m f n hn; split at hn
      · split at hn
        · exact (foldl_erase (g := (·.erase ·)) (fun _ _ _ h => Std.HashSet.mem_of_mem_erase h) hn).1
        · exact hn
      · exact hn) h).1

/-- **What the first two changes leave out, and nothing else**: a way of an interceptor, a link to a word that leads nowhere, what is only for a question about a word, and a hole of
`quiet`. -/
theorem first_kept {words quiet : Std.HashSet String} {relays : Std.HashMap String (List String)} {pre A : List Cli.Fact} : ∀ f ∈ A, Says (dropped words quiet (pre ++ relayed relays A)) f ∨ match f with
    | .link _ l => l.rel ≠ "takes" ∧ l.rel ≠ "keeps" ∧ isRelay relays l.src l.dst = true ∨ l.dst ∈ words ∧ Leaf (isRelay relays) A l.dst ∨ l.rel = "takes" ∧ l.src ∈ words
    | .hole _ h => h.why ∈ quiet
    | _ => False := by
  have same {f} (hf : f ∈ A) (n : ∀ u l, f ≠ .link u l) : f ∈ pre ++ relayed relays A := by
    refine List.mem_append_right _ ?_
    unfold relayed; split
    · exact hf
    · refine List.mem_map.2 ⟨f, hf, ?_⟩
      split
      · exact absurd rfl (n _ _)
      · rfl
  have links {u l} (hf : .link u l ∈ A) : .link u (if l.rel != "takes" && l.rel != "keeps" && isRelay relays l.src l.dst then { l with rel := "takes" } else l) ∈ pre ++ relayed relays A := by
    refine List.mem_append_right _ ?_
    unfold relayed; split
    · rename_i e
      have : isRelay relays l.src l.dst = false := by simp [isRelay, Std.HashMap.getD_of_isEmpty e]
      simpa [this] using hf
    · exact List.mem_map.2 ⟨_, hf, rfl⟩
  intro f hf
  cases f with
  | link u l =>
    by_cases r : l.rel ≠ "takes" ∧ l.rel ≠ "keeps" ∧ isRelay relays l.src l.dst = true
    · exact .inr (.inl r)
    have m := links hf
    rw [ite_eq_right (by simpa [and_assoc] using r)] at m
    have leaf {n} (e : n ∈ leaves words (pre ++ relayed relays A)) : Leaf (isRelay relays) A n := (leaves_leaf e).mono (fun u l h t k => by
      have m := links h
      rwa [ite_eq_right (by rcases k with k | k <;> simp [k])] at m) fun _ h n => same h n
    by_cases e : l.dst ∈ leaves words (pre ++ relayed relays A)
    · exact .inr (.inr (.inl ⟨leaves_sub e, leaf e⟩))
    by_cases e' : l.src ∈ leaves words (pre ++ relayed relays A)
    · by_cases k : l.rel = "takes"
      · exact .inr (.inr (.inr ⟨k, leaves_sub e'⟩))
      · refine absurd rfl ((leaf e').1 u l hf k ?_)
        by_cases c : l.rel = "keeps"
        · exact .inl c
        · exact .inr (by simpa [k, c] using r)
    · exact .inl (says_mem (List.mem_filter.2 ⟨m, by simp [e, e']⟩))
  | hole u h =>
    by_cases q : h.why ∈ quiet
    · exact .inr q
    · exact .inl (says_mem (List.mem_filter.2 ⟨same hf (by simp), by simpa using q⟩))
  | _ => exact .inl (says_mem (List.mem_filter.2 ⟨same hf (by simp), rfl⟩))

/-- Without the line of a name that stands for something else from now on. -/
def unlisted (names : Std.HashSet String) (facts : List Cli.Fact) : List Cli.Fact := facts.filter fun | .name _ _ n none .. => !names.contains n | _ => true

/-- No link, no hole and no group goes with a name. -/
theorem unlisted_kept {names facts} : Kept facts (unlisted names facts) := by
  intro f hf
  cases f with
  | name => trivial
  | _ => exact says_mem (List.mem_filter.2 ⟨hf, rfl⟩)

/-- **A library that calls something has it from the project, or from outside.** `theirs`: for the reason of such a hole, the one that says that it is from outside, and whether it is
there without anybody outside too. `lent`: for the group of what outside can have, the group of what a library has from the project, and who is in it. Where these are few, each of
them is a link (`fits`), as for what code outside gives. -/
def fromLibrary (theirs : Std.HashMap String (String × Bool)) (lent : Std.HashMap String (String × List String)) (shown : String → String) (fits : String) (facts : List Cli.Fact) : List Cli.Fact :=
  let linked := facts.foldl (init := (∅ : Std.HashSet (String × String))) fun m f => match f with | .link _ l => m.insert (l.src, l.dst) | _ => m
  lent.toList.map (fun (_, g, fs) => Told.set g (fs.map shown)) ++ facts.flatMap fun
    | .hole u h => match theirs[h.why]?, h.dst with
      | some (why, both), .group g => match lent[g]? with
        | some (g, fs) => .hole u { h with why } :: if !both || fs.isEmpty then [] else match h.src with
          | .name a => if h.rel != "uses" || fs.length > 10 then [.hole u { h with dst := .group g }] else
              ((fs.map shown).filter fun f => f != a && !linked.contains (a, f)).map fun f => Told.link u fits a f ((why.splitOn " ").headD "")
          | _ => [.hole u { h with dst := .group g }]
        | none => [.hole u h]
      | _, _ => [.hole u h]
    | f => [f]

/-- Each hole is still at its place, for another reason. -/
theorem fromLibrary_kept {theirs lent shown fits facts} : Kept facts (fromLibrary theirs lent shown fits facts) := by
  refine Kept.left _ (kept_flatMap fun f _ => ?_)
  split
  · split
    · split
      · exact fun _ => ⟨_, _, List.mem_cons_self, rfl, .inl rfl⟩
      · exact says_mem List.mem_cons_self
    · exact says_mem List.mem_cons_self
  · exact says_mem List.mem_cons_self

/-- What only a file that the build leaves out can put there leads to what such a file names. -/
def byTag (tagged : String → Bool) (group : String) (facts : List Cli.Fact) : List Cli.Fact :=
  facts.map fun | .hole u h => if tagged h.why then .hole u { h with dst := .group group } else .hole u h | f => f

/-- Each hole is still at its place, and leads to less. -/
theorem byTag_kept {tagged group facts} : Kept facts (byTag tagged group facts) := by
  refine kept_map fun f _ => ?_
  split
  · split
    · exact says_hole rfl rfl
    · exact says_mem List.mem_cons_self
  · exact says_mem List.mem_cons_self

/-- **What is not known here is no name that only another language has.** -/
def onlyOurs (facts : List Cli.Fact) : List Cli.Fact := .group { name := ours, own := true } :: facts.map fun
  | .hole u h => .hole u { h with src := if h.src == .any then .group ours else h.src, dst := if h.dst == .any then .group ours else h.dst }
  | .group g => .group { g with own := true }
  | f => f

/-- A hole that is anywhere is at each name of these languages from now on. -/
theorem onlyOurs_kept {facts} : Kept facts (onlyOurs facts) := by
  refine Kept.left [_] (kept_map fun f m => ?_)
  clear m
  split
  · rename_i u h
    refine fun _ => ⟨_, _, List.mem_cons_self, rfl, ?_⟩
    by_cases e : h.src = .any
    · exact .inr ⟨e, by simp [e]⟩
    · exact .inl (by simp [e])
  · intro k ns o e; subst e; exact ⟨true, List.mem_cons_self⟩
  · exact says_mem List.mem_cons_self

/-- The name of a function that no line has is no place. -/
def placedAt (facts : List Cli.Fact) : List Cli.Fact := facts.map fun
  | .link u l => if l.at_ == "" || l.at_.contains ':' then .link u l else .link u { l with at_ := "" }
  | f => f

/-- Only the place of a link changes. -/
theorem placedAt_kept {facts} : Kept facts (placedAt facts) := by
  refine kept_map fun f _ => ?_
  split
  · split
    · exact says_mem List.mem_cons_self
    · exact fun _ => ⟨_, _, List.mem_cons_self, rfl, rfl, rfl⟩
  · exact says_mem List.mem_cons_self

/-- What is taken so far, and which links between boxes. -/
abbrev Taken := List Cli.Fact × Std.HashSet (String × String × String)

def take (s : Taken) : Cli.Fact → Taken
  | .link u l => if l.src.startsWith Program.boxHead || l.dst.startsWith Program.boxHead then
      if s.2.contains (l.src, l.rel, l.dst) then s else (.link u l :: s.1, s.2.insert (l.src, l.rel, l.dst)) else (.link u l :: s.1, s.2)
  | f => (f :: s.1, s.2)

/-- **Boxes that have each other have one name**, so one link can be there for each of them. One is enough. -/
def onePerBox (facts : List Cli.Fact) : List Cli.Fact := (facts.foldl take ([], ∅)).1

/-- Each link that counts as taken is there. -/
def Taken.Ok (s : Taken) : Prop := ∀ a r b, s.2.contains (a, r, b) = true → ∃ u l, .link u l ∈ s.1 ∧ l.rel = r ∧ l.src = a ∧ l.dst = b

theorem take_ok {s : Taken} (h : s.Ok) (f : Cli.Fact) : (take s f).Ok ∧ (∀ x ∈ s.1, x ∈ (take s f).1) ∧ Says (take s f).1 f := by
  have more {f : Cli.Fact} : Taken.Ok (f :: s.1, s.2) := fun a r b c => (h a r b c).imp fun _ h => h.imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  have add (f : Cli.Fact) : Taken.Ok (f :: s.1, s.2) ∧ (∀ x ∈ s.1, x ∈ f :: s.1) ∧ Says (f :: s.1) f := ⟨more, fun _ => List.mem_cons_of_mem _, says_mem List.mem_cons_self⟩
  cases f with
  | link u l =>
    dsimp only [take]
    split
    · split
      · rename_i c
        refine ⟨h, fun _ h => h, fun _ => ?_⟩
        obtain ⟨u', l', hl, e⟩ := h _ _ _ c
        exact ⟨u', l', hl, e⟩
      · refine ⟨fun a r b c => ?_, (add _).2⟩
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at c
        rcases c with ⟨rfl, rfl, rfl⟩ | c
        · exact ⟨u, l, List.mem_cons_self, rfl, rfl, rfl⟩
        · exact more a r b c
    · exact add _
  | _ => exact add _

theorem onePerBox_kept {facts} : Kept facts (onePerBox facts) := by
  suffices ∀ (fs : List Cli.Fact) (s : Taken), s.Ok → (∀ x ∈ s.1, x ∈ (fs.foldl take s).1) ∧ Kept fs (fs.foldl take s).1 from (this facts ([], ∅) fun _ _ _ h => by simp at h).2
  intro fs
  induction fs with
  | nil => exact fun _ _ => ⟨fun _ h => h, fun _ h => by cases h⟩
  | cons f fs ih =>
    intro s hs
    obtain ⟨ok, sub, says⟩ := take_ok hs f
    obtain ⟨h1, h2⟩ := ih _ ok
    exact ⟨fun x hx => h1 x (sub x hx), fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; exact says.mono h1) (h2 x)⟩

/-- **Where a hole leads, if more is known of it.** `to` gives its new end. What cannot be any operation that code can serve or send goes, and no other hole. -/
def aimed (to : String → Hole → Option Region) (facts : List Cli.Fact) : List Cli.Fact := facts.filterMap fun
  | .hole u h => match to u h with
    | some dst => some (.hole u { h with dst })
    | none => if h.rel = "serves" ∨ h.rel = "sends" then none else some (.hole u h)
  | f => some f

/-- Each hole of a call is still at its place. -/
theorem aimed_kept {to facts} : Kept facts (aimed to facts) := by
  intro f hf
  cases f with
  | hole u h =>
    intro r
    have mem {x} (e : (match to u h with
      | some dst => some (.hole u { h with dst })
      | none => if h.rel = "serves" ∨ h.rel = "sends" then none else some (Cli.Fact.hole u h)) = some x) : x ∈ aimed to facts := List.mem_filterMap.2 ⟨_, hf, e⟩
    cases e : to u h with
    | some dst => exact ⟨u, { h with dst }, mem (by rw [e]), rfl, .inl rfl⟩
    | none => exact ⟨u, h, mem (by rw [e]; exact ite_eq_right (by rcases r with r | r <;> simp [r])), rfl, .inl rfl⟩
  | _ => exact says_mem (List.mem_filterMap.2 ⟨_, hf, rfl⟩)

/-- info: 'Ir.Carry.leaves_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_leaf
/-- info: 'Ir.Carry.onePerBox_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms onePerBox_kept

/-! ### A declaration of Lean is a thing of its own kind -/

/-- A function gets one of the other language from who calls it. -/
@[expose] def takesAcross : String := "takes across"

/-- As `can-be`, from one language to the other one. -/
@[expose] def fitsAcross : String := "can be across"

/-- The relation of a link, by whether each end is a declaration of Lean. A name that is none is code on both sides of it, also one that only the compiler of Lean made, or a walk
that came to it would not find what goes on from there. -/
def kindRel (rel : String) (from_ to : Bool) (box : Bool) : String :=
  if rel = "runs it" then (if to then Cli.runsLean else rel)
  else if rel = "uses" then match from_, to with | true, true => "runs" | true, false => "calls" | false, true => "calls Lean" | false, false => rel
  else if from_ = to ∨ box then rel
  else if rel = "takes" then takesAcross else if rel = "can-be" then fitsAcross else rel

/-- What the compiled code of a declaration runs is a relation of its own (`wiring/lean.toml`). A hole that is not at one name is at both kinds of thing, and nobody
knows of which kind the other end is, so it stands under each relation that can lead on from there. -/
def kinds (lean : String → Bool) (fs : List Cli.Fact) : List Cli.Fact := fs.flatMap fun
  | .link u l => [.link u { l with rel := kindRel l.rel (lean l.src) (lean l.dst) (l.dst.startsWith Cli.libraryHead) }]
  | .hole u h =>
    if h.rel = "runs it" then [.hole u h, .hole u { h with rel := Cli.runsLean }] else
    if h.rel = "uses" then (match h.src with | .name n => if lean n then ["runs", "calls"] else ["uses", "calls Lean"] | _ => ["uses", "calls Lean", "runs", "calls"]).map fun rel => .hole u { h with rel } else [.hole u h]
  | .name u rel n f note g s => [.name u (if lean n then "computes" else rel) n f note g s]
  | f => [f]

end Ir.Carry
