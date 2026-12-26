module

public import MitosRun.Saved
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
`run/MitosRun/Report.lean`: one report of a snapshot for evaluation, `report.json` and `report.md`.
`eval/score/ScanReport.lean` writes both, and no command of `mitos` does. A set of designated files and
the repository pairs that they must give are the evaluation's own, so they never limit what a command of
`mitos` shows. `run/check-evidence.sh` reads the JSON back. The JSON is Lean's derived encoding, and the
Markdown prints no untrusted text but names that pass `validName`.
-/

namespace MitosRun

open Lean (ToJson toJson)
open Mitos

/-! ## Designated files and their pairs -/

/-- A designated file, and whether the scan read there the blob that the fixture pins. -/
structure PinRow where
  case : String
  repo : String
  path : String
  same : Bool
  deriving DecidableEq, Repr

/-- Whether some extractor was given the blob `oid` at that path. -/
def readsBlob (s : Snapshot) (repo path oid : String) : Bool :=
  s.files.any fun f => f.repo == repo && f.path == path &&
    match f.outcome with
    | .read _ blob _ => blob == oid
    | _ => false

theorem readsBlob_iff {s : Snapshot} {repo path oid : String} : readsBlob s repo path oid = true ↔
    ∃ f ∈ s.files, f.repo = repo ∧ f.path = path ∧ ∃ role es, f.outcome = .read role oid es := by
  simp only [readsBlob, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases f.outcome <;> simp

/-- An observation in a pinned file. -/
def isPinned (pins : List Pinned) (o : Run.Placed) : Bool :=
  pins.any fun p => p.repo.name == o.repo && p.path == o.path

/-- Both ends of an edge's chain pass `k`. -/
def bothEnds (k : Run.Placed → Bool) (x : Rules.Evidence) : Bool :=
  x.chain.head?.any k && x.chain.getLast?.any k

theorem bothEnds_iff {k : Run.Placed → Bool} {x : Rules.Evidence} : bothEnds k x = true ↔
    (∃ r ∈ x.chain.head?, k r = true) ∧ ∃ p ∈ x.chain.getLast?, k p = true := by
  simp [bothEnds, Option.any_eq_true]

/-- The repository pairs of the edges whose requirement and provision both sit in pinned files:
exit criterion 3's count. Each pair once. -/
def pinnedPairs (pins : List Pinned) (ev : List Rules.Evidence) : List (String × String) :=
  ((ev.filter (bothEnds (isPinned pins))).map
    fun x => (x.edge.requiringRepo, x.edge.providingRepo)).dedup

theorem mem_pinnedPairs {pins : List Pinned} {ev : List Rules.Evidence} {p : String × String} :
    p ∈ pinnedPairs pins ev ↔ ∃ x ∈ ev, bothEnds (isPinned pins) x = true ∧
      (x.edge.requiringRepo, x.edge.providingRepo) = p := by
  simp only [pinnedPairs, List.mem_dedup, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨x, hx, h, rfl⟩
  · rintro ⟨x, hx, h, rfl⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩

theorem nodup_pinnedPairs (pins : List Pinned) (ev : List Rules.Evidence) :
    (pinnedPairs pins ev).Nodup := List.nodup_dedup _

/-- The pairs `want` lists that `got` lacks, and the pairs `got` has that `want` does not list. -/
def pairsDiff (want got : List (String × String)) :
    List (String × String) × List (String × String) :=
  (want.filter (· ∉ got), got.filter (· ∉ want))

theorem pairsDiff_eq_nil_iff {want got : List (String × String)} :
    pairsDiff want got = ([], []) ↔ ∀ p, p ∈ want ↔ p ∈ got := by
  simp only [pairsDiff, Prod.mk.injEq, List.filter_eq_nil_iff, decide_eq_true_eq, not_not]
  exact ⟨fun ⟨h1, h2⟩ p => ⟨h1 p, h2 p⟩, fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩⟩

/-! ## report.json -/

/-- How one file that a worker was given ended. -/
inductive FileEnd where
  | read (observations : Nat)
  | failed (status : String)
  | refused (why : Snapshot.Problem)
  deriving DecidableEq, Repr

def FileEnd.isRead : FileEnd → Bool
  | .read _ => true
  | _ => false

structure FileRow where
  plugin : String
  repo : String
  path : String
  ends : FileEnd
  deriving DecidableEq, Repr

structure SkipRow where
  plugin : Option String
  repo : String
  path : String
  why : Snapshot.Skip
  deriving DecidableEq, Repr

structure ExcludedRow where
  plugin : String
  repo : String
  path : String
  why : Exclusion
  deriving DecidableEq, Repr

deriving instance ToJson for Mitos.Identity, Mitos.Role, Mitos.Exclusion, Mitos.Span,
  Mitos.Field, Mitos.Observation, Mitos.Part, Mitos.KeyRule, Mitos.Shape, Mitos.ObsType,
  Mitos.Run.Placed, Mitos.Rules.Key, Mitos.Rules.Edge, Mitos.Snapshot.Problem, Mitos.Snapshot.Skip,
  Mitos.Snapshot.Release,
  Mitos.Snapshot.Outside, Mitos.Snapshot.Repo, Mitos.Snapshot.Extractor, FileEnd, FileRow, SkipRow, ExcludedRow, PinRow, RuleRow

/-- What a snapshot says and what follows from it, for a reader with no Lean: each observation with its
key, scope and site, the edges with the ids of their chains, the unresolved ids, and the files by how
they ended. `rules` says which types the steps of each rule take. -/
structure Report where
  repos : List Snapshot.Repo
  plugins : List Snapshot.Extractor
  rules : List RuleRow
  observations : List Run.Placed
  edges : List Rules.Edge
  unresolved : List Nat
  files : List FileRow
  skipped : List SkipRow
  excluded : List ExcludedRow
  notUtf8Paths : Nat
  pinned : List PinRow
  pinnedPairs : List (String × String)
  deriving ToJson

/-- The report of `v`, for designated files each with its blob. -/
def Report.of (v : View) (pins : List (Pinned × String)) : Report where
  repos := v.snapshot.repos
  plugins := v.snapshot.extractors
  rules := ruleRows
  observations := v.observations
  edges := v.edges
  unresolved := v.unresolved
  files := v.snapshot.files.filterMap fun f =>
    let row (ends : FileEnd) := some ⟨f.extractor.getD "", f.repo, f.path, ends⟩
    match f.outcome with
    | .read _ _ es => row (.read es.length)
    | .failed _ _ status => row (.failed status)
    | .refused _ _ why => row (.refused why)
    | _ => none
  skipped := v.snapshot.files.filterMap fun f =>
    match f.outcome with
    | .skipped why _ => some ⟨f.extractor, f.repo, f.path, why⟩
    | _ => none
  excluded := v.snapshot.files.filterMap fun f =>
    match f.outcome with
    | .excluded why => some ⟨f.extractor.getD "", f.repo, f.path, why⟩
    | _ => none
  notUtf8Paths := v.unnamed
  pinned := pins.map fun (p, blob) =>
    ⟨p.case, p.repo.name, p.path, readsBlob v.snapshot p.repo.name p.path blob⟩
  pinnedPairs := MitosRun.pinnedPairs (pins.map (·.1)) v.evidence

/-- What the evaluation asks of a scan: every file that a worker was given was read, each designated file
has its blob, and the pairs between them are the expected ones. -/
def Report.passes (r : Report) (expected : Option (List (String × String))) : Bool :=
  r.files.all (·.ends.isRead) && r.pinned.all (·.same) &&
    match expected with
    | none => true
    | some want => pairsDiff want r.pinnedPairs == ([], [])

theorem Report.passes_iff {r : Report} {expected : Option (List (String × String))} :
    r.passes expected = true ↔ (∀ f ∈ r.files, ∃ n, f.ends = .read n) ∧
      (∀ p ∈ r.pinned, p.same = true) ∧
      ∀ want, expected = some want → ∀ p, p ∈ want ↔ p ∈ r.pinnedPairs := by
  have hf : r.files.all (·.ends.isRead) = true ↔ ∀ f ∈ r.files, ∃ n, f.ends = .read n := by
    simp only [List.all_eq_true]
    refine forall₂_congr fun f _ => ?_
    cases f.ends <;> simp [FileEnd.isRead]
  have he : (match expected with
      | none => true
      | some want => pairsDiff want r.pinnedPairs == ([], [])) = true ↔
      ∀ want, expected = some want → ∀ p, p ∈ want ↔ p ∈ r.pinnedPairs := by
    cases expected with
    | none => simp
    | some want => simp only [beq_iff_eq, Option.some.injEq, forall_eq', pairsDiff_eq_nil_iff]
  simp only [passes, Bool.and_eq_true, hf, he, List.all_eq_true, and_assoc]

/-! ## report.md -/

/-- A name as report.md prints it: itself when it passes `validName`, which admits only
`[A-Za-z0-9_-]`, and otherwise a fixed placeholder. So no text that a repository, a worker or a
tree holds reaches the Markdown. -/
def shown (s : String) : String := if validName s then s else "(not a name)"

theorem shown_safe (s : String) : validName (shown s) = true ∨ shown s = "(not a name)" := by
  unfold shown; split <;> simp_all

/-- Printable ASCII with none of the characters that open code, a link, a tag or a table. -/
def Plain (s : String) : Prop :=
  ∀ c ∈ s.toList, 0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7e ∧ c ≠ '`' ∧ c ≠ '<' ∧ c ≠ '[' ∧ c ≠ '|'

def plainB (s : String) : Bool :=
  s.toList.all fun c => decide (0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7e ∧ c ≠ '`' ∧ c ≠ '<' ∧ c ≠ '[' ∧
    c ≠ '|')

theorem plainB_iff {s : String} : plainB s = true ↔ Plain s := by
  simp [plainB, Plain]

theorem Plain.append {a b : String} (ha : Plain a) (hb : Plain b) : Plain (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem alnum_range (c : Char) (h : c.isAlphanum = true) :
    (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5a) ∨
      (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7a) := by
  simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  have e : c.toNat = c.val.toNat := rfl
  rw [e]
  simp at h
  omega

theorem plain_of_range {c : Char} (h : (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
    (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5a) ∨ (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7a)) :
    0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7e ∧ c ≠ '`' ∧ c ≠ '<' ∧ c ≠ '[' ∧ c ≠ '|' := by
  have n1 : c ≠ '`' := fun e => by subst e; revert h; decide
  have n2 : c ≠ '<' := fun e => by subst e; revert h; decide
  have n3 : c ≠ '[' := fun e => by subst e; revert h; decide
  have n4 : c ≠ '|' := fun e => by subst e; revert h; decide
  exact ⟨by omega, by omega, n1, n2, n3, n4⟩

theorem plain_shown (s : String) : Plain (shown s) := by
  unfold shown
  split
  · rename_i h
    intro c hc
    have h' := (validName_iff.1 h).2.2.1 c hc
    rcases h' with ⟨h1, -⟩ | rfl | rfl
    · exact plain_of_range (alnum_range c h1)
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact plainB_iff.1 (by decide)

theorem plain_repr (n : Nat) : Plain n.repr := by
  intro c hc
  rw [Nat.toList_repr] at hc
  have := Char.isDigit_iff_toNat.1 (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  exact plain_of_range (Or.inl (by simpa using this))

theorem plain_lit {s : String} (h : plainB s = true) : Plain s := plainB_iff.1 h

/-- One count line: `<label>: <n>`, which `run/check-evidence.sh` reads back. -/
def countLine (label : String) (n : Nat) : String := label ++ ": " ++ n.repr

theorem plain_countLine {label : String} (h : Plain label) (n : Nat) : Plain (countLine label n) :=
  (h.append (plain_lit (by decide))).append (plain_repr n)

/-- The pairs (requiring, providing) of the edges with the number of edges of each, in the order
of their first edge. -/
def pairCounts (es : List Rules.Edge) : List ((String × String) × Nat) :=
  let ps := es.map fun e => (e.requiringRepo, e.providingRepo)
  ps.dedup.map fun p => (p, ps.count p)

def pairLine (p : (String × String) × Nat) : String :=
  "- " ++ shown p.1.1 ++ " -> " ++ shown p.1.2 ++ ": " ++ p.2.repr

def mdHead (r : Report) : List String :=
  [ "# mitos scan", "",
    countLine "repositories" r.repos.length, countLine "plugins" r.plugins.length,
    countLine "observations" r.observations.length,
    countLine "gaps" (r.observations.countP (·.gap)),
    countLine "unused" (unused r.rules r.unresolved r.observations).length,
    countLine "edges" r.edges.length, countLine "unresolved" r.unresolved.length,
    countLine "files" r.files.length, countLine "skipped" r.skipped.length,
    countLine "excluded" r.excluded.length, countLine "notUtf8" r.notUtf8Paths,
    countLine "pinned" r.pinned.length, countLine "pairs" r.pinnedPairs.length ]

def mdPlugins (r : Report) : List String :=
  [ "", "## plugins" ] ++ r.plugins.map fun p => "- " ++ shown p.name ++ " " ++ shown p.inputs

def mdRepoPairs (r : Report) : List String :=
  [ "", "## repository pairs" ] ++ (pairCounts r.edges).map pairLine

def pinLine (p : PinRow) : String :=
  "- " ++ shown p.case ++ " " ++ shown p.repo ++ ": " ++ (if p.same then "same" else "differs")

def mdPins (r : Report) : List String := [ "", "## pinned files" ] ++ r.pinned.map pinLine

def mdPinnedPairs (r : Report) : List String :=
  [ "", "## pinned pairs" ] ++ r.pinnedPairs.map fun p => "- " ++ shown p.1 ++ " -> " ++ shown p.2

/-- report.md as lines: counts, the plugins with the digest of their inputs, the repository pairs
with their edge counts, the pinned files and the pinned pairs. Each line is built from a fixed
text, `shown` names and `Nat.repr` numbers only. -/
def mdLines (r : Report) : List String :=
  mdHead r ++ mdPlugins r ++ mdRepoPairs r ++ mdPins r ++ mdPinnedPairs r

def renderMd (r : Report) : String := String.join ((mdLines r).map (· ++ "\n"))

theorem renderMd_eq (r : Report) : renderMd r = String.join ((mdLines r).map (· ++ "\n")) := rfl

theorem plain_mdLines (r : Report) : ∀ l ∈ mdLines r, Plain l := by
  have lit : ∀ {s : String}, plainB s = true → Plain s := plain_lit
  have cl : ∀ {s : String}, plainB s = true → ∀ n, Plain (countLine s n) :=
    fun h n => plain_countLine (plain_lit h) n
  simp only [mdLines, List.forall_mem_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [mdHead, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    constructorm* _ ∧ _ <;> first | exact lit (by decide) | exact cl (by decide) _
  · simp only [mdPlugins, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, List.forall_mem_map]
    refine ⟨⟨lit (by decide), lit (by decide)⟩, fun p _ => ?_⟩
    exact (((lit (by decide)).append (plain_shown _)).append (lit (by decide))).append
      (plain_shown _)
  · simp only [mdRepoPairs, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, List.forall_mem_map]
    refine ⟨⟨lit (by decide), lit (by decide)⟩, fun p _ => ?_⟩
    exact (((((lit (by decide)).append (plain_shown _)).append (lit (by decide))).append
      (plain_shown _)).append (lit (by decide))).append (plain_repr _)
  · simp only [mdPins, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, List.forall_mem_map]
    refine ⟨⟨lit (by decide), lit (by decide)⟩, fun p _ => ?_⟩
    unfold pinLine
    exact (((((lit (by decide)).append (plain_shown _)).append (lit (by decide))).append
      (plain_shown _)).append (lit (by decide))).append (by split <;> exact lit (by decide))
  · simp only [mdPinnedPairs, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true, List.forall_mem_map]
    refine ⟨⟨lit (by decide), lit (by decide)⟩, fun p _ => ?_⟩
    exact (((lit (by decide)).append (plain_shown _)).append (lit (by decide))).append
      (plain_shown _)

theorem renderMd_ascii (r : Report) :
    ∀ c ∈ (renderMd r).toList, c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≤ 0x7e) := by
  intro c hc
  rw [renderMd, String.toList_join] at hc
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, ⟨l, hl, rfl⟩, hc⟩ := hc
  rw [String.toList_append, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inr ⟨(plain_mdLines r l hl c hc).1, (plain_mdLines r l hl c hc).2.1⟩
  · exact Or.inl (by simpa using hc)

theorem renderMd_no_markup (r : Report) :
    ∀ l ∈ mdLines r, '`' ∉ l.toList ∧ '<' ∉ l.toList ∧ '[' ∉ l.toList ∧ '|' ∉ l.toList := by
  intro l hl
  have h := plain_mdLines r l hl
  exact ⟨fun hm => (h _ hm).2.2.1 rfl, fun hm => (h _ hm).2.2.2.1 rfl,
    fun hm => (h _ hm).2.2.2.2.1 rfl, fun hm => (h _ hm).2.2.2.2.2 rfl⟩

/-- The count lines of report.md hold the lengths of the arrays that report.json prints under the same
names (`notUtf8` is its `notUtf8Paths`, `gaps` counts the observations with `gap`, and `unused` those that
no rule reads and that are not unresolved). `run/check-evidence.sh` reads them back. -/
theorem mdLines_counts (r : Report) :
    countLine "observations" r.observations.length ∈ mdLines r ∧
    countLine "gaps" (r.observations.countP (·.gap)) ∈ mdLines r ∧
    countLine "unused" (unused r.rules r.unresolved r.observations).length ∈ mdLines r ∧
    countLine "edges" r.edges.length ∈ mdLines r ∧
    countLine "unresolved" r.unresolved.length ∈ mdLines r ∧
    countLine "files" r.files.length ∈ mdLines r ∧
    countLine "skipped" r.skipped.length ∈ mdLines r ∧
    countLine "excluded" r.excluded.length ∈ mdLines r ∧
    countLine "notUtf8" r.notUtf8Paths ∈ mdLines r := by
  simp [mdLines, mdHead]

end MitosRun
