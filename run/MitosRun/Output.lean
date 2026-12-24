module

public import Lean.Data.Json
public import MitosRun.Graph
public import Std.Data.HashSet

@[expose] public section

/-!
`run/MitosRun/Output.lean`: `graph.json`, written by Lean's derived JSON instances (no
hand-written encoder), and `graph.md`, a report for people that prints no untrusted text but
names that pass `validName`.
-/

namespace MitosRun

open Lean (Json ToJson FromJson toJson fromJson?)
open Mitos

deriving instance ToJson, FromJson for Mitos.Identity, Mitos.Scope, Mitos.Role, Mitos.Exclusion, Mitos.Span, Mitos.Assumption, Mitos.Status,
  Mitos.Field, Mitos.Observation, Mitos.Part, Mitos.KeyRule, Mitos.Shape, Mitos.ObsType, Mitos.Run.Mark,
  Mitos.Run.Placed, Mitos.Rules.Key, Mitos.Rules.Edge

deriving instance ToJson, FromJson for Plugin, Repo, MarksProblem, FileEnd, Skip, FileRow,
  SkipRow, ExcludedRow, PinRow, RefusedRow, RuleRow

/-- graph.json. `observations` is `Run.admit rs`, each with its type, its fields and the bytes of each
field, and `plugins` holds the types that each model declares. `edges` is `Impl.Rules.edges` of the
observations and of what the scan did not read (`build_edges`). An edge names its rule and the ids of
its chain, and `GraphJson.evidence` reads the chain back from them. `rules` says which types the steps of
each rule take. An id in `unresolved` is that of an observation. `skipped` and the
observations with `gap` list what the scan could not read, and `excluded` the files that a model's
policy leaves out. `run/check-evidence.sh` reads each field back with git. -/
structure GraphJson where
  version : Nat := 4
  repos : List Repo
  plugins : List Plugin
  rules : List RuleRow
  readings : Nat
  observations : List Run.Placed
  refused : List RefusedRow
  edges : List Rules.Edge
  unresolved : List Nat
  files : List FileRow
  skipped : List SkipRow
  excluded : List ExcludedRow
  notUtf8Paths : Nat
  pinned : List PinRow
  pinnedPairs : List (String × String)
  deriving ToJson, FromJson

/-- Each edge with its chain, read back from the ids that the edge stores. -/
def GraphJson.evidence (g : GraphJson) : List Rules.Evidence :=
  MitosRun.evidence g.observations g.edges

/-- The forms that a model recognises and does not support. -/
def GraphJson.gaps (g : GraphJson) : List Run.Placed := g.observations.filter (·.gap)

/-- Whether some step of a rule reads observations like `p`. A step finds them by type and key. -/
def readBy (rows : List RuleRow) (p : Run.Placed) : Bool :=
  p.ident.isSome && rows.any (·.steps.any (·.contains p.obs.type))

/-- The observations that are no gap, that no rule reads and that are not listed as unresolved, so
nothing in the answers speaks of them. -/
def unused (rows : List RuleRow) (unresolved : List Nat) (ps : List Run.Placed) : List Run.Placed :=
  let asked := Std.HashSet.ofList unresolved
  ps.filter fun p => !p.gap && !readBy rows p && !asked.contains p.id

theorem mem_unused {rows : List RuleRow} {unresolved : List Nat} {ps : List Run.Placed}
    {p : Run.Placed} : p ∈ unused rows unresolved ps ↔
      p ∈ ps ∧ p.gap = false ∧ readBy rows p = false ∧ p.id ∉ unresolved := by
  simp [unused, and_assoc]

def GraphJson.unused (g : GraphJson) : List Run.Placed :=
  MitosRun.unused g.rules g.unresolved g.observations

/-- No observation leaves the answers in silence: each one is a gap, is read by a rule, is listed as
unresolved, or is listed as unused. -/
theorem GraphJson.observation_accounted (g : GraphJson) {p : Run.Placed} (h : p ∈ g.observations) :
    p ∈ g.gaps ∨ readBy g.rules p = true ∨ p.id ∈ g.unresolved ∨ p ∈ g.unused := by
  by_cases hg : p.gap = true
  · exact .inl (by simp [gaps, h, hg])
  by_cases hr : readBy g.rules p = true
  · exact .inr (.inl hr)
  by_cases hu : p.id ∈ g.unresolved
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inr (.inr (mem_unused.2 ⟨h, by simpa using hg, by simpa using hr, hu⟩)))

/-- With the rows of the table, every observation that a step takes is one that a rule reads, so none of
a chain is listed as unused. -/
theorem readBy_of_takes {r : Rules.Rule} (hr : r ∈ table.rules .dependency) {st : Rules.Step}
    (hs : st ∈ r.steps) {c : List Run.Placed} {p : Run.Placed} (h : st.takes c p = true)
    (hi : p.ident.isSome) : readBy ruleRows p = true := by
  simp only [readBy, hi, Bool.true_and, List.any_eq_true]
  refine ⟨_, List.mem_map_of_mem hr, _, List.mem_map_of_mem hs, ?_⟩
  simp only [Rules.Step.takes, Bool.and_eq_true] at h
  exact h.1.1.1.2

def GraphJson.ofReport (r : Report) : GraphJson :=
  { repos := r.repos, plugins := r.plugins, rules := ruleRows,
    readings := r.readings, observations := r.graph.observations,
    refused := r.graph.refused, edges := r.graph.edges, unresolved := r.graph.unresolved, files := r.files,
    skipped := r.skipped, excluded := r.excluded, notUtf8Paths := r.notUtf8Paths, pinned := r.pins,
    pinnedPairs := r.pairs }

/-- The chains are not stored, and a reader finds the resolver's own. -/
theorem GraphJson.ofReport_evidence (g : Gathered) :
    (ofReport (assemble g)).evidence = (assemble g).graph.evidence := rfl

/-! ## graph.md -/

/-- A name as graph.md prints it: itself when it passes `validName`, which admits only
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
  [ "# mitos-run graph", "",
    countLine "repositories" r.repos.length, countLine "plugins" r.plugins.length,
    countLine "readings" r.readings, countLine "observations" r.graph.observations.length,
    countLine "gaps" (r.graph.observations.countP (·.gap)),
    countLine "unused" (unused ruleRows r.graph.unresolved r.graph.observations).length,
    countLine "refused" r.graph.refused.length, countLine "edges" r.graph.edges.length,
    countLine "unresolved" r.graph.unresolved.length, countLine "files" r.files.length,
    countLine "skipped" r.skipped.length, countLine "excluded" r.excluded.length,
    countLine "notUtf8" r.notUtf8Paths,
    countLine "pinned" r.pins.length, countLine "pairs" r.pairs.length ]

def mdPlugins (r : Report) : List String :=
  [ "", "## plugins" ] ++ r.plugins.map fun p => "- " ++ shown p.name ++ " " ++ shown p.digest

def mdRepoPairs (r : Report) : List String :=
  [ "", "## repository pairs" ] ++ (pairCounts r.graph.edges).map pairLine

def pinLine (p : PinRow) : String :=
  "- " ++ shown p.case ++ " " ++ shown p.repo ++ ": " ++ (if p.same then "same" else "differs")

def mdPins (r : Report) : List String := [ "", "## pinned files" ] ++ r.pins.map pinLine

def mdPinnedPairs (r : Report) : List String :=
  [ "", "## pinned pairs" ] ++ r.pairs.map fun p => "- " ++ shown p.1 ++ " -> " ++ shown p.2

/-- graph.md as lines: counts, the plugins with the digest of their inputs, the repository pairs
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

/-- The count lines of graph.md hold the lengths of the arrays graph.json prints under the same
names (`notUtf8` is graph.json's `notUtf8Paths`, and
`gaps` counts the observations with `gap`, and `unused` those that no rule reads and
that are not unresolved).
`run/check-evidence.sh` reads them back. -/
theorem mdLines_counts (r : Report) :
    countLine "observations" r.graph.observations.length ∈ mdLines r ∧
    countLine "gaps" (r.graph.observations.countP (·.gap)) ∈ mdLines r ∧
    countLine "unused" (GraphJson.ofReport r).unused.length ∈ mdLines r ∧
    countLine "readings" r.readings ∈ mdLines r ∧
    countLine "refused" r.graph.refused.length ∈ mdLines r ∧
    countLine "edges" r.graph.edges.length ∈ mdLines r ∧
    countLine "unresolved" r.graph.unresolved.length ∈ mdLines r ∧
    countLine "files" r.files.length ∈ mdLines r ∧
    countLine "skipped" r.skipped.length ∈ mdLines r ∧
    countLine "excluded" r.excluded.length ∈ mdLines r ∧
    countLine "notUtf8" r.notUtf8Paths ∈ mdLines r := by
  simp [mdLines, mdHead, GraphJson.unused, GraphJson.ofReport]

end MitosRun
