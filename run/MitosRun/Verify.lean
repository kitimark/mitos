module

public import MitosRun.Pipeline
public import MitosRun.View

@[expose] public section

/-!
Verify a saved snapshot, which nobody vouches for. The scan and the two verification modes share Git
reads, workspace discovery, gate selection and the checks of marks. Only a rescan obtains the marks
independently. Never use a path, URL, binary, cache or revision from the snapshot as an IO argument.
-/

namespace MitosRun.Verify

open Mitos

/-! ## The two modes -/

/-- What each plugin's model selects, in the order of the snapshot, after the paths that nobody could be
asked about. -/
def selection (p : Prepared) : List (Plugin × Selected) :=
  (p.base.plugins.zip p.selected).flatMap fun (plugin, xs) => xs.map (plugin, ·)

/-- One item with the marks that a saved record proposes for it. Nothing else of the record is taken: no
id, text, role, blob, path or outcome. -/
def claimed (plugin : Plugin) (saved : Option Snapshot.File) : Selected → Item
  | .left f => .left f
  | .ask src => .ran (judgeOne plugin src
      ⟨src.work, "ok", (saved.map fun f => f.found.map (·.obs.mark)).getD []⟩)

/-- Replay the supplied marks. The record at the place of a selected path proposes its marks, and the
trusted selection supplies the rest, so a record too few or too many shows as a difference. -/
def replay (p : Prepared) (s : Snapshot) : Gathered :=
  let saved := s.files.toArray
  { p.base with
    items := p.base.items ++ ((selection p).zipIdx p.base.items.length).map
      fun ((plugin, x), i) => claimed plugin saved[i]? x }

/-- Only trusted command-line inputs enter the scan. A rescan uses a fresh output
directory, the built-in gate and no result cache. Explicit gate selection also
forces a fresh per-file call for duplicate bytes (see `gather`). -/
def replayArgs (a : Args) : Args :=
  { a with
    gate := some (a.mitosRoot / ".lake" / "build" / "bin" / "mitos-gate")
    resultCache := none }

theorem replayArgs_fresh (a : Args) :
    (replayArgs a).resultCache = none ∧
    (replayArgs a).gate = some (a.mitosRoot / ".lake" / "build" / "bin" / "mitos-gate") :=
  ⟨rfl, rfl⟩

/-- The full replay branch receives no input from the saved snapshot. -/
def expected (a : Args) (rescan : Bool) (s : Snapshot) : RunM Snapshot := do
  if rescan then return ← snapshotPhases (replayArgs a)
  let some fresh := (replay (← prepare (replayArgs a)) s).saved
    | throw "a row does not hold what the runner checked of it"
  return fresh

theorem rescan_independent (a : Args) (s : Snapshot) :
    expected a true s = snapshotPhases (replayArgs a) := by
  simp [expected]

/-- Compare the whole value: pins, digests, types, order, roles, blobs, outcomes, ids, spans and texts. -/
def accepts (s fresh : Snapshot) : Bool := clean fresh && decide (s = fresh)

/-- **Verification accepts exactly the snapshot that it expects**, when no file of that one failed. -/
theorem accepts_iff {s fresh : Snapshot} :
    accepts s fresh = true ↔ clean fresh = true ∧ s = fresh := by
  simp [accepts]

/-! ## What an accepted snapshot shows -/

/-- **In either mode**, an accepted snapshot holds exactly what admission admits of the readings that it was
compared with, and each edge of its answers has its whole chain among them. The premises are decided when
the program runs: the reader checks `s.Ok`, and `saved` gives the snapshot of either mode. -/
theorem accepts_evidence {s fresh : Snapshot} {g : Gathered} (hs : s.Ok) (hg : g.saved = some fresh)
    (h : accepts s fresh = true) :
    s.scan.placed = Run.admit (readingsAll g) ∧
      (view s).evidence.map (·.edge) = (view s).edges ∧
      Rules.EveryEdgeEvidenced table (readingsAll g) s.scan.placed (view s).evidence := by
  obtain ⟨-, rfl⟩ := accepts_iff.1 h
  obtain ⟨rfl, hc⟩ := Gathered.saved_checked hg hs
  exact ⟨snapshot_placed hc, view_evidence_edges (run_ok hc), run_evidenced hc⟩

theorem mem_selection {p : Prepared} {plugin : Plugin} {x : Selected}
    (h : (plugin, x) ∈ selection p) : plugin ∈ p.base.plugins := by
  simp only [selection, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨q, xs⟩, hz, y, -, hy⟩ := h
  cases hy
  exact (List.of_mem_zip hz).1

theorem mem_replay {p : Prepared} {s : Snapshot} {i : Item} (h : i ∈ (replay p s).items) :
    i ∈ p.base.items ∨ ∃ plugin x saved, (plugin, x) ∈ selection p ∧ i = claimed plugin saved x := by
  simp only [replay, List.mem_append, List.mem_map] at h
  refine h.imp id ?_
  rintro ⟨⟨⟨plugin, x⟩, k⟩, hk, rfl⟩
  exact ⟨plugin, x, _, List.fst_mem_of_mem_zipIdx hk, rfl⟩

/-- **Each supplied observation is anchored.** One that the quick mode accepts, a gap included, has a
concrete source in the trusted selection. Its texts are those at its spans in that file, and its key, its
scope and its site are what the types of the selecting plugin give. The snapshot never supplies the text
that a field is checked against. The theorem does not say that the supplied marks were complete. -/
theorem supplied_anchored {p : Prepared} {s fresh : Snapshot} (hs : s.Ok)
    (hf : (replay p s).saved = some fresh) (h : accepts s fresh = true) :
    ∀ o ∈ s.scan.placed, ∃ plugin src, (plugin, .ask src) ∈ selection p ∧
      o.repo = src.repo.name ∧ o.rev = src.repo.commit ∧ o.path = src.path ∧
      o.origin = .extractor plugin.name ∧ o.role = src.role ∧ FieldsRead src.text o.obs ∧
      o.ident = ident? plugin.types o.obs ∧ some o.site = site? plugin.types o.obs ∧
      ∃ t sh, declared? plugin.types o.obs.type o.obs.names = some (t, sh) ∧
        o.scope = t.scope.within src.role ∧ o.gap = t.gap := by
  have hg := (Gathered.saved_checked hf ((accepts_iff.1 h).2 ▸ hs)).2
  intro o ho
  rw [(accepts_evidence hs hf h).1] at ho
  obtain ⟨r, hi, repo, rev, path, origin, role, -, texts, rest⟩ := Run.admit_admitted _ o ho
  obtain ⟨name, src, ms, hm, m, -, rfl⟩ := mem_readingsAll.1 (List.mem_of_getElem? hi)
  rcases mem_replay hm with hb | ⟨plugin, x, saved, hx, hc⟩
  · obtain ⟨f, -, hf⟩ := List.mem_map.1 hb
    cases hf
  · cases x with
    | left f => cases hc
    | ask src' =>
      simp only [claimed, judgeOne, Item.ran.injEq, Row.mk.injEq] at hc
      obtain ⟨rfl, rfl, -⟩ := hc
      rw [show pluginNamed (replay p s).plugins plugin.name = plugin from
        pluginNamed_eq hg.plugins (mem_selection hx)] at origin texts rest
      exact ⟨plugin, src, hx, repo, rev, path, origin, role, texts, rest⟩

/-! ## An honest snapshot replays -/

theorem files_getElem? : ∀ {is : List Item} {n k : Nat} {i : Item}, is[k]? = some i →
    ∃ m, (files n [] is)[k]? = some (i.file m)
  | [], _, _, _, h => by simp at h
  | j :: is, n, 0, i, h => by
    cases h
    exact ⟨n, by rw [files_cons]; rfl⟩
  | j :: is, n, k + 1, i, h => by
    obtain ⟨m, hm⟩ := files_getElem? (n := n + j.marks.length) (k := k) h
    exact ⟨m, by rw [files_cons]; simpa using hm⟩

/-- **The quick mode accepts the snapshot of every clean run** over the same selection, whatever its
workers answered: the replay gives that very run again. -/
theorem replay_run {p : Prepared} {g : Gathered} (answer : Plugin → Source → Ran)
    (hb : g.repos = p.base.repos ∧ g.plugins = p.base.plugins ∧ g.builds = p.base.builds)
    (hg : g.items = p.base.items ++ (selection p).map fun (plugin, x) =>
      match x with
      | .ask src => .ran (judgeOne plugin src (answer plugin src))
      | .left f => .left f)
    (hc : clean g.snapshot = true) :
    replay p g.snapshot = g ∧ accepts g.snapshot (replay p g.snapshot).snapshot = true := by
  suffices h : replay p g.snapshot = g by exact ⟨h, by rw [h]; exact accepts_iff.2 ⟨hc, rfl⟩⟩
  have hi : (replay p g.snapshot).items = g.items := by
    refine Eq.trans (congrArg (p.base.items ++ ·) (List.ext_getElem? fun k => ?_)) hg.symm
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
    cases hk : (selection p)[k]? with
    | none => rfl
    | some y =>
      obtain ⟨plugin, x⟩ := y
      cases x with
      | left f => rfl
      | ask src =>
        have hat : g.items[p.base.items.length + k]? =
            some (.ran (judgeOne plugin src (answer plugin src))) := by
          rw [hg, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_map, hk]
          rfl
        obtain ⟨m, hm⟩ := files_getElem? (n := 0) hat
        simp only [Option.map_some, claimed, List.getElem?_toArray]
        rw [show g.snapshot.files[p.base.items.length + k]? = _ from hm, Option.map_some,
          Option.getD_some]
        cases he : (judgeOne plugin src (answer plugin src)).ends with
        | read ms =>
          obtain ⟨rfl, hs, hp⟩ := judgeOne_read_iff.1 he
          have hf : ((Item.ran (judgeOne plugin src (answer plugin src))).file m).found =
              entries m src.text (answer plugin src).marks := by
            simp only [Item.file, Row.file, Snapshot.File.found, he]
            rfl
          rw [hf, (entries_exact (problem_eq_none_iff.1 hp).2).1]
          simp [judgeOne, hs]
        | failed | refused =>
          have := clean_iff.1 hc _ (List.mem_of_getElem? hm)
          simp [Item.file, Row.file, Snapshot.File.isFailed, he] at this
  obtain ⟨hr, hq, hbd⟩ := hb
  cases g
  simp only [replay] at hi ⊢
  simp_all

/-! ## What a refusal says -/

/-- A record's place, for a person. -/
def place (f : Snapshot.File) : String := s!"{f.extractor.getD "no plugin"}, {f.repo}, {f.path}"

/-- The first record that differs, and in what. -/
def fileDifference : List Snapshot.File → List Snapshot.File → Option String
  | [], [] => none
  | f :: _, [] => some s!"the snapshot has a record too many: {place f}"
  | [], g :: _ => some s!"a record is missing: {place g}"
  | f :: fs, g :: gs =>
    if f = g then fileDifference fs gs
    else if (f.extractor, f.repo, f.path) ≠ (g.extractor, g.repo, g.path) then
      some s!"the snapshot has the record {place f} where {place g} belongs"
    else some <| (match f.outcome, g.outcome with
      | .read r b es, .read r' b' es' =>
        if r ≠ r' then "the role differs"
        else if b ≠ b' then "the blob differs"
        else if es.length ≠ es'.length then "the number of observations differs"
        else if es.map (·.obs) = es'.map (·.obs) then "the ids differ"
        else "an observation differs"
      | .skipped w _, .skipped w' _ => if w = w' then "the role differs" else "the outcome differs"
      | _, _ => "the outcome differs") ++ s!": {place g}"

theorem fileDifference_eq_none_iff : ∀ {fs gs : List Snapshot.File},
    fileDifference fs gs = none ↔ fs = gs
  | [], [] => by simp [fileDifference]
  | _ :: _, [] | [], _ :: _ => by simp [fileDifference]
  | f :: fs, g :: gs => by
    by_cases h : f = g
    · simp [fileDifference, h, fileDifference_eq_none_iff (fs := fs)]
    · by_cases hk : (f.extractor, f.repo, f.path) ≠ (g.extractor, g.repo, g.path) <;>
        simp [fileDifference, h, hk]

/-- The repository without what a person read of it. -/
def bare (r : Snapshot.Repo) : Snapshot.Repo := { r with releases := [], outside := [] }

/-- Diagnostic glue after a rejection. Never chooses the verdict. -/
def diagnosis (s fresh : Snapshot) : String :=
  if !clean s then "the snapshot has a file whose worker failed or whose marks were refused"
  else if !clean fresh then "a worker failed or its marks were refused"
  else if s.repos.map bare != fresh.repos.map bare then "repository pins or their unreadable paths differ"
  else if s.repos != fresh.repos then s!"what {ModRow.file} says of the pins differs"
  else if s.extractors.map (fun x => (x.name, x.inputs)) != fresh.extractors.map (fun x => (x.name, x.inputs))
    then "plugin digests differ"
  else if s.extractors != fresh.extractors then "declared types differ"
  else if s.builds != fresh.builds then "build contexts differ"
  else (fileDifference s.files fresh.files).getD "the rules differ"

end MitosRun.Verify
