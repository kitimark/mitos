module

public import Mitos.Core.Snapshot.Check
public import Mitos.Core.Spec.Run

@[expose] public section

/-!
# From a snapshot to the rules

`scan` gives the resolver all that it takes. What admission derives from the types and the role is
derived here again, by the same definitions, so an observation that was saved comes back as it was
(`place_admitted`).
-/

namespace Mitos.Snapshot

open Run (Placed Reading)

/-! ## The observations -/

def Entry.place (e : Entry) (ts : List ObsType) (extractor repo rev path : String) (role : Role) :
    Option Placed := do
  let (t, _) ← declared? ts e.obs.type e.obs.names
  let site ← site? ts e.obs
  pure { id := e.id, repo, rev, path, origin := .extractor extractor, role
         scope := t.scope.within role, gap := t.gap, ident := ident? ts e.obs, site, obs := e.obs }

def File.placed (s : Snapshot) (f : File) : List Placed :=
  match f.extractor, f.outcome with
  | some x, .read role _ es =>
    match s.types? x, s.repo? f.repo with
    | some ts, some r => es.filterMap (·.place ts x r.name r.commit f.path role)
    | _, _ => []
  | _, _ => []

def placed (s : Snapshot) : List Placed := s.files.flatMap (·.placed s)

/-! ## The files that were not read -/

/-- The file as the rules see one that was not read. Its extractor could have found any of its types,
and any type at all where no extractor is named. -/
def File.gap (s : Snapshot) (f : File) : Rules.Skip :=
  ⟨f.repo, some f.path, (f.extractor.bind s.types?).map (·.map (·.name)), f.role?⟩

def File.isSkipped (f : File) : Bool := f.outcome matches .skipped ..

/-- The worker or its marks failed. -/
def File.isFailed (f : File) : Bool := f.outcome matches .failed .. | .refused ..

/-- The skipped files, then the failed ones. While some path is not UTF-8, all of each repository is
unread too, since the counts do not say which file it is. An excluded file is no gap. -/
def unread (s : Snapshot) : List Rules.Skip :=
  (s.files.filter (·.isSkipped)).map (·.gap s) ++ (s.files.filter (·.isFailed)).map (·.gap s) ++
    if (s.repos.map (·.unnamed)).sum = 0 then [] else s.repos.map fun r => ⟨r.name, none, none, none⟩

/-- What the resolver takes, for the table of the shipped rules and of the contexts in `builds`. -/
def scan (s : Snapshot) : Rules.Scan where
  placed     := s.placed
  skipped    := s.unread
  incomplete := Rules.LeanImport.incomplete (s.builds.map (·.context))

/-! ## Theorems -/

/-- Saving loses nothing of an admitted observation: its id, its bytes and its trusted file give it
back whole. -/
theorem place_admitted {r : Reading} {i : Nat} {p : Placed} {x : String} (h : r.place i = some p)
    (hx : r.origin = .extractor x) :
    (⟨p.id, p.obs⟩ : Entry).place r.types x r.repo r.rev r.path r.role = some p := by
  obtain ⟨-, h1, h2, h3, h4, h5, -, -, h6, h7, t, sh, hd, h8, h9⟩ := Run.place_eq_some h
  simp only [Entry.place, hd, ← h7, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := p
  simp_all

theorem Entry.place_isSome {e : Entry} {ts : List ObsType} (hts : TypesOk ts)
    (h : Conforms ts e.obs) (x repo rev path : String) (role : Role) :
    ∃ p, e.place ts x repo rev path role = some p ∧ p.id = e.id := by
  obtain ⟨t, sh, f, hd, -, -, -, hs⟩ := site_of_conforms hts h
  simp [Entry.place, hd, hs]

theorem Entry.place_ids {ts : List ObsType} (hts : TypesOk ts) (x repo rev path : String)
    (role : Role) {es : List Entry} (h : ∀ e ∈ es, Conforms ts e.obs) :
    (es.filterMap (·.place ts x repo rev path role)).map (·.id) = es.map (·.id) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨p, hp, hi⟩ := Entry.place_isSome hts (h e List.mem_cons_self) x repo rev path role
    simp only [List.filterMap_cons, hp, List.map_cons, hi,
      ih fun e he => h e (List.mem_cons_of_mem _ he)]

/-- No occurrence of a well-formed file vanishes. -/
theorem File.placed_ids {s : Snapshot} (h : s.Ok) {f : File} (hf : f ∈ s.files) :
    (f.placed s).map (·.id) = f.found.map (·.id) := by
  obtain ⟨hr, hn, -, hx⟩ := h.files f hf
  obtain ⟨x, repo, path, o⟩ := f
  cases o with
  | read role blob es =>
    cases x with
    | none => simp at hn
    | some x =>
      obtain ⟨hs, hx⟩ := hx x rfl
      obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr
      have hok : TypesOk ts := by
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ht
        exact h.types y (List.mem_of_find?_eq_some hy)
      simp only [File.placed, File.found, ht, hr]
      exact Entry.place_ids hok _ _ _ _ _ fun e he => ((hx ts ht).1 e he).1
  | _ => cases x <;> simp [File.placed, File.found]

/-- The rules see every occurrence of a well-formed snapshot, by the id that it has there. -/
theorem placed_ids {s : Snapshot} (h : s.Ok) :
    s.placed.map (·.id) = List.range s.entries.length := by
  rw [← h.ids, placed, entries, List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr fun f hf => File.placed_ids h hf

/-- So the theorems about the resolver hold of its scan. -/
theorem scan_wellFormed {s : Snapshot} (h : s.Ok) : s.scan.WellFormed := by
  simp only [Rules.Scan.WellFormed, scan, placed_ids h]
  exact List.nodup_range

end Mitos.Snapshot
