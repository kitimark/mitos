module

public import Mitos.Core.Snapshot.Record
public import Mitos.Core.Spec.Rules.Version

@[expose] public section

/-!
# What a reader can check without the repositories

`Ok` compares the snapshot with itself alone. It cannot see that a text is not in the file, that an
occurrence is missing, or that a role, a release or a digest is wrong: only a new scan of the pinned
commits shows that. It asks nothing of a build but a name of its own. A real manifest can fail
`Rules.LeanImport.Valid`, and a Lake file can come from a repository that the scan does not read.

The definitions here compare pairwise. A reader of a real snapshot has to decide the same in one pass.
-/

namespace Mitos.Snapshot

/-- What one extractor found in one file: each observation has a declared type and shape, each text
is as long as its span, and the sites come in order, no two of one type at one start. -/
def FoundOk (ts : List ObsType) (es : List Entry) : Prop :=
  (∀ e ∈ es, Conforms ts e.obs ∧ ∀ f ∈ e.obs.fields, f.text.utf8ByteSize = f.span.len) ∧
    (es.map (·.obs)).Pairwise (Before ts)

instance (ts : List ObsType) (es : List Entry) : Decidable (FoundOk ts es) := by
  unfold FoundOk; infer_instance

/-- A skipped file has no role exactly when nobody could be asked about its path. -/
def Outcome.Roled : Outcome → Prop
  | .skipped why role => role = none ↔ why = .unaskable
  | _ => True

instance : DecidablePred Outcome.Roled
  | .skipped .. => inferInstanceAs (Decidable (_ ↔ _))
  | .read .. | .failed .. | .refused .. | .excluded _ => .isTrue trivial

/-- The record names a declared repository and a declared extractor. It names no extractor exactly
when nobody could be asked about the path. -/
def File.Ok (s : Snapshot) (f : File) : Prop :=
  (s.repo? f.repo).isSome ∧ (f.extractor = none ↔ f.outcome = .skipped .unaskable none) ∧
    f.outcome.Roled ∧
    ∀ x ∈ f.extractor, (s.types? x).isSome ∧ ∀ ts ∈ s.types? x, FoundOk ts f.found

instance (s : Snapshot) (f : File) : Decidable (f.Ok s) := by unfold File.Ok; infer_instance

/-- A well-formed snapshot. -/
structure Ok (s : Snapshot) : Prop where
  rules : s.rules = Rules.version
  /-- A scan of nothing, or by nobody, is no evidence of an absence. -/
  scanned : s.repos ≠ [] ∧ s.extractors ≠ []
  repos : (s.repos.map (·.name)).Nodup
  extractors : (s.extractors.map (·.name)).Nodup
  types : ∀ x ∈ s.extractors, TypesOk x.types
  contexts : (s.builds.map (·.context.name)).Nodup
  /-- An extractor has one record for a path. -/
  records : (s.files.map fun f => (f.extractor, f.repo, f.path)).Nodup
  files : ∀ f ∈ s.files, f.Ok s
  /-- The ids are 0, 1, 2 and so on. -/
  ids : s.entries.map (·.id) = List.range s.entries.length

instance (s : Snapshot) : Decidable s.Ok :=
  decidable_of_iff (s.rules = Rules.version ∧ (s.repos ≠ [] ∧ s.extractors ≠ []) ∧
      (s.repos.map (·.name)).Nodup ∧ (s.extractors.map (·.name)).Nodup ∧
      (∀ x ∈ s.extractors, TypesOk x.types) ∧ (s.builds.map (·.context.name)).Nodup ∧
      (s.files.map fun f => (f.extractor, f.repo, f.path)).Nodup ∧ (∀ f ∈ s.files, f.Ok s) ∧
      s.entries.map (·.id) = List.range s.entries.length)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
      fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

end Mitos.Snapshot
