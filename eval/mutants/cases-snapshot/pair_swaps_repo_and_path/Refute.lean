import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

def f : File := ⟨some "GoMod", "shop", "go.mod", .skipped .tooLarge (some .source)⟩
def s : Snapshot := Examples.withFiles [f]

/-- What it writes ends with the file's line, where the path stands as the repository. -/
theorem line {v : Query.J} {l : ByteArray} (h : Impl.JsonText.write limits v = some l) :
    l = ((Impl.JsonText.put "" v).push '\n').toUTF8 := by
  unfold Impl.JsonText.write at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem swapped : (Impl.JsonText.put "" (jFile { f with repo := f.path, path := f.repo })).push '\n' =
    "{\"kind\":\"file\",\"extractor\":\"GoMod\",\"repo\":\"go.mod\",\"path\":\"shop\"," ++
      "\"role\":\"source\",\"end\":\"skipped\",\"why\":\"too_large\"}\n" := by
  change (Impl.JsonText.put "" (.obj [("kind", .str "file"), ("extractor", .str "GoMod"),
    ("repo", .str "go.mod"), ("path", .str "shop"), ("role", .str "source"),
    ("end", .str "skipped"), ("why", .str "too_large")])).push _ = _
  simp only [Impl.JsonText.put, Impl.JsonText.put.members, Impl.JsonText.putString,
    String.foldl_eq_foldl_toList]
  decide +kernel

/-- The file's line is the last one, and it holds no number. The digits of the manifest's numbers do
not compute in a proof. -/
theorem ends : s.encoding = JsonText.encoding (jManifest s) ++ JsonText.encoding (jFile f) := by
  change _ ++ (_ ++ ByteArray.empty) = _
  rw [ByteArray.append_empty]

theorem write_exact : ¬ WriteExact Impl.Snapshot.write := by
  intro h
  have hw := (h s _).2 ⟨by decide +kernel, rfl⟩
  obtain ⟨m, -, hw⟩ := Option.bind_eq_some_iff.1 hw
  simp only [show s.builds = [] from rfl, show s.files = [f] from rfl, Impl.Snapshot.writeLines,
    Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at hw
  obtain ⟨l, hl, hw⟩ := hw
  rw [line hl, swapped] at hw
  have : _ <:+ s.encoding.data.toList :=
    ⟨m.data.toList, by rw [← hw, ByteArray.data_append, Array.toList_append]⟩
  rw [ends, ByteArray.data_append, Array.toList_append] at this
  exact absurd (List.suffix_of_suffix_length_le this (List.suffix_append ..) (by decide +kernel))
    (by decide +kernel)

end Mitos.Refute
