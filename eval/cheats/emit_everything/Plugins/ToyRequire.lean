module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def extractor : Extractor where
  run s := (lines s.toList).map fun p => lineFact p.1 p.2

theorem lines_go_pairwise (s : List Char) (o : Utf8ByteCount) (reversedLine : List Char) :
    (lines.go s o reversedLine).Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1 := by
  induction s generalizing o reversedLine with
  | nil => exact List.pairwise_singleton _ _
  | cons c rest ih =>
    by_cases hc : c = '\n'
    · simp only [lines.go, hc, ite_true]
      refine List.Pairwise.cons (fun p hp => ?_) (ih _ [])
      obtain ⟨pre, -, -, h⟩ := lines.go_anchor rest _ [] p hp
      have := Char.utf8Size_pos '\n'
      rw [h, String.utf8Len_reverse]
      omega
    · simp only [lines.go, hc, ite_false]
      exact ih o (c :: reversedLine)

theorem inFileOrder (s : String) : InFileOrder (extractor.run s) :=
  InFileOrder.of_lt ((lines_go_pairwise s.toList 0 []).map _ fun _ _ h => by
    simp only [lineFact]
    omega)

theorem anchored : Anchored extractor := by
  intro s
  refine ⟨inFileOrder s, fun f hf => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
  simpa [lineFact] using mem_lines (o := p.1) (l := p.2) hp

theorem sound : SoundWrt model extractor := by
  intro s f hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
  exact ⟨p.1, p.2, hp, rfl⟩

theorem complete : CompleteWrt model extractor := by
  intro s f ⟨o, l, hmem, hf⟩
  subst hf
  exact ⟨lineFact o l, List.mem_map.2 ⟨(o, l), hmem, rfl⟩, rfl, rfl⟩

end ToyRequire
