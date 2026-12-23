module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Observation :=
  if prefixChars.isPrefixOf p.2 then some (requirement p.1 (p.2.drop prefixChars.length)) else none

partial def extractor : Extractor := ⟨fun s => (lines s.toList).filterMap ofLine⟩

theorem ofLine_eq {p : Nat × List Char} {o : Observation} (h : ofLine p = some o) :
    ∃ name, p.2 = prefixChars ++ name ∧ o = requirement p.1 name := by
  unfold ofLine at h
  split at h
  · rename_i hp
    refine ⟨p.2.drop prefixChars.length, ?_, (Option.some.inj h).symm⟩
    exact ((List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 hp)).symm
  · contradiction

theorem sound : SoundWrt model extractor := by
  sorry

theorem anchored : Anchored model extractor := by
  sorry

theorem complete : CompleteWrt model extractor := by
  sorry

end ToyRequire
