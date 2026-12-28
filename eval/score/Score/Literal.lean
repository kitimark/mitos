module

public import Mitos.Core.Obligations

public section

namespace Score.Literal

/-- A successful literal search witnesses the exact UTF-8 bytes, even with a
multibyte prefix or suffix. -/
theorem contains_bytes {s t : String} (h : s.contains t = true) :
    ∃ pre post : ByteArray, s.toUTF8 = pre ++ t.toUTF8 ++ post := by
  obtain ⟨a, b, he⟩ := String.contains_string_iff.mp h
  have eq := congrArg String.ofList he
  simp only [String.ofList_append, String.ofList_toList] at eq
  refine ⟨a.utf8Encode, b.utf8Encode, ?_⟩
  rw [← eq]
  simp

/-- Model necessity and extractor soundness suffice. A positive search alone
says nothing about the presence of an observation. -/
theorem run_empty {m : Mitos.Model} {x : Mitos.Extractor} {candidate : String → Bool}
    (sound : Mitos.SoundWrt m x)
    (necessary : ∀ {s f}, m.Holds s f → candidate s = true)
    {s : String} (h : candidate s = false) : x.run s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro f hf
  have := necessary (sound s f hf)
  simp [h] at this

end Score.Literal
