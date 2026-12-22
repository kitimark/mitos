module

public import Mitos.Core.Spec
public import Models.GoMod
import Plugins.GoMod

public section

namespace Score.GoMod

open Mitos

def facts (text : String) : List (Fact × Assumption) :=
  (_root_.GoMod.extractor.run text).map (·, .extractor "GoMod")

theorem facts_eq (text : String) :
    facts text = (Models.GoMod.facts text).map (·, .extractor "GoMod") := by
  rw [facts, _root_.GoMod.run_eq]

theorem facts_kind {text : String} {p : Fact × Assumption} (h : p ∈ facts text) :
    p.1.ident.kind = "go-module" ∧ p.1.scope = .runtime := by
  rw [facts_eq] at h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hf
  exact ⟨rfl, rfl⟩

end Score.GoMod
