module

public import Mitos.Core.Spec
public import Models.GoMod
import Plugins.GoMod

public section

namespace Score.GoMod

open Mitos

def marks (text : String) : List Run.Mark :=
  (_root_.GoMod.extractor.run text).map (·.mark)

theorem marks_eq (text : String) :
    marks text = (Models.GoMod.observations text).map (·.mark) := by
  rw [marks, _root_.GoMod.run_eq]

/-- Every observation but a `replace` is about a Go module, and a `replace` has no key. -/
theorem observations_kind {text : String} {o : Observation}
    (h : o ∈ Models.GoMod.observations text) :
    (ident? Models.GoMod.types o).map (·.kind) =
        (if o.type = "go.replace" then none else some "go-module") ∧
      (declared? Models.GoMod.types o.type o.names).map (·.1.scope) = some .runtime := by
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
  cases e <;> exact ⟨rfl, rfl⟩

end Score.GoMod
