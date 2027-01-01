module

public import Cli.Repo
public import Cli.Found.Basic
public import Cli.Proofs.Unique
meta import Cli.Found.Basic
meta import Cli.Repo

public section

/-!
# A thousand reasons in a few lines
-/

namespace Cli

/-- Reasons are of one sort if the first word after the place is the same and the last one before a colon, such as `calls … any`, whatever is called. -/
def sortOf (why : String) : String × String :=
  let ws := ((why.splitOn ": ").headD "").splitOn " "
  ((ws.drop 1).headD "", ws.getLastD "")

/-- These reasons by their sort, the biggest first. -/
def bySort (xs : List String) : List (List String) :=
  let own := xs.map fun x => (sortOf x, x)
  ((unique (own.map (·.1))).map fun k => (own.filter (·.1 == k)).map (·.2)).mergeSort fun a b => a.length ≥ b.length

/-- **No reason is lost and none is new.** -/
theorem mem_bySort {xs : List String} {x : String} : (∃ g ∈ bySort xs, x ∈ g) ↔ x ∈ xs := by
  simp only [bySort, List.mem_mergeSort]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hy).1
    exact hz
  · intro h
    have h : (sortOf x, x) ∈ xs.map fun x => (sortOf x, x) := List.mem_map.2 ⟨x, h, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨sortOf x, mem_unique.2 (List.mem_map.2 ⟨_, h, rfl⟩), rfl⟩, List.mem_map.2 ⟨(sortOf x, x), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩⟩

/-- One line for a sort: how many there are, how the first one reads, and up to three places. -/
def sortLine (rs : List String) : String := match rs with
  | [] => ""
  | [r] => r
  | r :: _ =>
    let places := unique (rs.map fun x => (x.splitOn " ").headD "")
    let text := " ".intercalate ((((r.splitOn "\n").headD "").splitOn " ").drop 1)
    s!"{rs.length} like \"{if text.length > 160 then (text.take 160).copy ++ " …" else text}\": {", ".intercalate (places.take 3)}{if places.length > 3 then s!" and {many (places.length - 3) "more place"}" else ""}"

#guard bySort ["a:1 calls x of a value whose type is any", "b:2 imports y, which is not found", "c:3 calls z of a value whose type is any: k"] ==
  [["a:1 calls x of a value whose type is any", "c:3 calls z of a value whose type is any: k"], ["b:2 imports y, which is not found"]]
#guard sortLine ["a:1 calls x", "b:2 calls y", "a:1 calls z"] == "3 like \"calls x\": a:1, b:2"

end Cli
