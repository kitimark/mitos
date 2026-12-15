module

public import Lean.Data.Json
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

/-!
The entry of a content-addressed cache: a directory named by the SHA-256 of its `inputs.json`,
the text of what built it. The name only finds an entry: `cacheHit` compares the whole inputs, so
neither a collision nor an entry written for other inputs serves a lookup. The cache of built
workers (`Worker`) and the shared build of core (`CoreBuild`) both use it.
-/

@[expose] public section

namespace MitosGate.CacheEntry

open Lean (Json)

/-- The text of a cache entry's `inputs.json`. -/
def entryText (inputs : List (String × String)) : String := (Lean.toJson inputs).compress

/-- The inputs an entry's `inputs.json` holds, when it reads as a list of pairs of strings. -/
def storedInputs (text : String) : Except String (List (String × String)) :=
  Json.parse text >>= Lean.fromJson?

/-- Whether an entry whose `inputs.json` is `stored` holds what `inputs` built. The entry's
name, a SHA-256 of its text, only finds it: the decision compares the whole inputs, so neither a
collision nor an entry written for other inputs serves a lookup. -/
def cacheHit (stored : String) (inputs : List (String × String)) : Bool :=
  match storedInputs stored with
  | .ok xs => xs == inputs
  | .error _ => false

/-- An entry serves a lookup only when its entry reads back as exactly the lookup's inputs. -/
theorem cacheHit_eq_true_iff {stored : String} {inputs : List (String × String)} :
    cacheHit stored inputs = true ↔ storedInputs stored = .ok inputs := by
  unfold cacheHit
  split
  · rename_i xs h
    rw [h, beq_iff_eq]
    exact ⟨fun e => e ▸ rfl, fun e => by cases e; rfl⟩
  · rename_i e h
    rw [h]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

#guard cacheHit (entryText [("a", "x\x00\"\n"), ("b/c.lean", "é")]) [("a", "x\x00\"\n"), ("b/c.lean", "é")]
#guard !cacheHit (entryText [("a", "x")]) [("a", "y")]
#guard !cacheHit (entryText [("a", "x")]) [("a", "x"), ("b", "")]
#guard !cacheHit (entryText [("a", "x"), ("b", "y")]) [("b", "y"), ("a", "x")]
#guard !cacheHit "" [] && !cacheHit "{}" [] && cacheHit "[]" []

end MitosGate.CacheEntry
