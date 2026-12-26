module

public import Mitos.Core
public import Plugins.GoGrpcServer.Entries

/-!
# The GoGrpcServer plugin

The model holds the tokens of a file in a list and asks questions about the whole file at each
position. `run` answers the same questions in time that grows with the size of the file:

1. `Shared.Go.readTokens` is the model's lexer with loops that need no stack. It remembers how far a
   quote is known to stay open, so an open quote is never scanned for its end twice.
2. `Base` holds, for each position, where its block and its argument end and whether a bracket is
   open there. Each comes from one pass (`Shared.Go.brackets`, `outGo`).
3. `Scopes` holds what the model finds with `someFrom` over the positions before one: the groups,
   the receivers and the interfaces around it (`groupGo`, `maxGo`), and where the function around it
   ends (`stopGo`).
4. `Names` holds the names of which some use in the file rules out an import, a function or a type
   of the package (`badGo`).
5. `Flow` follows each name through the file: `slotGo` keeps the settings of a variable that still
   hold, `goodGo` and `fwdGo` the parameters that a `RegisterService` method passes on.

Each of steps 2 to 5 has its module in `GoGrpcServer/`: `Base.lean`, `Scopes.lean`, `Names.lean`, and
`Settings.lean` with `Forwards.lean`. `Tokens.lean` has the tests of one token that they share, and
`Entries.lean` the step below.

`Flow.entries` then answers at each position with a few reads. `entries_model` says that the entries
are the model's, in the same order.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer

/-! ## Order -/

theorem before_same {ts : List Token} {i : Nat} {a b : Entry} (ha : textAt ts i = some a.site)
    (hb : textAt ts i = some b.site) (ht : a.typeName ≠ b.typeName) :
    Mitos.Before types (observationF a) (observationF b) := by
  intro p hp q hq
  rw [observationF_eq, site_observation] at hp hq
  cases hp; cases hq
  rw [ha] at hb
  refine ⟨by rw [Option.some.inj hb]; exact Nat.le_refl _, fun h => ?_⟩
  rw [observationF_eq, observationF_eq, observation_type, observation_type] at h
  exact absurd h ht

theorem before_later {s : List Char} {i j : Nat} (hij : i < j) {a b : Entry}
    (ha : textAt (tokens s) i = some a.site) (hb : textAt (tokens s) j = some b.site) :
    Mitos.Before types (observationF a) (observationF b) := by
  refine Mitos.Before.of_lt fun p hp q hq => ?_
  rw [observationF_eq, site_observation] at hp hq
  cases hp; cases hq
  obtain ⟨t, ht, ht'⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨u, hu, hu'⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  have := List.pairwise_iff_getElem.1 (tokens_sorted s) i j li lj hij
  rw [← ht', ← hu']
  exact this

theorem registration_type {ts : List Token} {i : Nat} {e : Entry}
    (h : registrationAt ts i = some e) :
    e.typeName = "grpc.registration" ∨ e.typeName = "grpc.registration-gap" := by
  obtain ⟨_, -, rfl | ⟨_, rfl, -⟩⟩ := registrationAt_parts h
  · exact .inr rfl
  · exact .inl rfl

theorem handler_type {ts : List Token} {i : Nat} {e : Entry} (h : handlerAt ts i = some e) :
    e.typeName = "grpc.handler" ∨ e.typeName = "grpc.handler-gap" := by
  obtain ⟨_, -, rfl | ⟨_, _, _, -, -, rfl, -⟩⟩ := handlerAt_parts h
  · exact .inr rfl
  · exact .inl rfl

theorem method_type {ts : List Token} {i : Nat} {e : Entry} (h : methodAt ts i = some e) :
    e.typeName = "go.method" := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := methodAt_parts h
  rfl

theorem entriesAt_order (ts : List Token) (i : Nat) :
    (entriesAt ts i).Pairwise fun a b => a.typeName ≠ b.typeName := by
  unfold entriesAt
  simp only [List.pairwise_append, List.mem_append, Option.mem_toList]
  have one : ∀ o : Option Entry, o.toList.Pairwise fun a b => a.typeName ≠ b.typeName := by
    intro o; cases o <;> simp
  refine ⟨⟨one _, one _, fun a ha b hb => ?_⟩, one _, fun a ha b hb => ?_⟩
  · rcases registration_type ha with e | e <;> rcases handler_type hb with f | f <;>
      rw [e, f] <;> decide
  · rw [method_type hb]
    rcases ha with ha | ha
    · rcases registration_type ha with e | e <;> rw [e] <;> decide
    · rcases handler_type ha with e | e <;> rw [e] <;> decide

theorem run_order (s : String) : (run s).Pairwise (Mitos.Before model.types) := by
  unfold run
  rw [entries_model, List.pairwise_map, List.pairwise_flatMap]
  constructor
  · intro i _
    exact (entriesAt_order _ i).imp_of_mem fun ha hb hab =>
      before_same (entriesAt_site ha) (entriesAt_site hb) hab
  · exact List.pairwise_lt_range.imp fun hij a ha b hb =>
      before_later hij (entriesAt_site ha) (entriesAt_site hb)

public section

def extractor : Mitos.Extractor where
  run := run

theorem anchored : Mitos.Anchored Models.GoGrpcServer.model extractor := by
  refine fun s => ⟨fun o ho => ?_, run_order s⟩
  obtain ⟨e, he, rfl⟩ := mem_run.1 ho
  exact ⟨conforms e, states_read he⟩

theorem sound : Mitos.SoundWrt Models.GoGrpcServer.model extractor :=
  fun _ _ h => mem_run.1 h

theorem complete : Mitos.CompleteWrt Models.GoGrpcServer.model extractor :=
  fun _ _ h => mem_run.2 h

end

end GoGrpcServer
