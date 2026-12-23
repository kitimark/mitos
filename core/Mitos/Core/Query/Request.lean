module

public import Mitos.Core.Role

@[expose] public section

/-!
# What a reader can ask of a saved snapshot

The command line, and later MCP, turn their arguments into a `Request`. A path to a snapshot file is
not part of it: the reader opens the file and gives its identity.
-/

namespace Mitos.Query

inductive Query where
  /-- The call at a zero-based UTF-8 byte offset of a pinned file. With no environment, nothing is
  chosen in its place. -/
  | trace (repo path : String) (byte : Nat) (env : Option String)
  /-- Every declaration in scope, those with no consumer included. -/
  | providers
  /-- The consumers of an exact key. With no kind, each kind that has the key is listed. -/
  | consumers (kind : Option String) (key : String)
  /-- Why one repository depends on another. The pair is directed. -/
  | explain (consumer provider : String)
  /-- The whole dependency view, with the support of each edge. -/
  | graph
  deriving DecidableEq, Repr

structure Request where
  /-- The identity of the snapshot that the reader opened. -/
  snapshot : String
  query    : Query
  /-- The scopes that count: of a trace's evidence, and of the reference in a dependency query. A
  declaration is listed in any scope. -/
  scopes   : List Scope
  deriving DecidableEq, Repr

def allScopes : List Scope := [.runtime, .dev, .test, .build]

/-- A trace counts what production runs. A dependency query counts every scope unless told. -/
def Query.defaultScopes : Query → List Scope
  | .trace .. => [.runtime]
  | _ => allScopes

/-- The largest number that a response may hold. `Request.Ok` checks the offset, and the writer's
bound the rest. Every JSON reader holds the integers up to here exactly
(RFC 8259, section 6). -/
def maxNumber : Nat := 2 ^ 53 - 1

/-- What a reader checks before it looks at the evidence. Scopes stand in one order, so two requests
that mean the same are equal. -/
def Request.Ok (r : Request) : Prop :=
  r.snapshot ≠ "" ∧ r.scopes ≠ [] ∧ r.scopes.Sublist allScopes ∧
    match r.query with
    | .trace repo path byte env =>
      repo ≠ "" ∧ path ≠ "" ∧ byte ≤ maxNumber ∧ env ≠ some "" ∧ r.scopes = [.runtime]
    | .providers | .graph => True
    | .consumers kind key => kind ≠ some "" ∧ key ≠ ""
    | .explain c p => c ≠ "" ∧ p ≠ ""

instance Request.decidableOk : (r : Request) → Decidable r.Ok
  | ⟨_, .trace .., _⟩ | ⟨_, .providers, _⟩ | ⟨_, .consumers .., _⟩ | ⟨_, .explain .., _⟩
  | ⟨_, .graph, _⟩ => by unfold Request.Ok; infer_instance

end Mitos.Query
