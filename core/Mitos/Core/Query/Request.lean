module

public import Mitos.Core.Role

@[expose] public section

/-!
# What a reader can ask of a saved snapshot

The command line, and later MCP, turn their arguments into a `Request`. A path to a snapshot file is
not part of it: the reader opens the file and gives its identity.
-/

namespace Mitos.Query

/-- A file, by the name of its repository and its path there. -/
structure FileRef where
  repo : String
  path : String
  deriving DecidableEq, Repr

/-- What a change is made to. -/
inductive Subject where
  | file (f : FileRef)
  | repository (name : String)
  deriving DecidableEq, Repr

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
  /-- The files, or repositories, that a change can reach by Lean imports. With no context, each build
  context that has the subject answers. -/
  | impact (subject : Subject) (context : Option String)
  /-- The routes of imports from `start` to `finish`: those of at most `steps` steps, or the shortest. -/
  | path (start finish : FileRef) (steps : Option Nat) (context : Option String)
  deriving DecidableEq, Repr

structure Request where
  /-- The identity of the snapshot that the reader opened. -/
  snapshot : String
  query    : Query
  /-- The scopes that count: of a trace's evidence, and of the reference in a dependency query. A
  declaration is listed in any scope. -/
  scopes   : List Scope
  deriving DecidableEq, Repr

/-- The context that an import query names. -/
def Query.context : Query → Option String
  | .impact _ c | .path _ _ _ c => c
  | _ => none

/-- Whether the query is about Lean imports. Such a query has rules, gaps and needed types of its own
(`Mitos.Modules`). -/
def Query.aboutImports : Query → Bool
  | .impact .. | .path .. => true
  | _ => false

def allScopes : List Scope := [.runtime, .dev, .test, .build]

/-- A trace counts what production runs. A dependency query counts every scope unless told. -/
def Query.defaultScopes : Query → List Scope
  | .trace .. => [.runtime]
  | _ => allScopes

/-- The largest number that a response may hold. `Request.Ok` checks the offset, and the writer's
bound the rest. Every JSON reader holds the integers up to here exactly
(RFC 8259, section 6). -/
def maxNumber : Nat := 2 ^ 53 - 1

def FileRef.Ok (f : FileRef) : Prop := f.repo ≠ "" ∧ f.path ≠ ""

def Subject.Ok : Subject → Prop
  | .file f => f.Ok
  | .repository r => r ≠ ""

instance (f : FileRef) : Decidable f.Ok := by unfold FileRef.Ok; infer_instance

instance : (x : Subject) → Decidable x.Ok
  | .file _ | .repository _ => by unfold Subject.Ok; infer_instance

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
    -- An import has no scope that a request could leave out.
    | .impact x c => x.Ok ∧ c ≠ some "" ∧ r.scopes = allScopes
    | .path a b n c => a.Ok ∧ b.Ok ∧ (∀ k ∈ n, k ≤ maxNumber) ∧ c ≠ some "" ∧ r.scopes = allScopes

instance Request.decidableOk : (r : Request) → Decidable r.Ok
  | ⟨_, .trace .., _⟩ | ⟨_, .providers, _⟩ | ⟨_, .consumers .., _⟩ | ⟨_, .explain .., _⟩
  | ⟨_, .graph, _⟩ | ⟨_, .impact .., _⟩ | ⟨_, .path .., _⟩ => by unfold Request.Ok; infer_instance

end Mitos.Query
