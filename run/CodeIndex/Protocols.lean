module

public import CodeIndex.Table

@[expose] public section

/-!
# gRPC, as a protocol

The rows of `grpc.stub-method` and `grpc.stub-service` come from the accepted `GoGrpcStub` plugin, which
proves what a generated file states. The index only names the Go symbols at the two ends.
-/

namespace CodeIndex

open Mitos Mitos.Rules
open Mitos.Run (Placed)

def fieldOf (n : String) (p : Placed) : Option String := (p.obs.field? n).map (·.text)

/-- `/service/Method` -/
def path? (service method : String) : String := "/" ++ service ++ "/" ++ method

def methodOf (operation : String) : String := (operation.splitOn "/").getLastD ""

/-- The Go type that `RegisterXServer` takes is `XServer`. -/
def serverType (register : String) : String := "/" ++ (register.dropPrefix "Register").toString ++ "#"

def stubGaps : List String := ["grpc.stub-gap"]

/-- The operation of the chain, from the row of the generated client method. -/
def operationOf (c : List Placed) : Option String := c.findSome? (fieldOf "operation")

/-- The package part of a symbol, up to the last `/`. -/
def packageOf (symbol : String) : String :=
  "/".intercalate (symbol.splitOn "/").dropLast

/-- `RegisterXServer(s, srv XServer)`: the use of the server type by the function that registers it, in
the file and the package of the client. -/
def serverUse : Step :=
  { types := ["code.ref"], near := sameFile, waived := stubGaps
    join := some fun c => do
      let client ← c.head?.bind (fieldOf "symbol")
      let r ← lastField "register" c
      pure (symbol (packageOf client ++ serverType r))
    ok := fun c p => (lastField "register" c).any fun r => fieldOf "in-name" p == some r }

def grpc : Protocol where
  name := "grpc"
  gapTypes := stubGaps
  out := [
    { types := ["grpc.stub-method"], near := sameFile, gaps := stubGaps, gapNear := sameFile
      gapOk := fun c g => c.getLast?.any (·.site == g.site)
      ok := fun c p => c.getLast?.any (·.site == p.site) },
    { types := ["grpc.stub-service"], near := sameFile, waived := stubGaps
      ok := fun c p => (operationOf c).any fun o =>
        (fieldOf "service" p).any fun s => o == path? s (methodOf o) },
    serverUse]
  server c := do
    let t ← lastField "symbol" c
    let o ← operationOf c
    pure (symbol (t ++ methodOf o ++ "."))
  back := [
    { types := ["code.ref"], join := some fun c => do
        let s ← lastField "implements" c
        let i ← s.splitOn "#" |>.head?
        pure (symbol (i ++ "#"))
      waived := stubGaps, ok := fun _ p => p.role == .generated, roles := some [.generated] },
    { types := ["grpc.stub-service"], near := sameFile, waived := stubGaps
      ok := fun c p => (fieldOf "register" p).any fun r =>
        lastField "in-name" c == some r && (lastField "symbol" c).any (·.endsWith (serverType r)) },
    { types := ["grpc.stub-method"], near := sameFile, gaps := stubGaps, gapNear := sameFile
      ok := fun c p => (c.head?.bind (fieldOf "implements")).any fun i =>
        (lastField "service" c).any fun s =>
          fieldOf "operation" p == some (path? s (((i.splitOn "#").getLastD "").dropSuffix ".").toString) },
    { types := ["code.impl"], near := sameFile, waived := stubGaps
      ok := fun c p => p.role == .generated && c.getLast?.any (·.site == p.site)
      roles := some [.generated] }]
  client := lastSymbol "implements"

def protocols : List Protocol := [grpc]

theorem grpc_ok : grpc.Ok (allGaps protocols) := by
  constructor <;> intro st hst <;>
    simp only [grpc, serverUse, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl <;> simp [StepOk, protocols, allGaps, grpc]
  · rcases hst with rfl | rfl | rfl | rfl <;>
      simp +contextual [StepOk, protocols, allGaps, grpc, Step.takes, Step.gapped]

theorem protocols_ok (is : List Nat) : (table protocols is).Ok :=
  table_ok (by simp [protocols]) (by simpa [protocols] using grpc_ok) is

/-- What the resolver says about an index: each answer is a chain of the observations, each chain is an
answer, and an answer names exactly the tools that its chain rests on. -/
theorem answers_exact (is : List Nat) (S : Scan) (hS : S.WellFormed) (q : Question) :
    ∀ f ∈ Impl.Rules.resolve (table protocols is) S q, ∀ s, f.About S s →
      (∀ a ∈ f.answers, ∃ d ∈ derivations (table protocols is) S.placed q s,
        d.key = a.key ∧ d.value = a.value) ∧
      (∀ d ∈ derivations (table protocols is) S.placed q s, ∃ a ∈ f.answers, a.key = d.key) ∧
      (∀ g, g ∈ f.gaps ↔ g ∈ gapsAt (table protocols is) S q s) :=
  fun f hf s hs =>
    ⟨Proofs.rules_correct .resolve_sound _ S q (protocols_ok is) hS f hf s hs,
     Proofs.rules_correct .resolve_complete _ S q (protocols_ok is) hS f hf s hs,
     Proofs.rules_correct .resolve_gaps_exact _ S q (protocols_ok is) hS f hf s hs⟩

end CodeIndex
