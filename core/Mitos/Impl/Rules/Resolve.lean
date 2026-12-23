module

public import Mitos.Impl.Rules.Index

@[expose] public section

/-! The resolver of `Mitos.Core.Spec.Rules`, for any table. What depends on the scan alone is worked out
once, in `Known`, and what depends on the question alone once for a question, in `Asked`. -/

namespace Mitos.Impl.Rules

open Mitos.Rules
open Run (Placed)

structure Known where
  ix   : Index
  /-- Without the observations of an AI, for the ways that close a debt. -/
  noAI : Index
  gaps : List Held

def known (S : Scan) : Known :=
  let ix := index S.placed
  { ix, gaps := held S
    noAI := if S.placed.any (·.origin.isAI) then index (S.placed.filter (!·.origin.isAI)) else ix }

/-- What the table says about one question, and the gaps that could matter to it, each once. -/
structure Asked where
  question : Question
  asks  : Placed → Bool
  rules : List Rule
  debts : List Debt
  paths : List (List Rules.Step)
  gaps  : List Held

def asked (T : Table) (k : Known) (q : Question) : Asked :=
  let paths := T.paths q
  { question := q, asks := T.asks q, rules := T.rules q, debts := T.debts q, paths
    gaps := (k.gaps.filter fun h =>
      names q h.1 || paths.any fun steps => steps.tail.any (could · h)).pwFilter (·.1 ≠ ·.1) }

def Asked.derivations (a : Asked) (k : Known) (s : Placed) : List Rules.Derivation :=
  if a.asks s then a.rules.flatMap fun r => (k.ix.chainsAt r.steps s).map (⟨r, ·⟩) else []

def Asked.stops (a : Asked) (k : Known) (s : Placed) : List Stop :=
  if a.asks s then
    a.rules.flatMap fun r => (k.ix.stuckAt r.steps s).map fun x => ⟨r.name, r.param, ids x.1, x.2⟩
  else []

/-- Each gap once. -/
def Asked.gapsAt (a : Asked) (k : Known) (s : Placed) : List Gap :=
  if a.asks s then
    (a.gaps.filter fun h => names a.question h.1 || a.paths.any (k.ix.reachesAt h · s)).map (·.1)
  else []

def unlinkedBy (k : Known) (d : Debt) (s : Placed) : List Unlinked :=
  ((k.ix.chainsAt d.upto s).filter fun c => d.ways.all fun w => (k.noAI.extend w c).isEmpty).map
    fun c => ⟨ids c, (d.ways.flatMap fun w => (k.noAI.stuck w c).flatMap (·.2)).dedup⟩

def Asked.unlinked (a : Asked) (k : Known) (s : Placed) : List Unlinked :=
  if a.asks s then a.debts.flatMap (unlinkedBy k · s) else []

/-- One value, no gap and no open item. -/
def clear (ds : List Rules.Derivation) (gaps : List Gap) (unlinked : List Unlinked) : Bool :=
  gaps.isEmpty && unlinked.isEmpty &&
    match ds with
    | [] => true
    | d :: rest => rest.all (·.value == d.value)

def settled (k : Known) (s : Placed) (a : Asked) : Bool :=
  let ds := a.derivations k s
  ds.any (fun d => d.chain.all (!·.origin.isAI)) && clear ds (a.gapsAt k s) (a.unlinked k s)

def answerOf (supported : Bool) (d : Rules.Derivation) : Answer :=
  let assumes := d.origins.dedup
  { key := d.key, value := d.value, assumes
    status := if assumes.all (!·.isAI) && supported then .confirmed else .inferred }

def findingOf (k : Known) (a : Asked) (rests : List Asked) (s : Placed) : Finding :=
  let ds := a.derivations k s
  let gaps := a.gapsAt k s
  let unlinked := a.unlinked k s
  let supported := clear ds gaps unlinked && rests.all (settled k s)
  { subject := s.id, answers := ds.map (answerOf supported)
    stops := (a.stops k s).dedup, gaps, unlinked := unlinked.dedup }

def resolve : Rules.Resolver := fun T S q =>
  let k := known S
  let a := asked T k q
  let rests := (T.restsOn q).map (asked T k)
  (S.placed.filter a.asks).map (findingOf k a rests)

/-- `edgeOf`, with its observations looked up by id. -/
def edgeBy (byId : Std.HashMap Nat (List Placed)) (a : Answer) : Option Rules.Edge := do
  let c ← a.key.support.mapM fun i => (byId.getD i []).head?
  let s ← c.head?
  let p ← c.getLast?
  let i ← s.ident
  pure { requiringRepo := s.repo, providingRepo := p.repo, ident := i, scope := s.scope
         key := a.key, assumes := a.assumes, status := a.status
         through := c.tail.dropLast.map (·.repo) }

/-- The edges of findings that are already worked out. -/
def edgesOf (S : Scan) (fs : List Finding) : List Rules.Edge :=
  let byId := bucket (some ·.id) S.placed
  fs.flatMap fun f => f.answers.filterMap (edgeBy byId)

def edges (T : Table) (S : Scan) : List Rules.Edge := edgesOf S (resolve T S .dependency)

end Mitos.Impl.Rules
