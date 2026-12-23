module

public import Mitos.Core.Spec.Rules

@[expose] public section

/-! The resolver of `Mitos.Core.Spec.Rules`, for any table. It reads the chains, the gaps and the open
items as the spec defines them, and works each of them out once for a subject and a question. An index
that finds the next observation without a pass over all of them is #1312. -/

namespace Mitos.Impl.Rules

open Mitos.Rules
open Run (Placed)

/-- One value, no gap and no open item. -/
def clear (ds : List Rules.Derivation) (gaps : List Gap) (unlinked : List Unlinked) : Bool :=
  gaps.isEmpty && unlinked.isEmpty &&
    match ds with
    | [] => true
    | d :: rest => rest.all (·.value == d.value)

def settled (T : Table) (S : Scan) (s : Placed) (q : Question) : Bool :=
  let ds := Rules.derivations T S.placed q s
  ds.any (fun d => d.chain.all (!·.origin.isAI)) &&
    clear ds (gapsAt T S q s) (unlinkedAt T S.placed q s)

def answerOf (supported : Bool) (d : Rules.Derivation) : Answer :=
  let assumes := d.origins.dedup
  { key := d.key, value := d.value, assumes
    status := if assumes.all (!·.isAI) && supported then .confirmed else .inferred }

def findingOf (T : Table) (S : Scan) (q : Question) (s : Placed) : Finding :=
  let ds := Rules.derivations T S.placed q s
  let gaps := gapsAt T S q s
  let unlinked := unlinkedAt T S.placed q s
  let supported := clear ds gaps unlinked && (T.restsOn q).all (settled T S s)
  { subject := s.id, answers := ds.map (answerOf supported)
    stops := (stopsAt T S.placed q s).dedup, gaps := gaps.dedup, unlinked := unlinked.dedup }

def resolve : Rules.Resolver := fun T S q => (S.placed.filter (T.asks q)).map (findingOf T S q)

def edges (T : Table) (S : Scan) : List Rules.Edge :=
  (resolve T S .dependency).flatMap fun f => f.answers.filterMap (edgeOf S.placed)

end Mitos.Impl.Rules
