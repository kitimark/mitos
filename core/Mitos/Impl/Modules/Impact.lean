module

public import Mitos.Impl.Modules.Reach

@[expose] public section

/-! What a file or a repository affects. -/

namespace Mitos.Impl.Modules

open Mitos.LeanProvider (Loc)
open Mitos.Modules (Step Affected sure ofRepos)

/-- `counts` says which steps between two nodes of the answer are supports. -/
def impactBy {α : Type} [DecidableEq α] [Hashable α] (counts : Step α → Bool) (ss : List (Step α))
    (x : α) : List (Affected α) :=
  let near := reach ss x
  let found := setOf (near.map (·.1))
  let ok := setOf ((reach (sure ss) x).map (·.1))
  let own := group (·.user) ss
  near.map fun e =>
    { node := e.1, distance := e.2
      supports := distinct (((own.get e.1).filter fun s =>
        s.file == x || counts s && found.get s.file).map (·.imp))
      status := if ok.get e.1 then .confirmed else .inferred }

def impact : Mitos.Modules.Impacter := fun _ _ _ ss x => impactBy (fun _ => true) ss x

def repositories : Mitos.Modules.RepoImpacter := fun ss x =>
  impactBy (fun s => s.file != s.user) (ofRepos ss) x

end Mitos.Impl.Modules
