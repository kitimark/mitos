module

public import Mitos.Impl.Modules.Steps

@[expose] public section

/-! What an answer about a context could not see. -/

namespace Mitos.Impl.Modules

open Mitos.LeanProvider (Loc Context Module supported)
open Mitos.Modules (Gap Coverage locOf needs)
open Mitos.Rules (Scan)
open Mitos.Rules.LeanImport (isImport moduleOf fileOf openings libs)

/-- `Mitos.Modules.headerRead`. -/
def headerRead (S : Scan) : Ask Loc Bool :=
  let read := setOf ((S.placed.filter fun p =>
    !p.gap && p.obs.type == "lean.header" && !p.origin.isAI).map fileOf)
  let kept := setOf (S.skipped.filterMap fun k =>
    if k.types.all (·.any needs.contains) then k.path.map (locOf k.repo) else none)
  { get := fun f => read.get f && !kept.get f }

/-- `Mitos.Modules.gapsOf`, with some gaps more than once. -/
def gaps (ks : List Rules.LeanImport.Known) (S : Scan) (files : List Loc) (c : Context) : List Gap :=
  let k := Rules.LeanImport.known c
  let inside := built c
  let read := headerRead S
  (openings c).map .context ++
  (c.files.filter fun f => inside.get f && !read.get f).map .unread ++
  ((S.placed.filter fun p => isImport p && inside.get (fileOf p)).flatMap fun p =>
    ((k.reasons p).filter (· != .toolchain)).map (.unresolved p.id)) ++
  (files.filter fun f => !ks.any (·.builds f)).map .outside ++
  (S.skipped.filter (·.path.isNone)).map (.unlisted ·.repo)

/-- `Mitos.Modules.likely`. -/
def likely (ks : List Rules.LeanImport.Known) (S : Scan) (c : Context) (about : List Loc) : List Nat :=
  let k := Rules.LeanImport.known c
  let ls := libs c
  let about := setOf about
  (S.placed.filter fun p => isImport p && !ks.any (·.builds (fileOf p)) &&
    (moduleOf p).any fun m => supported m && ls.any fun t =>
      t.maps m && k.file (t.file m) && about.get (t.file m)).map (·.id)

def coverage : Mitos.Modules.Coverer := fun cs S files c about =>
  let ks := cs.map Rules.LeanImport.known
  { gaps := distinct (gaps ks S files c), likely := distinct (likely ks S c about) }

end Mitos.Impl.Modules
