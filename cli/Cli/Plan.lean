module

public import Cli.Reply
public import Cli.Strict

public section

/-!
# Which check stands in for another one, and the order in which to run them
-/

namespace Cli

/-- Whether a pass of `m` also is one of `n`: it builds at least the same, also links the same programs, reads at least the same changed files, such as a
lakefile, is at least as strict, and runs on each pull request that runs `n`. -/
def Need.covers (m n : Need) : Bool :=
  (m.pr || !n.pr) && n.roots.all m.roots.contains && n.direct.all m.direct.contains && n.makes.all m.makes.contains && (strictOf m.run).covers (strictOf n.run)

/-- Each check, or the one that already does all of it. A nightly check does not stand in for one of a pull request. -/
def covered (needs : List Need) : List (Need × Option Need) :=
  needs.zipIdx.map fun (n, i) => (n, if !onlyBuilds n.run || n.roots.isEmpty then none else
    (needs.zipIdx.find? fun (m, j) => i != j && m.covers n &&
      -- Of two that say the same, the first one stays.
      (j < i || !onlyBuilds m.run || !n.covers m)).map (·.1))

/-- The checks in the order in which to run them. -/
structure Plan where
  /-- No pull request runs these, so nobody else finds a break. -/
  late : List Need
  builds : List Need
  /-- They compile no change themselves, and no file that uses one or may. -/
  last : List Need
  reads : List Need
  /-- Another one does all of it. -/
  less : List Need

def Plan.all (p : Plan) : List Need := p.late ++ p.builds ++ p.last ++ p.reads

def Reply.plan (r : Reply) : Plan :=
  let (less, needs) := (covered r.needs).partition (·.2.isSome)
  let needs := needs.map (·.1)
  let (builds, reads) := (needs.filter (·.pr)).partition fun n => n.own || !n.compiles.isEmpty
  let (last, builds) := builds.partition fun n => r.uses.2.2.isNone && !n.own && n.direct.isEmpty && n.using_.isEmpty && n.unsure.isEmpty
  { late := needs.filter (!·.pr), builds, last, reads, less := less.map (·.1) }

end Cli
