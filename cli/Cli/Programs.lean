module

public import Cli.Names
public import Mitos.Programs
meta import Cli.Found.Basic
meta import Std.Data.HashSet

public section

/-!
# What a question leaves out, because it is in another program

A reader says which packages no program has together (`program` in `readers/README.md`). A walk from a name leaves out what no program has together with
that name, until a link leads it to another program. This holds for a `main` and for any other start, and from both ends.
-/

namespace Cli
open Mitos

/-- The packages that a name can be in: what is before a `.` after the last `/`. What is behind an `@` is a place. -/
def packagesOf (n : Name) : List String :=
  let parts := ((n.splitOn "@").headD "").splitOn "/"
  let words := (parts.getLastD "").splitOn "."
  (List.range (words.length - 1)).map fun k => "/".intercalate (parts.dropLast ++ [".".intercalate (words.take (k + 1))])

#guard packagesOf "server/app.box@server/app/box.go:12.Get" == ["server/app"]
#guard packagesOf "gopkg.in/yaml.v3.Node.Decode" == ["gopkg.in/yaml", "gopkg.in/yaml.v3", "gopkg.in/yaml.v3.Node"]
#guard packagesOf "app.main" == ["app"] && packagesOf "main" == []

def Wired.programs (w : Wired) : List Program := w.read.flatMap (·.programs)

/-- The packages that no program has together with this name. -/
def strangers (ps : List Program) (n : Name) : List String :=
  let mine := packagesOf n
  ps.flatMap fun p => (if mine.contains p.name then p.without.toList else []) ++ if mine.any p.without.contains then [p.name] else []

#guard strangers [⟨"p", [], .ofList ["q"]⟩] "p.main" == ["q"] && strangers [⟨"p", [], .ofList ["q"]⟩] "q.T.Run" == ["p"]
#guard strangers [⟨"p", [], .ofList ["q"]⟩] "lib.Go" == []

/-- The relations that stay in a program. If a person or an extension has links of one, nothing is known. -/
def Wired.staying (w : Wired) : List String := match w.programs with
  | [] => []
  | p :: ps => if p.rels.any w.foreign.contains || ps.any (·.rels != p.rels) then [] else p.rels

/-- Nobody names a point as the program does. -/
def Config.unmarked (c : Config) : Bool := c.wires.all fun w => cutOff own w.source == w.source && cutOff own w.target == w.target

/-- What a question about this name leaves out, or `none` if that is nothing. -/
def Wired.scope (w : Wired) (n : Name) : Option Scope :=
  let out := strangers w.programs n
  if out.isEmpty || w.staying.isEmpty || !w.config.unmarked then none else
    let out := Std.HashSet.ofList out
    some { rels := w.staying, cut := fun m => (packagesOf m).any out.contains }

def inOwn (p : String) : String := p ++ own

/-- A question with its two ends. The walk begins in the program of the start, and ends there or in any other. -/
structure Asked where
  query : Query
  starts : List State
  goals : List State

/-- What a question from all of these leaves out. The parts of a generic name have the packages of that name. If one of them has not, nothing is left out. -/
def Wired.scopeOf (w : Wired) : List State → Option Scope
  | [] => none
  | s :: ss =>
    let out := strangers w.programs s.name
    if (s :: ss).all fun x => cutOff own x.point == x.point && strangers w.programs x.name == out then w.scope s.name else none

/-- The question from the things `A` to the things `B`. A name with a `*` can also mean names that nobody listed, so then nothing is left out. -/
def Wired.asks (w : Wired) (A B : List State) (back : Bool) (many : Bool := false) : Asked :=
  let q := w.query back
  let (A', B') := (w.config.begin A, w.config.begin B)
  match if many then none else w.scopeOf A with
  | none => ⟨q, A', B'⟩
  | some c =>
    let q := q.inside inOwn c
    ⟨q, (A'.map (·.tagged inOwn)).filter (!q.skip ·), (B' ++ B'.map (·.tagged inOwn)).filter (!q.skip ·)⟩

end Cli
