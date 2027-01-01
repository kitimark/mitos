module

public import Cli.Names
public import Mitos.Programs
public import Mitos.Answer
meta import Cli.Found.Basic
meta import Std.Data.HashSet

public section

/-!
# What a question leaves out, because it is in another program

A reader says which packages no program has together (`program` in `readers/README.md`), and which files run alone (`alone`). A walk from a name leaves out what no program has together with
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

/-- The file of this name, if it is one of those that run alone. A name that more than one file can have says nothing. -/
def aloneIn (fs : List Found) (n : Name) : Option String :=
  fs.findSome? fun f => match f.homesOf n with
    | [h] => if f.alone.any (·.files.contains h) then some h else none
    | _ => none

/-- Whether the two are in two files that run alone. -/
def twoAlone (fs : List Found) (a b : Name) : Bool := match aloneIn fs a, aloneIn fs b with
  | some f, some g => f != g
  | _, _ => false

/-- The relations that stay in a program. If a person or an extension has links of one, nothing is known. -/
def Wired.staying (w : Wired) : List String := match w.programs.map (·.rels) ++ (w.read.flatMap (·.alone)).map (·.rels) with
  | [] => []
  | r :: rs => if r.any w.foreign.contains || rs.any (· != r) then [] else r

/-- Nobody names a point as the program does. -/
def Config.unmarked (c : Config) : Bool := c.wires.all fun w => cutOff own w.source == w.source && cutOff own w.target == w.target

/-- What a question about this name leaves out, or `none` if that is nothing. -/
def Wired.scope (w : Wired) (n : Name) : Option Scope :=
  let out := strangers w.programs n
  if (out.isEmpty && (aloneIn w.read n).isNone) || w.staying.isEmpty || !w.config.unmarked then none else
    let out := Std.HashSet.ofList out
    let cut := fun m => (!out.isEmpty && (packagesOf m).any out.contains) || twoAlone w.read n m
    -- A walk asks for a name once for each link to it.
    let table := Answer.memo cut (w.spots.map (·.2))
    some { rels := w.staying, cut := Answer.fromTable cut table }

def inOwn (p : String) : String := p ++ own

/-- A question with its two ends. The walk begins in the program of the start, and ends there or in any other. -/
structure Asked where
  query : Query
  starts : List State
  goals : List State

/-- What a question from all of these leaves out. The parts of a generic name have the packages and the file of that name. If one of them has not, nothing is left out. -/
def Wired.scopeOf (w : Wired) : List State → Option Scope
  | [] => none
  | s :: ss =>
    let out := strangers w.programs s.name
    if (s :: ss).all fun x => cutOff own x.point == x.point && strangers w.programs x.name == out && aloneIn w.read x.name == aloneIn w.read s.name then w.scope s.name else none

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
