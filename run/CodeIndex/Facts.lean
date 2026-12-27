module

public import Mitos.Core.Snapshot.Scan
public import CodeIndex.Protocols

@[expose] public section

/-!
# The facts of an index, as observations

`scipfacts` (Go) and `ileanfacts.py` (Lean) write the same lines, separated by tabs:

    tool <name and version>                             the source of the lines that follow
    sym  <symbol>                                       numbered from 0 in the order of the file
    def  <path> <byte> <length> <line> <symbol>
    ref  <path> <byte> <length> <line> <symbol> <symbol of the declaration around it, or -1>
    impl <path> <byte> <length> <line> <symbol> <symbol that it implements>
    skip <path>                                         a file that the indexer did not read

The text of a `symbol` field is the indexer's word. It is not the text at the span, which holds only the
symbol's last name, so these observations did not pass admission and their origin says which tool to
trust.
-/

namespace CodeIndex

open Mitos Mitos.Rules
open Mitos.Run (Placed)

inductive Fact where
  | defn (path : String) (site : Span) (line sym : Nat)
  | ref (path : String) (site : Span) (line sym : Nat) (within : Option Nat)
  | impl (path : String) (site : Span) (line sym of : Nat)
  | skip (path : String)

structure Facts where
  tool  : String := "?"
  syms  : Array String := #[]
  /-- Each fact with the tool that says so. -/
  facts : Array (String × Fact) := #[]

def Facts.line (f : Facts) (s : String) : Except String Facts :=
  let nat (t : String) : Except String Nat := (t.toNat?).elim (.error s!"no number: {s}") .ok
  let known (t : String) : Except String Nat := do
    let n ← nat t
    if n < f.syms.size then pure n else .error s!"no such symbol: {s}"
  match s.splitOn "\t" with
  | ["tool", t] => pure { f with tool := t }
  | ["sym", t] => pure { f with syms := f.syms.push t }
  | ["def", p, b, n, l, y] => do
    let x := Fact.defn p ⟨← nat b, ← nat n⟩ (← nat l) (← known y)
    pure { f with facts := f.facts.push (f.tool, x) }
  | ["ref", p, b, n, l, y, w] => do
    let w ← if w == "-1" then pure none else some <$> known w
    let x := Fact.ref p ⟨← nat b, ← nat n⟩ (← nat l) (← known y) w
    pure { f with facts := f.facts.push (f.tool, x) }
  | ["impl", p, b, n, l, y, i] => do
    let x := Fact.impl p ⟨← nat b, ← nat n⟩ (← nat l) (← known y) (← known i)
    pure { f with facts := f.facts.push (f.tool, x) }
  | ["skip", p] => pure { f with facts := f.facts.push (f.tool, .skip p) }
  | _ => .error s!"no fact: {s}"

/-- What follows the package: `Service#GenerateManifest`, `RegisterHealthServer`. -/
def shortName (symbol : String) : String :=
  let s := if symbol.startsWith "scip-go " || symbol.startsWith "go/types " then (symbol.splitOn "/").getLastD symbol else symbol
  ((s.dropSuffix ".").toString.dropSuffix "()").toString

/-- The name that the source spells at the site. -/
def spelled (symbol : String) : String :=
  let s := ((shortName symbol).dropSuffix "#").toString
  (s.splitOn "#").flatMap (·.splitOn ".") |>.getLastD s

/-- The role of a path that Mitos did not read. A file that Mitos read has the role of the snapshot. -/
def roleOf (path : String) : Role :=
  let parts := path.splitOn "/"
  if path.endsWith ".pb.go" || path.endsWith ".pb.gw.go" then .generated
  else if path.endsWith "_test.go" || parts.any ["test", "testdata", "mocks"].contains then .test
  else .source

def Fact.placed (repo rev : String) (f : Facts) (tool : String) : Fact → Option Placed
  | .defn path site _ y => some (mk path site "code.def" (sym y) [⟨"symbol", site, sym y⟩])
  | .ref path site _ y w =>
    let within := match w with
      | some i => [⟨"in", site, sym i⟩, ⟨"in-name", site, shortName (sym i)⟩]
      | none => []
    some (mk path site "code.ref" (sym y) (⟨"symbol", site, sym y⟩ :: within))
  | .impl path site _ y i =>
    some (mk path site "code.impl" (sym i) [⟨"symbol", site, sym y⟩, ⟨"implements", site, sym i⟩])
  | .skip _ => none
where
  sym (i : Nat) : String := f.syms[i]?.getD ""
  mk (path : String) (site : Span) (type key : String) (fields : List Field) : Placed :=
    { id := 0, repo, rev, path, origin := .extractor tool, role := roleOf path, scope := .runtime
      gap := false, ident := some (symbol key), site, obs := ⟨type, fields⟩ }

def Facts.placed (repo rev : String) (f : Facts) : List Placed :=
  f.facts.toList.filterMap fun x => x.2.placed repo rev f x.1

/-- A file that the indexer did not read can hold any use, definition or implementation. -/
def Facts.skipped (repo : String) (f : Facts) : List Skip :=
  f.facts.toList.filterMap fun
    | (_, .skip p) => some ⟨repo, some p, some ["code.def", "code.ref", "code.impl"], some (roleOf p)⟩
    | _ => none

/-- The scan for a question about the name `n` of Go code. To define, implement or use a Go method, a file
must spell its name, so a file that does not cannot change the answer. This is a claim about Go that no
theorem here states, and it does not hold of Lean. -/
def Scan.about (S : Scan) (spelling : List String) : Scan :=
  { S with skipped := S.skipped.filter fun k => k.path.all spelling.contains }

def renumber (ps : List Placed) : List Placed := ps.mapIdx fun i p => { p with id := i }

/-- What Mitos admitted, next to what the indexes say. -/
def join (snapshot : Scan) (indexes : List Scan) : Scan where
  placed := renumber (snapshot.placed ++ indexes.flatMap (·.placed))
  skipped := snapshot.skipped ++ indexes.flatMap (·.skipped)
  incomplete := snapshot.incomplete

theorem join_wellFormed (s : Scan) (is : List Scan) : (join s is).WellFormed := by
  have h (ps : List Placed) : (renumber ps).map (·.id) = List.range ps.length := by
    apply List.ext_getElem <;> simp [renumber]
  simp only [Scan.WellFormed, join, h, List.nodup_range]

end CodeIndex
