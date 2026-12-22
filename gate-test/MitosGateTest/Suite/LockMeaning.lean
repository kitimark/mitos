module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
What moves a line of `statements.lock`. Each case edits a fresh isolated copy of the core
(`Workspace.withIsolatedCore`), rebuilds `Mitos.Core.Spec` there, runs `mitos-gate lock` and
`lock --text` in the copy, and compares the result with the copy's lock before the edit. Hygiene,
binder names and universe names move no canonical line; a change of meaning moves exactly the
line of the declaration it changes; a hidden axiom or a hand-written lemma with a generated-looking
name gets a line; a reached unlisted partial definition is refused. The repository's own `core/`
and `statements.lock` are never written.
-/

namespace MitosGateTest.Suite.LockMeaning

open System (FilePath)
open Workspace (IsolatedCore withIsolatedCore)

/-- The position of the first `pat` in `s`, counted in characters. -/
def indexOf? (s pat : String) : Option Nat :=
  match s.splitOn pat with
  | first :: _ :: _ => some first.length
  | _ => none

def takeChars (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

def dropChars (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

def occurrences (s pat : String) : Nat := (s.splitOn pat).length - 1

/-- `text` with its first `old` replaced by `new`, or `missing` when `text` has no `old`. -/
def replaceFirst (missing text old new : String) : Except String String :=
  match indexOf? text old with
  | none => .error missing
  | some i => .ok (takeChars text i ++ new ++ dropChars text (i + old.length))

/-- Rewrite the copy's file `rel` with `f`, and fail with `f`'s error. -/
def edit (c : IsolatedCore) (rel : String) (f : String → Except String String) : IO Unit := do
  let p := c.dir / rel
  match f (← IO.FS.readFile p) with
  | .ok text => IO.FS.writeFile p text
  | .error e => throw <| IO.userError s!"{rel}: {e}"

def graph : String := "core/Mitos/Core/Graph.lean"
def linesFile : String := "core/Mitos/Core/Lines.lean"
def adequacy : String := "core/Mitos/Core/Spec/Adequacy.lean"
def derivations : String := "core/Mitos/Core/Spec/Derivations.lean"
def chains : String := "core/Mitos/Core/Spec/Chains.lean"

/-- `mitos-gate lock` in the copy, and the canonical lock it wrote. -/
def writeLock (c : IsolatedCore) (lp : String) : IO String := do
  let out ← c.runGate lp #["lock"]
  unless out.exitCode == 0 do
    throw <| IO.userError s!"writing the canonical lock failed (exit {out.exitCode}): {out.stdout}{out.stderr}"
  IO.FS.readFile (c.dir / "statements.lock")

/-- The canonical lock and, from `lock --text` run beside it, the pre-canonical lines. -/
def lockAndText (c : IsolatedCore) (lp : String) : IO (String × String) := do
  let text ← IO.asTask (c.runGate lp #["lock", "--text"]) .dedicated
  let canon ← try writeLock c lp catch e => do
    discard <| IO.wait text
    throw e
  let t ← IO.ofExcept (← IO.wait text)
  unless t.exitCode == 0 do
    throw <| IO.userError s!"writing the pre-canonical lines failed (exit {t.exitCode}): {t.stderr}"
  return (canon, t.stdout)

/-- Rebuild the spec in the copy and return its `LEAN_PATH`. -/
def rebuild (c : IsolatedCore) : IO String := do
  c.buildSpec
  c.leanPath

def sortedUnique (xs : List String) : List String :=
  (xs.mergeSort fun a b => decide (a ≤ b)).eraseDups

/-- The lines of a lock that are neither empty nor comments. -/
def entryLines (lock : String) : List String :=
  (lock.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#"

/-- The kind and name of every line that one of two locks has and the other lacks, counted with
multiplicity, sorted, each once. -/
def changedIds (a b : String) : List String :=
  let x := entryLines a
  let y := entryLines b
  let minus (p q : List String) := q.foldl List.erase p
  sortedUnique <| (minus x y ++ minus y x).map fun l =>
    let fields := (l.splitToList fun ch => ch == ' ' || ch == '\t').filter (!·.isEmpty)
    s!"{fields.headD ""} {(fields.drop 1).headD ""}"

def render (ids : List String) : String := if ids.isEmpty then "none" else "; ".intercalate ids

/-- The copy's lock and pre-canonical lines before any edit. -/
structure Base where
  canon : String
  text : String

/-- Run one case on a fresh copy and record it: `body` returns why the case fails, or `none`. -/
def lockCase (root : FilePath) (name : String) (body : IsolatedCore → IO (Option String)) :
    CheckM Unit := do
  let why ← try withIsolatedCore root body catch e => pure (some s!"{e}")
  expect name why.isNone (why.getD "")

def macroRules : String :=
  "section
open Lean
macro_rules | `(term| hygShift1) => throw (.error Syntax.missing \"shift\")
macro_rules | `(term| hygShift2) => throw (.error Syntax.missing \"shift\")
macro_rules | `(term| hygShift3) => throw (.error Syntax.missing \"shift\")
macro_rules | `(term| hygShift4) => throw (.error Syntax.missing \"shift\")
macro_rules | `(term| hygShift5) => throw (.error Syntax.missing \"shift\")
end

namespace Mitos
"

def injOnBinders : String :=
  "theorem WellFormed.injOn {fs : List Located} (wf : WellFormed fs) :\n" ++
  "    Set.InjOn Located.id {a | a ∈ fs} :=\n"

def injOnRenamed : String :=
  "theorem WellFormed.injOn {facts : List Located} (wf : WellFormed facts) :\n" ++
  "    Set.InjOn Located.id {factA | factA ∈ facts} :=\n"

def trustingAiProof : String :=
  "theorem trusting_ai_not_honest :
    ¬ StatusHonest (fun _ => ⟨[{ goodEdge with assumes := [.extractor \"npm\", .ai \"investigator\"] }], []⟩) := by
  intro h
  have := h [req, provAI] wfAI
  revert this
  decide
"

def trustingAiSorry : String :=
  "theorem trusting_ai_not_honest :
    ¬ StatusHonest (fun _ => ⟨[{ goodEdge with assumes := [.extractor \"npm\", .ai \"investigator\"] }], []⟩) := by
  sorry
"

def aiBindingStatement : String :=
  "theorem status_honest_ai_binding_inferred {R : Resolver} (hs : Sound R)
    (ha : AssumptionsExact R) (hh : StatusHonest R) :
    ∀ e ∈ (R chainAI).edges, e.status = .inferred := by
"

/-- `status_honest_ai_binding_inferred`'s proof replaced by `sorry`, up to the next
`def bindStaging`. -/
def sorryAiBinding (source : String) : Except String String := do
  unless occurrences source aiBindingStatement == 1 do
    throw "expected one status_honest_ai_binding_inferred statement"
  let some start := indexOf? source aiBindingStatement | throw "missing statement"
  let proofStart := start + aiBindingStatement.length
  let some gap := indexOf? (dropChars source proofStart) "\ndef bindStaging "
    | throw "missing bindStaging after status_honest_ai_binding_inferred"
  return takeChars source proofStart ++ "  sorry\n" ++ dropChars source (proofStart + gap)

def linesGoAnchorSorry : String :=
  "theorem lines.go_anchor (s : List Char) (o : Utf8ByteCount) (reversedLine : List Char) :
    ∀ p ∈ lines.go s o reversedLine, ∃ pre post,
      reversedLine.reverse ++ s = pre ++ p.2 ++ post ∧ p.1 = o + String.utf8Len pre := by
  sorry

theorem mem_lines {s : List Char} {o : Nat} {l : List Char} (h : (o, l) ∈ lines s) :
    Span.text ⟨o, String.utf8Len l⟩ s = some l := by
  sorry
"

/-- The `lines.go` arm that adds a line, with the two proofs about it, up to `end Mitos`, replaced
by `sorry`. -/
def linesGoBody (text : String) : Except String String := do
  let text ← replaceFirst "missing lines.go arm" text
    "  | [], o, reversedLine => [(o, reversedLine.reverse)]\n"
    "  | [], o, reversedLine => [(o, reversedLine.reverse), (o, [])]\n"
  let some start := indexOf? text "theorem lines.go_anchor" | throw "missing lines.go_anchor"
  let some stop := indexOf? text "\nend Mitos\n" | throw "missing end Mitos"
  return takeChars text start ++ linesGoAnchorSorry ++ dropChars text stop

def injOnStatement : String :=
  "    Set.InjOn Located.id {a | a ∈ fs} :=\n"

/-- A new statement of `WellFormed.injOn` that is definitionally equal to the old one, so every use
of the theorem anywhere in the core still type-checks unchanged: the list is `fs` taken through a
subtype whose property is an equality, and the projection of the anonymous constructor reduces to
`fs`. Its expression differs, so its lock line must move. -/
def injOnEq : String :=
  "    Set.InjOn Located.id {a | a ∈ (⟨fs, rfl⟩ : {l : List Located // l = fs}).val} :=\n"

/-- `injOnEq` with the sides of its equality swapped. -/
def injOnSwapped : String :=
  "    Set.InjOn Located.id {a | a ∈ (⟨fs, rfl⟩ : {l : List Located // fs = l}).val} :=\n"

def ns : String := "namespace Mitos\n"

def afterNamespace (extra : String) (text : String) : Except String String :=
  replaceFirst "missing Graph namespace anchor" text ns (ns ++ extra)

/-- The files the cases edit in their copies. The suite must leave the repository's own unchanged. -/
def liveFiles : List String := [graph, linesFile, adequacy, derivations, chains, "statements.lock"]

def snapshot (root : FilePath) : IO (List (Array UInt8)) :=
  liveFiles.mapM fun (rel : String) => return (← IO.FS.readBinFile (root / rel)).data

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let before ← snapshot root
  let base : Except String (Base × List String) ← try
      .ok <$> withIsolatedCore root fun c => do
        let lp ← rebuild c
        let (canon, text) ← lockAndText c lp
        let live := (c.root / "core" / ".lake" / "build" / "lib" / "lean").toString
        let others := (System.SearchPath.parse lp).map (·.toString) |>.filter (· != c.ownBuild)
        let accepted := [s!"{live}:{lp}", ":".intercalate others].filter fun bad =>
          (c.checkLeanPath bad).toBool
        return ({ canon, text }, accepted)
    catch e => pure (.error s!"{e}")
  match base with
  | .error e => expect "an isolated copy of the core builds and locks with its own core build" false e
  | .ok (base, accepted) =>
    expect "an isolated copy of the core builds and locks with its own core build" true
    expect "a LEAN_PATH that names the repository's core build, or not the copy's, is refused for the copy"
      accepted.isEmpty s!"accepted: {accepted}"

    lockCase root "five throwing macro_rules move no canonical line" fun c => do
      edit c graph (replaceFirst "missing namespace anchor" · ns macroRules)
      let (canon, text) ← lockAndText c (← rebuild c)
      let canonN := (changedIds base.canon canon).length
      let textN := (changedIds base.text text).length
      if canonN == 0 && textN > 0 then return none
      return some s!"canonical {canonN}, pre-canonical {textN}: {render (changedIds base.canon canon)}"

    lockCase root "a renamed binder keeps the canonical lock" fun c => do
      edit c graph (replaceFirst "missing binder line" · injOnBinders injOnRenamed)
      let (canon, text) ← lockAndText c (← rebuild c)
      let moved := changedIds base.text text
      if canon == base.canon && moved.contains "theorem Mitos.WellFormed.injOn" then return none
      return some s!"canonical: {render (changedIds base.canon canon)}; pre-canonical: {render moved}"

    lockCase root "a renamed universe parameter keeps the canonical lock" fun c => do
      edit c graph (afterNamespace "\ndef canonProbe.{u} : Type u := Sort u\n")
      let (canonU, textU) ← lockAndText c (← rebuild c)
      edit c graph (replaceFirst "missing canonProbe" · "def canonProbe.{u} : Type u := Sort u"
        "def canonProbe.{v} : Type v := Sort v")
      let (canonV, textV) ← lockAndText c (← rebuild c)
      if canonU == canonV && textU != textV then return none
      return some s!"canonical: {render (changedIds canonU canonV)}; pre-canonical unchanged: {textU == textV}"

    lockCase root "an isAI match arm change moves only Mitos.Assumption.isAI" fun c => do
      edit c graph (replaceFirst "missing isAI arm" · "  | .ai _ => true\n" "  | .ai _ => false\n")
      edit c adequacy (replaceFirst "missing trusting_ai_not_honest proof" · trustingAiProof trustingAiSorry)
      edit c chains sorryAiBinding
      let got := changedIds base.canon (← writeLock c (← rebuild c))
      if got == ["def Mitos.Assumption.isAI"] then return none
      return some (render got)

    lockCase root "a lines.go body change moves def Mitos.lines.go" fun c => do
      edit c linesFile linesGoBody
      let got := changedIds base.canon (← writeLock c (← rebuild c))
      if got == ["def Mitos.lines.go"] then return none
      return some (render got)

    lockCase root "an injOn statement change moves its line, and so does swapping the sides of an equality in it" fun c => do
      edit c graph (replaceFirst "missing injOn statement" · injOnStatement injOnEq)
      let moved ← writeLock c (← rebuild c)
      let got := changedIds base.canon moved
      edit c graph (replaceFirst "missing injOn equality" · injOnEq injOnSwapped)
      let swapped := changedIds moved (← writeLock c (← rebuild c))
      let want := ["theorem Mitos.WellFormed.injOn"]
      if got == want && swapped == want then return none
      return some s!"statement: {render got}; swapped sides: {render swapped}"

    lockCase root "a hidden axiom and a hand-written congr_eq lemma each get a line" fun c => do
      edit c graph (afterNamespace "\naxiom hiddenAx.inj : False\n")
      edit c linesFile (replaceFirst "missing lines.go anchor" · "def lines.go : List Char"
        "theorem lines.go.match_1.congr_eq_7 : True := .intro\n\ndef lines.go : List Char")
      let got := changedIds base.canon (← writeLock c (← rebuild c))
      if got == ["AXIOM Mitos.hiddenAx.inj", "theorem Mitos.lines.go.match_1.congr_eq_7"] then
        return none
      return some (render got)

    lockCase root "private/internal axioms and hand-written suffix lookalikes each get a line" fun c => do
      edit c graph (afterNamespace
        ("\nprivate axiom hiddenPrivAx : False\n" ++ "axiom _hiddenInternalAx : False\n" ++
         "theorem lookalike.inj : True := .intro\n" ++ "theorem proof_2 : True := .intro\n"))
      let got := changedIds base.canon (← writeLock c (← rebuild c))
      if got == ["AXIOM Mitos._hiddenInternalAx",
          "AXIOM _private.Mitos.Core.Graph.0.Mitos.hiddenPrivAx",
          "theorem Mitos.lookalike.inj", "theorem Mitos.proof_2"] then
        return none
      return some (render got)

    lockCase root "a reached unlisted partial opaque is refused" fun c => do
      edit c graph (afterNamespace
        ("\nprivate partial def hiddenPartial (n : Nat) : Nat := hiddenPartial n\n" ++
         "@[no_expose] def usesHiddenPartial (n : Nat) : Nat := hiddenPartial n\n"))
      let out ← c.runGate (← rebuild c) #["lock"]
      let text := out.stdout ++ out.stderr
      if out.exitCode == 0 then return some s!"lock accepted it: {text}"
      if (text.splitOn "opaque").length > 1 && (text.splitOn "hiddenPartial").length > 1 then
        return none
      return some s!"unexpected message: {text}"

    lockCase root "lock --check passes on an unchanged copy of the core" fun c => do
      let out ← c.runGate (← rebuild c) #["lock", "--check"]
      if out.exitCode == 0 then return none
      return some s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

  let after ← snapshot root
  expect "the repository's core sources and statements.lock are as they were before the suite"
    (before == after)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockMeaning
