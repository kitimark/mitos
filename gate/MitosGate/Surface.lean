module

public import Lean
public import Mathlib.Logic.Relation
public import MitosGate.CodeAudit
public import MitosGate.Imports
meta import MitosGate.Imports

@[expose] public section

namespace MitosGate.Surface

def surfaceRoot : String := "Mitos/Core.lean"

def allowed (n : Lean.Name) : Bool :=
  Imports.Layer.spec.allowed.any fun root => root.toName.isPrefixOf n

def modulePath (n : Lean.Name) : String :=
  ((System.mkFilePath (n.toString.splitOn ".")).addExtension "lean").toString

/-- The imports that the core's file list gives for the file `rel`. -/
def importsOf (files : List (String × Array Lean.Name)) (rel : String) :
    Option (Array Lean.Name) :=
  (files.find? (·.1 == rel)).map (·.2)

/-- The files of the core modules that the core file `rel` imports, in the order of its imports. -/
def coreImports (files : List (String × Array Lean.Name)) (rel : String) : Array String :=
  (((importsOf files rel).getD #[]).filter (`Mitos.Core).isPrefixOf).map modulePath

/-- Why the gate refuses the import of `n` in the core file `rel`. -/
def importError? (files : List (String × Array Lean.Name)) (rel : String) (n : Lean.Name) :
    Option String :=
  if !allowed n then
    some s!"{rel} imports {n}; the plugin surface may import only {Imports.sayRoots Imports.Layer.spec.allowed}"
  else if (`Mitos.Core).isPrefixOf n && !files.any (·.1 == modulePath n) then
    some s!"{rel} imports {n}, and {modulePath n} is not a file of the core"
  else none

/-- Why the gate refuses the file `rel`: it is not in the core, or its first refused import. -/
def fileError? (files : List (String × Array Lean.Name)) (rel : String) : Option String :=
  match importsOf files rel with
  | none => some s!"{rel} is not a file of the core"
  | some ns => ns.findSome? (importError? files rel)

/-- The files that `Mitos/Core.lean` reaches, breadth first, by the search that the audits of
compiled code share. `none` is a run out of fuel, which `search_isSome` rules out. -/
def search (files : List (String × Array Lean.Name)) : Option (Array String) :=
  CodeAudit.closure (coreImports files) #[surfaceRoot] files.length

/-- The files of the plugin surface, in the order of the core's file list, or the refusal of the
first file that `search` meets and the gate refuses. -/
def closureOf (files : List (String × Array Lean.Name)) : Except String (Array String) :=
  match search files with
  | none => .error "the import closure of Mitos/Core.lean did not finish"
  | some reached =>
    match reached.findSome? (fileError? files) with
    | some e => .error e
    | none => .ok ((files.toArray.map (·.1)).filter reached.contains)

@[no_expose]
def surfaceClosure (core : Array (String × String))
    (header : String → IO (Except String (Array Lean.Name))) : IO (Except String (Array String)) := do
  let mut parsed : List (String × Array Lean.Name) := []
  for (rel, txt) in core do
    match ← header txt with
    | .error e => return .error s!"{rel}: {e}"
    | .ok ns => parsed := parsed ++ [(rel, ns)]
  return closureOf parsed

/-- `b` is the file of a core module that the core file `a` imports. -/
def Imported (files : List (String × Array Lean.Name)) (a b : String) : Prop :=
  ∃ ns, importsOf files a = some ns ∧ ∃ n ∈ ns, (`Mitos.Core).isPrefixOf n ∧ b = modulePath n

/-- The files that `Mitos/Core.lean` reaches through imports of core modules. -/
def Reached (files : List (String × Array Lean.Name)) : String → Prop :=
  Relation.ReflTransGen (Imported files) surfaceRoot

/-- A file of the core whose every import has an allowed root. -/
def Clean (files : List (String × Array Lean.Name)) (rel : String) : Prop :=
  ∃ ns, importsOf files rel = some ns ∧ ∀ n ∈ ns, allowed n = true

private theorem any_iff_importsOf (files : List (String × Array Lean.Name)) (p : String) :
    files.any (·.1 == p) = true ↔ ∃ ns, importsOf files p = some ns := by
  simp only [importsOf, Option.map_eq_some_iff, exists_comm (α := Array Lean.Name),
    exists_eq_right', ← Option.isSome_iff_exists, List.find?_isSome, List.any_eq_true]

private theorem mem_coreImports {files : List (String × Array Lean.Name)} {a b : String} :
    b ∈ coreImports files a ↔ Imported files a b := by
  cases h : importsOf files a <;> simp [coreImports, Imported, h, and_assoc, eq_comm (a := b)]

/-- **The search never runs out of fuel**, whatever the files and their imports. -/
theorem search_isSome (files : List (String × Array Lean.Name)) : (search files).isSome := by
  refine CodeAudit.closure_isSome (univ := files.map (·.1)) (fun a ha => ?_) _ (by simp)
  obtain ⟨b, hb⟩ := Array.exists_mem_of_ne_empty _ ha
  obtain ⟨ns, hns, _⟩ := mem_coreImports.1 hb
  simpa using (any_iff_importsOf files a).2 ⟨ns, hns⟩

private theorem mem_search {files : List (String × Array Lean.Name)} {out : Array String}
    (h : search files = some out) (p : String) : p ∈ out ↔ Reached files p := by
  simp [CodeAudit.mem_closure_iff h, CodeAudit.Reached, Reached, mem_coreImports]

private theorem importError?_eq_none_iff {files : List (String × Array Lean.Name)} {p : String}
    {n : Lean.Name} : importError? files p n = none ↔ allowed n = true ∧
      ((`Mitos.Core).isPrefixOf n = true → files.any (·.1 == modulePath n) = true) := by
  grind [importError?]

/-- A file has no refusal exactly when it is clean and its core imports are files of the core. -/
private theorem fileError?_eq_none_iff {files : List (String × Array Lean.Name)} {p : String} :
    fileError? files p = none ↔
      Clean files p ∧ ∀ q, Imported files p q → files.any (·.1 == q) = true := by
  cases h : importsOf files p with
  | none => simp [fileError?, Clean, h]
  | some ns =>
    simp only [fileError?, Clean, Imported, h, Array.findSome?_eq_none_iff,
      importError?_eq_none_iff, Option.some.injEq, exists_eq_left']
    exact ⟨fun hn => ⟨fun n hm => (hn n hm).1, fun _ ⟨n, hm, hc, hq⟩ => hq ▸ (hn n hm).2 hc⟩,
      fun ⟨ha, hf⟩ n hm => ⟨ha n hm, fun hc => hf _ ⟨n, hm, hc, rfl⟩⟩⟩

/-- The gate accepts a core exactly when every file that `Mitos/Core.lean` reaches is in the core and
imports only allowed roots. In particular fuel is never the reason for a refusal. -/
theorem closureOf_ok_iff (files : List (String × Array Lean.Name)) :
    (∃ paths, closureOf files = .ok paths) ↔ ∀ p, Reached files p → Clean files p := by
  obtain ⟨out, hs⟩ := Option.isSome_iff_exists.1 (search_isSome files)
  have key : (∃ paths, closureOf files = .ok paths) ↔ out.findSome? (fileError? files) = none := by
    simp only [closureOf, hs]
    split <;> simp_all
  simp only [key, Array.findSome?_eq_none_iff, mem_search hs, fileError?_eq_none_iff]
  refine ⟨fun h p hp => (h p hp).1, fun h p hp => ⟨h p hp, fun q hq => ?_⟩⟩
  obtain ⟨ns, hns, _⟩ := h q (hp.tail hq)
  exact (any_iff_importsOf files q).2 ⟨ns, hns⟩

/-- The closure holds the reached files and no others, in the order of the core's file list. -/
theorem closureOf_ok {files : List (String × Array Lean.Name)} {paths : Array String}
    (h : closureOf files = .ok paths) :
    (∀ p, p ∈ paths ↔ Reached files p) ∧ paths.toList.Sublist (files.map (·.1)) := by
  have hclean := (closureOf_ok_iff files).1 ⟨paths, h⟩
  obtain ⟨out, hs⟩ := Option.isSome_iff_exists.1 (search_isSome files)
  simp only [closureOf, hs] at h
  split at h
  · cases h
  cases h
  refine ⟨fun p => ?_, by simp⟩
  simp only [Array.mem_filter, Array.contains_iff_mem, mem_search hs]
  refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
  obtain ⟨ns, hns, _⟩ := hclean p hp
  simpa using (any_iff_importsOf files p).2 ⟨ns, hns⟩

private def sameClosure (files : List (String × Array Lean.Name))
    (expect : Except String (Array String)) : Bool :=
  match closureOf files, expect with
  | .error a, .error b => a == b
  | .ok a, .ok b => a == b
  | _, _ => false

#guard sameClosure [
    ("Mitos/Core.lean", #[`Mitos.Core.Fact]),
    ("Mitos/Core/Fact.lean", #[`Lean]),
  ] (.error "Mitos/Core/Fact.lean imports Lean; the plugin surface may import only Init, Std, Batteries, Mathlib, Cslib, Aesop, Qq, Plausible, ProofWidgets, ImportGraph, LeanSearchClient, Cli and Mitos.Core")

#guard sameClosure [("Mitos/Core.lean", #[`Mitos.Core.Graph])]
  (.error "Mitos/Core.lean imports Mitos.Core.Graph, and Mitos/Core/Graph.lean is not a file of the core")

#guard sameClosure [] (.error "Mitos/Core.lean is not a file of the core")

#guard sameClosure [("Mitos/Core.lean", #[`Mathlib.Data.List.Nodup, `Cslib.Init])]
  (.ok #["Mitos/Core.lean"])

#guard sameClosure [
    ("Mitos/Core.lean", #[`Init, `Std.Data.List.Basic, `Mitos.Core.Fact, `Mitos.Core.Lines]),
    ("Mitos/Core/Fact.lean", #[]),
    ("Mitos/Core/Lines.lean", #[`Mitos.Core.Fact]),
    ("Mitos/Core/Graph.lean", #[`Init]),
  ] (.ok #["Mitos/Core.lean", "Mitos/Core/Fact.lean", "Mitos/Core/Lines.lean"])

-- Two files are refused, and the one that `Mitos/Core.lean` imports first is reported.
#guard sameClosure [
    ("Mitos/Core.lean", #[`Mitos.Core.Fact, `Mitos.Core.Lines]),
    ("Mitos/Core/Fact.lean", #[`Mitos.Core.Graph]),
    ("Mitos/Core/Lines.lean", #[`Mitos.Core.Json]),
  ] (.error "Mitos/Core/Fact.lean imports Mitos.Core.Graph, and Mitos/Core/Graph.lean is not a file of the core")

-- An import cycle ends the search, and it does not hide the refusal behind it.
#guard sameClosure [
    ("Mitos/Core.lean", #[`Mitos.Core.Fact]),
    ("Mitos/Core/Fact.lean", #[`Mitos.Core, `Mitos.Core.Fact, `Mitos.Core.Graph]),
  ] (.error "Mitos/Core/Fact.lean imports Mitos.Core.Graph, and Mitos/Core/Graph.lean is not a file of the core")

end MitosGate.Surface
