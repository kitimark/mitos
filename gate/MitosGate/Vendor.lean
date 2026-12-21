module

public import MitosGate.Imports
public import MitosGate.Vendor.Graph
public import MitosGate.Vendor.Startup

@[expose] public section

namespace MitosGate.Vendor

open Imports (vendorName)

def root := "gate/vendor/l4yaml"
def entryName := vendorName ++ ".Parser.Composition"
def modulePath (s : String) := s.replace "." "/" ++ ".lean"

def lines (s : String) : List String :=
  if s.endsWith "\n" then (s.splitOn "\n").dropLast else s.splitOn "\n"

def objectId (s : String) : Bool :=
  s.length == 40 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The upstream toolchain may be older than ours. Only Git checks the additional
ref-name constraints, after parsing this closed five-line format as data. -/
def pin (text : String) : Except String String := do
  let [url, rev, branch, toolchain, entry] := lines text
    | throw s!"{root}/PIN must have five lines"
  let name := (branch.drop "branch=".length).copy
  let version := (toolchain.drop "toolchain=leanprover/lean4:v".length).copy.splitOn "."
  unless url == "url=https://github.com/nasa-jpl/" ++ vendorName &&
      rev.startsWith "rev=" && objectId (rev.drop 4).copy &&
      branch.startsWith "branch=" && !name.isEmpty &&
      name.all (fun c => word c || "./-".contains c) &&
      toolchain.startsWith "toolchain=leanprover/lean4:v" && version.length == 3 &&
      version.all (fun part => !part.isEmpty && part.all Char.isDigit) &&
      entry == "entry=" ++ entryName do
    throw s!"{root}/PIN has invalid fields"
  return name

def safePath (s : String) : Bool :=
  s == "LICENSE" || (s.startsWith (vendorName ++ "/") && s.endsWith ".lean" &&
    ((s.dropEnd 5).copy.splitOn "/").all fun part => !part.isEmpty && part.all word)

abbrev Blob := String × String

def safeRow : Blob → Bool
  | (path, hash) => objectId hash && safePath path

structure Manifest where
  files : List Blob
  count : files.length = 22
  license : "LICENSE" ∈ files.map Prod.fst
  sorted : (files.map Prod.fst).Pairwise (· < ·)
  valid : files.all safeRow = true

/-- Paths are relative, byte-ordered ASCII. Reading the manifest never opens a path. -/
def manifest (text : String) : Except String Manifest := do
  let files ← (lines text).mapM fun line => do
    let [hash, path] := (line.splitToList fun c => c == ' ' || c == '\t').filter (!·.isEmpty)
      | throw s!"{root}/MANIFEST has an unsafe row"
    return (path, hash)
  let paths := files.map Prod.fst
  if h : files.length = 22 ∧ "LICENSE" ∈ paths ∧ paths.Pairwise (· < ·) ∧ files.all safeRow then
    return ⟨files, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  if let some (path, _) := files.find? (!safeRow ·) then
    throw s!"{root}/MANIFEST has an unsafe row for {path}"
  if let some (_, path) := (paths.zip paths.tail).find? fun (x, y) => decide (x ≥ y) then
    throw s!"{root}/MANIFEST is unsorted or duplicates {path}"
  unless files.length == 22 do throw s!"{root}/MANIFEST must list 22 files"
  throw s!"{root}/LICENSE is missing"

structure File where
  blob : Blob
  imports : List String
  startup : List String

def graph (files : List File) : Graph :=
  let paths := (files.map (·.blob)).map Prod.fst
  ⟨paths.filter (· != "LICENSE"), files.flatMap fun f => f.imports.map (f.blob.1, ·)⟩

def difference (declared actual : List String) : String := Id.run do
  if let some name := declared.find? (!actual.contains ·) then
    return s!"{root}/{name} is missing or executable"
  let extra := actual.find? (!declared.contains ·)
  return s!"{root} file set differs: {extra.getD "out of order"}"

def check (declared : Manifest) (files : List File) : Option String :=
  let g := graph files
  let seen := files.flatMap (·.startup)
  let actual := files.map (·.blob)
  if actual != declared.files then
    match declared.files.find? (!actual.contains ·) with
    | some (path, _) => some s!"{root}/{path} blob differs"
    | none => some (difference (declared.files.map Prod.fst) (actual.map Prod.fst))
  else if !g.valid (modulePath entryName) then
    match g.edges.find? fun (_, y) => !g.paths.contains y with
    | some (_, path) => some s!"import closure needs {root}/{path}"
    | none => some s!"{root} import closure differs (cycle, missing entry or unreachable module)"
  else if seen != reviewed then
    let diff := (seen.find? (!reviewed.contains ·)).orElse fun _ => reviewed.find? (!seen.contains ·)
    some s!"{root} startup inventory differs: {vendorName}/{diff.getD "out of order"}"
  else none

/-- At the filesystem boundary, acceptance implies exact agreement with the
declaration (paths, count, order and Git object IDs), precise import closure,
acyclicity and the reviewed startup rows. -/
theorem check_sound {declared : Manifest} {files : List File} (ok : check declared files = none) :
    files.map (·.blob) = declared.files ∧
    (graph files).paths.length = 21 ∧
    (∀ p, p ∈ (graph files).paths ↔ p = modulePath entryName ∨
      Relation.TransGen (graph files).Imports (modulePath entryName) p) ∧
    (∀ p, ¬ Relation.TransGen (graph files).Imports p p) ∧
    files.flatMap (·.startup) = reviewed := by
  simp only [check] at ok
  split at ok
  · split at ok <;> contradiction
  next h =>
    split at ok
    · split at ok <;> contradiction
    next hg =>
      split at ok
      · contradiction
      next hs =>
        simp at h hg hs
        refine ⟨h, ?_, (Graph.sound hg).1, (Graph.sound hg).2, hs⟩
        have unique : (declared.files.map Prod.fst).Nodup :=
          declared.sorted.imp fun h eq => by subst_vars; exact Std.lt_irrefl h
        change (((files.map (·.blob)).map Prod.fst).filter (· != "LICENSE")).length = 21
        rw [h, ← unique.erase_eq_filter, List.length_erase_of_mem declared.license,
          List.length_map, declared.count]

end MitosGate.Vendor
