module

public import Mitos.Core.Snapshot.Obligation
public import Mitos.Impl.Query

@[expose] public section

/-!
# The writer and the reader of snapshots

The reader first asks whether the file names another version (`refusal?`), from its first and last
bytes. Then it reads one line at a time: it looks each field up by its name, is lenient about the rest,
and keeps the record only when the writer gives the same bytes back. So nothing else that a lookup lets
through gets out. `ok` decides `Mitos.Snapshot.Ok` without comparing the records pairwise.
-/

namespace Mitos.Impl.Snapshot

open Mitos.Snapshot
open Mitos.Query (J)
open Mitos.Impl.Query
open Mitos.Impl.JsonText (distinct)

/-! ## Each object of the schema -/

def lookScope : J → Option Scope
  | .str "runtime" => some .runtime | .str "dev" => some .dev | .str "test" => some .test
  | .str "build" => some .build | _ => none
def lookPart (j : J) : Option Part := do
  match ← J.get j "kind" asStr with
  | "text" => return .lit (← J.get j "text" asStr)
  | "field" => return .field (← J.get j "name" asStr)
  | _ => none
def lookKeyRule (j : J) : Option KeyRule :=
  return ⟨← J.get j "kind" asStr, ← J.get j "parts" (asList lookPart)⟩
def lookShape (j : J) : Option Shape :=
  return ⟨← J.get j "fields" (asList asStr), ← J.opt j "key" lookKeyRule⟩
def lookType (j : J) : Option ObsType :=
  return ⟨← J.get j "name" asStr, ← J.get j "scope" lookScope, ← J.get j "site" asStr,
    ← J.get j "shapes" (asList lookShape), ← J.get j "unsupported" asBool⟩
def lookExtractor (j : J) : Option Mitos.Snapshot.Extractor :=
  return ⟨← J.get j "name" asStr, ← J.get j "inputs" asStr, ← J.get j "types" (asList lookType)⟩
def lookRelease (j : J) : Option Release := return ⟨← J.get j "path" asStr, ← J.get j "version" asStr⟩
def lookOutside (j : J) : Option Outside :=
  return ⟨← J.get j "path" asStr, ← J.get j "target" asStr, ← J.get j "repo" asStr,
    ← J.get j "mod" asStr⟩
def lookRepo (j : J) : Option Repo :=
  return ⟨← J.get j "name" asStr, ← J.get j "url" asStr, ← J.get j "commit" asStr,
    ← J.get j "licence" asStr, ← J.get j "unnamed" asNum, ← J.get j "releases" (asList lookRelease),
    ← J.get j "outside" (asList lookOutside)⟩

def lookLoc (j : J) : Option LeanProvider.Loc :=
  return ⟨← J.get j "repo" asStr, ← J.get j "path" (asList asStr)⟩
def lookGlob (j : J) : Option LeanProvider.Glob := do
  match ← J.get j "kind" asStr with
  | "one" => return .one (← J.get j "module" (asList asStr))
  | "submodules" => return .submodules (← J.get j "module" (asList asStr))
  | "and_submodules" => return .andSubmodules (← J.get j "module" (asList asStr))
  | _ => none
def lookTargetShape (j : J) : Option LeanProvider.Shape := do
  match ← J.get j "kind" asStr with
  | "lib" => return .lib (← J.get j "roots" (asList (asList asStr))) (← J.get j "globs" (asList lookGlob))
  | "exe" => return .exe (← J.get j "root" (asList asStr))
  | _ => none
def lookTarget (j : J) : Option LeanProvider.Target :=
  return ⟨← J.get j "package" asStr, ← J.get j "name" asStr, ← J.get j "dir" lookLoc,
    ← J.get j "shape" lookTargetShape⟩
def lookMapping : J → Option LeanProvider.Mapping
  | .str "toml" => some .toml | .str "code" => some .code | .str "unexamined" => some .unexamined
  | _ => none
def lookPackage (j : J) : Option LeanProvider.Package :=
  return ⟨← J.get j "name" asStr, ← J.get j "mapping" lookMapping,
    ← J.get j "targets" (asList lookTarget), ← J.get j "requires" (asList asStr)⟩
def lookInput (j : J) : Option Input :=
  return ⟨← J.get j "repo" asStr, ← J.get j "path" asStr, ← J.get j "blob" asStr⟩
def lookBuild (j : J) : Option Build :=
  return ⟨← J.get j "toolchain" asStr,
    ⟨← J.get j "name" asStr, ← J.get j "packages" (asList lookPackage), ← J.get j "complete" asBool,
      ← J.get j "files" (asList lookLoc)⟩, ← J.get j "inputs" (asList lookInput)⟩

def lookRole : J → Option Role
  | .str "source" => some .source | .str "test" => some .test | .str "example" => some .example
  | .str "generated" => some .generated | .str "vendored" => some .vendored
  | .str "fixture" => some .fixture | _ => none
def lookField (j : J) : Option Field :=
  return ⟨← J.get j "name" asStr, ⟨← J.get j "start" asNum, ← J.get j "len" asNum⟩,
    ← J.get j "text" asStr⟩
def lookEntry (j : J) : Option Entry :=
  return ⟨← J.get j "id" asNum, ← J.get j "type" asStr, ← J.get j "fields" (asList lookField)⟩
def lookProblem (j : J) : Option Problem := do
  match ← J.get j "kind" asStr with
  | "too_many" => return .tooMany (← J.get j "count" asNum)
  | "undeclared" => return .undeclared (← J.get j "type" asStr) (← J.get j "fields" (asList asStr))
  | "repeated" => return .repeated
  | "out_of_order" => return .outOfOrder
  | "unread" => return .unread (← J.get j "mark" asNum)
  | _ => none
def lookSkip : J → Option Skip
  | .str "unaskable" => some .unaskable | .str "link" => some .link
  | .str "submodule" => some .submodule | .str "not_utf8" => some .notUtf8
  | .str "too_large" => some .tooLarge | _ => none
def lookExclusion : J → Option Exclusion
  | .str "vendored" => some .vendored | .str "testdata" => some .testdata
  | .str "ignored" => some .ignored | _ => none
def lookOutcome (j : J) : Option Outcome := do
  match ← J.get j "end" asStr with
  | "read" =>
    return .read (← J.get j "role" lookRole) (← J.get j "blob" asStr)
      (← J.get j "found" (asList lookEntry))
  | "failed" =>
    return .failed (← J.get j "role" lookRole) (← J.get j "blob" asStr) (← J.get j "status" asStr)
  | "refused" =>
    return .refused (← J.get j "role" lookRole) (← J.get j "blob" asStr) (← J.get j "why" lookProblem)
  | "skipped" => return .skipped (← J.get j "why" lookSkip) (← J.opt j "role" lookRole)
  | "excluded" => return .excluded (← J.get j "why" lookExclusion)
  | _ => none
def lookFile (j : J) : Option File :=
  return ⟨← J.opt j "extractor" asStr, ← J.get j "repo" asStr, ← J.get j "path" asStr,
    ← lookOutcome j⟩

/-- The rules of the manifest, the number of builds, which tells the other lines apart, the repositories
and the extractors. -/
def lookManifest (j : J) : Option (Nat × Nat × List Repo × List Mitos.Snapshot.Extractor) :=
  return (← J.get j "rules" asNum, ← J.get j "builds" asNum, ← J.get j "repos" (asList lookRepo),
    ← J.get j "extractors" (asList lookExtractor))

/-! ## The check, with no pairwise comparison of records -/

/-- The observations fit their types, and their sites come in order. `types` holds those with a site at
`start`, the last one seen. -/
def foundOk (ts : List ObsType) (start : Nat) (types : List String) : List Entry → Bool
  | [] => true
  | e :: es =>
    (e.obs.fields.all fun f => f.text.utf8ByteSize == f.span.len) &&
      match site? ts e.obs with
      | none => false
      | some sp =>
        if start < sp.start then foundOk ts sp.start [e.obs.type] es
        else sp.start == start && !types.contains e.obs.type &&
          foundOk ts start (e.obs.type :: types) es

def fileOk (s : Snapshot) (f : File) : Bool :=
  (s.repo? f.repo).isSome &&
    decide f.outcome.Roled && match f.extractor with
    | none => decide (f.outcome = .skipped .unaskable none)
    | some x => !decide (f.outcome = .skipped .unaskable none) &&
      match s.types? x with
      | none => false
      | some ts => foundOk ts 0 [] f.found

/-- The ids go on from `n`. -/
def idsFrom (n : Nat) : List Entry → Option Nat
  | [] => some n
  | e :: es => if e.id = n then idsFrom (n + 1) es else none

def fileIds (n : Nat) : List File → Option Nat
  | [] => some n
  | f :: fs => (idsFrom n f.found).bind (fileIds · fs)

def ok (s : Snapshot) : Bool :=
  s.rules == Rules.version && !s.repos.isEmpty && !s.extractors.isEmpty &&
    distinct ∅ (s.repos.map (·.name)) && distinct ∅ (s.extractors.map (·.name)) &&
    s.extractors.all (fun x => decide (TypesOk x.types)) &&
    distinct ∅ (s.builds.map (·.context.name)) &&
    distinct ∅ (s.files.map fun f => (f.extractor, f.repo, f.path)) &&
    s.files.all (fileOk s) && (fileIds 0 s.files).isSome

/-! ## The writer -/

/-- One line at a time, so that no more than one is held as a value. -/
def writeLines {α : Type} (json : α → J) : List α → ByteArray → Option ByteArray
  | [], acc => some acc
  | x :: xs, acc => (JsonText.write limits (json x)).bind fun line => writeLines json xs (acc ++ line)

def write : Writer := fun s =>
  (JsonText.write limits (jManifest s)).bind fun line =>
    (writeLines jBuild s.builds line).bind (writeLines jFile s.files)

/-! ## The reader -/

/-- Where the line that holds byte `i` ends, its line break included. -/
def lineEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then if b[i] = 10 then i + 1 else lineEnd b (i + 1) else i
termination_by b.size - i

theorem lt_lineEnd {b : ByteArray} {i : Nat} (h : i < b.size) : i < lineEnd b i := by
  fun_induction lineEnd b i with
  | case1 => omega
  | case2 i h' _ ih =>
    by_cases hi : i + 1 < b.size
    · have := ih hi; omega
    · unfold lineEnd; simp [hi]
  | case3 => omega

/-- The lines from byte `i` on. -/
def lines (b : ByteArray) (i : Nat) : List ByteArray :=
  if _h : i < b.size then b.extract i (lineEnd b i) :: lines b (lineEnd b i) else []
termination_by b.size - i
decreasing_by have := lt_lineEnd _h; omega

/-- The record of a line, when the writer gives the same line back. -/
def readLine {α : Type} (look : J → Option α) (json : α → J) (line : ByteArray) : Option α := do
  let x ← look (← JsonText.read limits line)
  if JsonText.write limits (json x) = some line then some x else none

def readLines : List ByteArray → Option Snapshot
  | [] => none
  | first :: rest => do
    let (rules, n, repos, extractors) ← lookManifest (← JsonText.read limits first)
    let builds ← (rest.take n).mapM (readLine lookBuild jBuild)
    let files ← (rest.drop n).mapM (readLine lookFile jFile)
    let s : Snapshot := ⟨rules, repos, extractors, builds, files⟩
    if JsonText.write limits (jManifest s) = some first ∧ ok s then some s else none

/-! ## Files of another version -/

def isDigit (x : UInt8) : Bool := 48 ≤ x && x ≤ 57

/-- Where the digits that start at byte `i` end. -/
def digitsEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then if isDigit b[i] then digitsEnd b (i + 1) else i else i
termination_by b.size - i

def digitsValue (ds : List UInt8) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 48)) 0

def startsWith (cs b : ByteArray) : Bool := b.extract 0 cs.size == cs

def endsWith (cs b : ByteArray) : Bool := b.extract (b.size - cs.size) b.size == cs

/-- The number between `cs`, at the start of the file, and one of the bytes `ends`. It is `some none`
when it is too large to name, and a number of very many digits is not converted to find that. -/
def number (cs : ByteArray) (ends : List UInt8) (b : ByteArray) : Option (Option Nat) :=
  let i := cs.size
  let e := digitsEnd b i
  if startsWith cs b ∧ i < e ∧ (b[i]? ≠ some 48 ∨ e = i + 1) ∧ b[e]?.any ends.contains then
    if e ≤ i + 16 then
      let n := digitsValue (b.extract i e).data.toList
      some (if n ≤ Query.maxNumber then some n else none)
    else some none
  else none

/-- Why the start and the end of the file refuse it. An old report is one line of many megabytes, so
this comes before any line is read. -/
def refusal? (b : ByteArray) : Option Refusal :=
  match number "{\"version\":".toUTF8 [44, 125] b with
  | some (some n) =>
    if n = version then
      match number ("{\"version\":" ++ toString version ++ ",\"rules\":").toUTF8 [44] b with
      | some (some r) => if r = Rules.version then none else some (.rules r)
      | _ => some .malformed
    else some (.version n)
  | some none => some .malformed
  | none =>
    match (List.range version).find? fun n =>
        endsWith ("\"version\":" ++ toString n ++ "}\n").toUTF8 b with
    | some n => some (.version n)
    | none => some .malformed

def read : Reader := fun b =>
  match refusal? b with
  | some r => .error r
  | none =>
    match readLines (lines b 0) with
    | some s => .ok s
    | none => .error .malformed

end Mitos.Impl.Snapshot
