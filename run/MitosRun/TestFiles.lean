module

public import Mitos.Core.Role
public import MitosRun.Git

@[expose] public section

/-!
# The files that a person read as test code

A model's policy sees a path alone, so a test double in a folder with a production-looking name is
`source`, and its registration looks like a server's. `run/test-files-reviewed.tsv` lists such files:
the repository's URL, the commit at which somebody read the file, its path, its Git blob and the reason.

A row counts for a file with its repository, path and blob, at any commit, so a file that changes by
one byte has the role of its path until somebody reads it again (`stale`, which a scan prints). At the
row's own commit the file has to be there (`unfit`, which stops the scan).

A row can only turn a file that a plugin reads into test code (`askListed_cases`): it gives no plugin
another file, takes none away and makes nothing `source`. A repository without a row keeps the roles of
its paths, so there a registration that looks unique is unique outside the folders with a test name.
-/

namespace MitosRun

open Mitos

structure TestFile where
  url : String
  /-- Where the file was read. A row also counts at another commit, for the same path and blob. -/
  commit : String
  path : String
  blob : String
  reason : String
  deriving DecidableEq, Repr

namespace TestFile

/-- Where the table is, below the root of the Mitos checkout. -/
def file : String := "run/test-files-reviewed.tsv"

def header : String := "# repository\tcommit\tpath\tblob\treason"

def cells (r : TestFile) : List String := [r.url, r.commit, r.path, r.blob, r.reason]

def Valid (r : TestFile) : Prop :=
  validUrl r.url = true ∧ validOid r.commit = true ∧ r.path ≠ "" ∧ validOid r.blob = true ∧ r.reason ≠ ""

def ofCells : List String → Except String TestFile
  | [url, commit, path, blob, reason] =>
    if !validUrl url then .error s!"`{url}` is not an https:// or file:// URL"
    else if !validOid commit then .error s!"{path}: `{commit}` is not a 40-digit lowercase commit id"
    else if path.isEmpty then .error s!"{url}: a row has no path"
    else if !validOid blob then .error s!"{path}: `{blob}` is not a 40-digit lowercase blob id"
    else if reason.isEmpty then .error s!"{path}: a row has no reason"
    else .ok ⟨url, commit, path, blob, reason⟩
  | cs => .error s!"{cs.length} cells, not 5"

theorem ofCells_eq_ok_iff {cs : List String} {r : TestFile} :
    ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid := by
  rcases r with ⟨u', c', p', b', w'⟩
  match cs with
  | [u, c, p, b, w] =>
    simp only [ofCells, cells, Valid, List.cons.injEq, and_true]
    by_cases hu : validUrl u <;> by_cases hc : validOid c <;> by_cases hp : p = "" <;>
      by_cases hb : validOid b <;> by_cases hw : w = "" <;>
        simp [hu, hc, hp, hb, hw, String.isEmpty_iff] <;> grind
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [ofCells, cells]

/-- The rows of the table, each file once. -/
def read (text : String) : Except String (List TestFile) := do
  let rows ← (← MitosTable.table header 5 text).mapM ofCells
  if (rows.map fun r => (r.url, r.path, r.blob)).Nodup then .ok rows
  else .error "a file appears twice"

theorem read_eq_ok {text : String} {rows : List TestFile} (h : read text = .ok rows) :
    text = MitosTable.render header (rows.map cells) ∧ (∀ r ∈ rows, r.Valid) ∧
      (rows.map fun r => (r.url, r.path, r.blob)).Nodup := by
  simp only [read, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i cs hcs
    split at h
    · cases h
    · rename_i rs hrs
      split at h
      · rename_i hn
        cases h
        obtain ⟨hc, hv⟩ := mapM_ofCells (fun _ _ h => ofCells_eq_ok_iff.1 h) hrs
        exact ⟨by rw [((MitosTable.table_eq_ok_iff (by decide) (by decide)).1 hcs).1, hc], hv, hn⟩
      · cases h

/-- Whether a row names this very file. -/
def listed (rows : List TestFile) (url : String) (e : TreeEntry) : Bool :=
  rows.any fun r => r.url == url && r.path == e.path && r.blob == e.oid

theorem listed_iff {rows : List TestFile} {url : String} {e : TreeEntry} :
    listed rows url e = true ↔ ∃ r ∈ rows, r.url = url ∧ r.path = e.path ∧ r.blob = e.oid := by
  simp [listed, and_assoc]

/-! ## Rows and trees -/

/-- The first row that is wrong about its own commit: the tree there has no such file. -/
def unfit (rows : List TestFile) (repo : Repo) (es : List TreeEntry) : Option TestFile :=
  rows.find? fun r => r.url == repo.url && r.commit == repo.commit &&
    !es.any fun e => e.path == r.path && e.oid == r.blob

theorem unfit_eq_none_iff {rows : List TestFile} {repo : Repo} {es : List TreeEntry} :
    unfit rows repo es = none ↔ ∀ r ∈ rows, r.url = repo.url → r.commit = repo.commit →
      ∃ e ∈ es, e.path = r.path ∧ e.oid = r.blob := by
  simp [unfit, List.find?_eq_none]

/-- The files that some row names with other bytes and none with these. They keep the role of their
path, and a person has to read them again. -/
def stale (rows : List TestFile) (url : String) (es : List TreeEntry) : List TreeEntry :=
  let mine := rows.filter (·.url == url)
  if mine.isEmpty then [] else es.filter fun e => mine.any (·.path == e.path) && !listed rows url e

theorem mem_stale {rows : List TestFile} {url : String} {es : List TreeEntry} {e : TreeEntry} :
    e ∈ stale rows url es ↔ e ∈ es ∧ (∃ r ∈ rows, r.url = url ∧ r.path = e.path) ∧
      listed rows url e = false := by
  simp only [stale]
  split
  · rename_i h
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, beq_iff_eq] at h
    simp only [List.not_mem_nil, false_iff, not_and]
    rintro - ⟨r, hr, hu, -⟩
    exact absurd hu (h r hr)
  · simp

end TestFile

end MitosRun
