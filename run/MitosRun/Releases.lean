module

public import MitosRun.Git
public import Mitos.Core.Snapshot.Record

@[expose] public section

/-!
# What a person read about the modules of a pinned commit

A trace follows a call from one repository into the module of another one. No file of a commit says
which release the commit is, and none says what lies beside the repository. `run/releases-reviewed.tsv`
says it for the pins that somebody looked up:

- a `release` row gives the release of the module of the `go.mod` at a path, read off a tag,
- a `folder` row gives the `go.mod` of another repository that a `replace` such as `../api` means.

A row counts for its repository at its commit alone. Its `go.mod` has to be there (`unfit`, which stops
the scan), and a scan names a repository with rows for other commits only (`moved`). The snapshot holds
the rows that count, and `verify` reads the same file again.

Without a row a trace stops at the border of the repository. A wrong row can lead to a wrong answer, so
each row has a reason that the next reader can check.
-/

namespace MitosRun

open Mitos

/-- What a row says of its `go.mod`. -/
inductive ModFact where
  | release (version : String)
  /-- `target` is the folder of the `go.mod` at `mod`, in the repository with the URL `url`. -/
  | folder (target url mod : String)
  deriving DecidableEq, Repr

structure ModRow where
  url    : String
  commit : String
  /-- The path of the `go.mod`. -/
  path   : String
  fact   : ModFact
  reason : String
  deriving DecidableEq, Repr

namespace ModRow

/-- Where the table is, below the root of the Mitos checkout. -/
def file : String := "run/releases-reviewed.tsv"

def header : String := "# kind\trepository\tcommit\tpath\tsays\tother repository\tother path\treason"

def cells (r : ModRow) : List String :=
  match r.fact with
  | .release v => ["release", r.url, r.commit, r.path, v, "-", "-", r.reason]
  | .folder t u m => ["folder", r.url, r.commit, r.path, t, u, m, r.reason]

/-- A version starts with `v`, as in a `go.mod`, and a folder is written as a path. -/
def ModFact.Valid : ModFact → Prop
  | .release v => v.startsWith "v" = true
  | .folder t u m => (t.startsWith "." || t.startsWith "/") = true ∧ validUrl u = true ∧ m ≠ ""

def Valid (r : ModRow) : Prop :=
  validUrl r.url = true ∧ validOid r.commit = true ∧ r.path ≠ "" ∧ ModFact.Valid r.fact ∧ r.reason ≠ ""

def factOf (kind said url mod : String) : Except String ModFact :=
  if kind = "release" then
    if url ≠ "-" ∨ mod ≠ "-" then .error "a release has no other repository"
    else if said.startsWith "v" then .ok (.release said)
    else .error s!"`{said}` is no version"
  else if kind = "folder" then
    if !(said.startsWith "." || said.startsWith "/") then .error s!"`{said}` is no folder"
    else if !validUrl url then .error s!"`{url}` is not an https:// or file:// URL"
    else if mod = "" then .error "a folder has no go.mod"
    else .ok (.folder said url mod)
  else .error s!"`{kind}` is neither `release` nor `folder`"

def ofCells : List String → Except String ModRow
  | [kind, url, commit, path, said, other, mod, reason] =>
    if !validUrl url then .error s!"`{url}` is not an https:// or file:// URL"
    else if !validOid commit then .error s!"{url}: `{commit}` is not a 40-digit lowercase commit id"
    else if path = "" then .error s!"{url}: a row has no path"
    else if reason = "" then .error s!"{url}: a row has no reason"
    else match factOf kind said other mod with
      | .error e => .error s!"{url}: {e}"
      | .ok fact => .ok ⟨url, commit, path, fact, reason⟩
  | cs => .error s!"{cs.length} cells, not 8"

theorem factOf_ok {kind said url mod : String} {s : ModFact} (h : factOf kind said url mod = .ok s) :
    ModFact.Valid s ∧ ∀ u c p w, cells ⟨u, c, p, s, w⟩ = [kind, u, c, p, said, url, mod, w] := by
  unfold factOf at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h; simp_all [ModFact.Valid, cells]
      · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; simp_all [ModFact.Valid, cells]; grind
    · cases h

theorem ofCells_ok {cs : List String} {r : ModRow} (h : ofCells cs = .ok r) :
    cs = r.cells ∧ r.Valid := by
  unfold ofCells at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · next hs =>
              cases h
              obtain ⟨hv, hc⟩ := factOf_ok hs
              exact ⟨(hc ..).symm, by simp_all [Valid]⟩
  · cases h

/-- What a row settles: the release of a `go.mod`, or what one folder in it means. -/
def key (r : ModRow) : String × String × String × Option String :=
  (r.url, r.commit, r.path, match r.fact with | .release _ => none | .folder t .. => some t)

/-- The rows of the table. No two settle the same thing. -/
def read (text : String) : Except String (List ModRow) := do
  let rows ← (← MitosTable.table header 8 text).mapM ofCells
  if (rows.map key).Nodup then .ok rows
  else .error "a go.mod has two releases, or a folder two meanings"

theorem read_eq_ok {text : String} {rows : List ModRow} (h : read text = .ok rows) :
    text = MitosTable.render header (rows.map cells) ∧ (∀ r ∈ rows, r.Valid) ∧
      (rows.map key).Nodup := by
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
        obtain ⟨hc, hv⟩ := mapM_ofCells (fun _ _ h => ofCells_ok h) hrs
        exact ⟨by rw [((MitosTable.table_eq_ok_iff (by decide) (by decide)).1 hcs).1, hc], hv, hn⟩
      · cases h

/-! ## The rows that count -/

/-- The row is about this commit of this repository. -/
def at_ (r : ModRow) (repo : Repo) : Bool := r.url == repo.url && r.commit == repo.commit

def releases (rows : List ModRow) (repo : Repo) : List Snapshot.Release :=
  rows.filterMap fun r => match r.at_ repo, r.fact with
    | true, .release v => some ⟨r.path, v⟩
    | _, _ => none

/-- The name of the only repository of the scan with that URL. Two pins of one repository give none,
because a folder cannot be both. -/
def named (repos : List Repo) (url : String) : Option String :=
  match repos.filter (·.url == url) with
  | [r] => some r.name
  | _ => none

/-- A folder of a repository that the scan does not hold leads nowhere, as if it had no row. -/
def outside (rows : List ModRow) (repos : List Repo) (repo : Repo) : List Snapshot.Outside :=
  rows.filterMap fun r => match r.at_ repo, r.fact with
    | true, .folder target url mod => (named repos url).map (⟨r.path, target, ·, mod⟩)
    | _, _ => none

theorem mem_releases {rows : List ModRow} {repo : Repo} {x : Snapshot.Release} :
    x ∈ releases rows repo ↔ ∃ r ∈ rows, r.url = repo.url ∧ r.commit = repo.commit ∧
      r.path = x.path ∧ r.fact = .release x.version := by
  obtain ⟨p, v⟩ := x
  simp only [releases, List.mem_filterMap, at_]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases r.fact <;> split <;> simp_all

theorem mem_outside {rows : List ModRow} {repos : List Repo} {repo : Repo} {x : Snapshot.Outside} :
    x ∈ outside rows repos repo ↔ ∃ r ∈ rows, r.url = repo.url ∧ r.commit = repo.commit ∧
      r.path = x.path ∧ ∃ url, r.fact = .folder x.target url x.mod ∧ named repos url = some x.repo := by
  obtain ⟨p, t, n, m⟩ := x
  simp only [outside, List.mem_filterMap, at_]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases r.fact <;> split <;> simp_all
  grind

/-- The first row about this commit whose `go.mod` is not in its tree. -/
def unfit (rows : List ModRow) (repo : Repo) (es : List TreeEntry) : Option ModRow :=
  rows.find? fun r => r.at_ repo && !es.any (·.path == r.path)

theorem unfit_eq_none_iff {rows : List ModRow} {repo : Repo} {es : List TreeEntry} :
    unfit rows repo es = none ↔ ∀ r ∈ rows, r.url = repo.url → r.commit = repo.commit →
      ∃ e ∈ es, e.path = r.path := by
  simp [unfit, List.find?_eq_none, at_]

/-- The repository has rows, and none for this commit: somebody has to look the new pin up. -/
def moved (rows : List ModRow) (repo : Repo) : Bool :=
  rows.any (·.url == repo.url) && !rows.any (·.at_ repo)

end ModRow

end MitosRun
