module

public import Lean.Data.Json
public import MitosRun.View

public section

/-! `run/MitosRun/Saved.lean`: what the commands say of a saved snapshot, and why a file is not one. -/

namespace MitosRun

open Mitos

deriving instance Lean.ToJson, Lean.FromJson for Mitos.Assumption, Mitos.Status, Mitos.Scope

def location (repo rev path : String) (sp : Span) : String :=
  s!"{repo}@{rev}:{path} bytes {sp.start}+{sp.len}"

def siteOf (p : Run.Placed) : String := location p.repo p.rev p.path p.site

/-- The text of an observation's key, and nothing for one without a key. -/
def keyOf (p : Run.Placed) : String := (p.ident.map (·.key)).getD ""

/-- How often each member stands in a list, the most frequent first. -/
def tally (l : List String) : List (String × Nat) :=
  (l.foldl (fun m k => m.alter k fun n => some (n.getD 0 + 1)) ({} : Std.TreeMap String Nat)).toList.mergeSort
    fun a b => a.2 ≥ b.2

/-- The observations that no rule reads, counted by type. The answer of a query does not mention them,
so a scan and a verification do. -/
def View.outside (v : View) : Option String :=
  if v.unused.isEmpty then none
  else some <| "Outside the rules: " ++
    ", ".intercalate ((tally (v.unused.map (·.obs.type))).map fun (t, n) => s!"{t} {n}")

/-- What a verified snapshot does not cover, if anything. -/
def View.uncovered (v : View) : Option String :=
  if v.skipped.isEmpty && v.unnamed == 0 && v.gaps.isEmpty && v.unused.isEmpty then none
  else some <| s!"Incomplete coverage: {v.skipped.length} skipped, {v.unnamed} non-UTF8 paths, " ++
    s!"{v.gaps.length} unsupported forms, {v.unused.length} observations outside the rules."

theorem View.uncovered_eq_none_iff {v : View} :
    v.uncovered = none ↔ v.skipped = [] ∧ v.unnamed = 0 ∧ v.gaps = [] ∧ v.unused = [] := by
  simp [uncovered, and_assoc]

/-! ## The file -/

/-- Why a file is refused. -/
def refusalWhy : Snapshot.Refusal → String
  | .version n => s!"the file has version {n} and this mitos reads version {Snapshot.version}, so scan again"
  | .rules n => s!"the scan was made for version {n} of the rules and this mitos has version " ++
      s!"{Rules.version}, so scan again"
  | .malformed => "not a snapshot as mitos scan writes it"

/-- What a command without JSON says of a file that it refuses. -/
def refusalText (r : Snapshot.Refusal) : String :=
  (match r with
    | .version _ | .rules _ => "unsupported_snapshot_version: "
    | .malformed => "") ++ refusalWhy r

def readSnapshot (b : ByteArray) : Except String Snapshot := (Impl.Snapshot.read b).mapError refusalText

/-- A command shows a snapshot only for the exact bytes that a scan of it writes. -/
theorem readSnapshot_eq_ok {b : ByteArray} {s : Snapshot} :
    readSnapshot b = .ok s ↔ s.Ok ∧ s.Fits ∧ b = s.encoding := by
  rw [← Proofs.Snapshot.read_exact b s, readSnapshot]
  cases Impl.Snapshot.read b <;> simp [Except.mapError]

end MitosRun
