module

public import Mitos.Core.Fact
public import MitosRun.LeanPilot.Lakefile
public import MitosRun.Tables
public import MitosProtocol.Identifier
import Std.Data.String.ToNat

@[expose] public section

/-!
# What a person read in a `lakefile.lean`

A `lakefile.lean` is a program, and nothing here runs it. `run/lakefile-reviewed.tsv` lists the libraries
that a person read in one, by the Git blob of the file, so a file that changes by one byte has no row
until somebody reads it again. A row says that `lean_lib <name>` stands in the file, with no roots, globs
or `srcDir` of its own and in a package without a `srcDir`, and gives the byte of the name. The program
checks the byte alone. Whoever adds a row checks the rest.

A row is a trusted reading. It gives an import more files that can provide it. The package stays
`code`, so its context is never `closed` and no answer there is confirmed.
-/

namespace MitosRun.LeanPilot

open Mitos (Span)
open Mitos.LeanProvider
open MitosProtocol (validIdent)

structure Reviewed where
  blob  : String
  /-- The first byte of the name in the file. -/
  start : Nat
  name  : String
  deriving DecidableEq, Repr

namespace Reviewed

/-- Where the table is, below the root of the Mitos checkout. -/
def file : String := "run/lakefile-reviewed.tsv"

def header : String := "# blob\tkind\tbyte\tname"

def cells (r : Reviewed) : List String := [r.blob, "lib", toString r.start, r.name]

/-- The name is one plain part of a module name, so it is the root that Lake gives the library. -/
def Valid (r : Reviewed) : Prop := validOid r.blob = true ∧ validIdent r.name = true

def ofCells : List String → Except String Reviewed
  | [blob, kind, start, name] =>
    if !validOid blob then .error s!"`{blob}` is not a 40-digit lowercase blob id"
    else if kind != "lib" then .error s!"{name}: `{kind}` is not `lib`, the one kind that is read"
    else if !validIdent name then .error s!"`{name}` is not one plain part of a module name"
    else match start.toNat?.filter (toString · == start) with
      | some n => .ok ⟨blob, n, name⟩
      | none => .error s!"{name}: `{start}` is not a byte offset"
  | cs => .error s!"{cs.length} cells, not 4"

theorem ofCells_eq_ok_iff {cs : List String} {r : Reviewed} :
    ofCells cs = .ok r ↔ cs = r.cells ∧ r.Valid := by
  rcases r with ⟨b', n', s'⟩
  match cs with
  | [b, k, n, s] =>
    simp only [ofCells, cells, Valid, List.cons.injEq, and_true]
    have hn : (match n.toNat?.filter (toString · == n) with
        | some m => .ok ⟨b, m, s⟩
        | none => .error s!"{s}: `{n}` is not a byte offset" : Except String Reviewed) =
          .ok ⟨b', n', s'⟩ ↔ b = b' ∧ n = toString n' ∧ s = s' := by
      constructor
      · split
        · next m hm =>
          rintro ⟨⟩
          exact ⟨rfl, (by simpa using (Option.filter_eq_some_iff.1 hm).2 : toString n' = n).symm, rfl⟩
        · simp
      · rintro ⟨rfl, rfl, rfl⟩
        simp [toString, Nat.toNat?_repr, Option.filter]
    by_cases hb : validOid b <;> by_cases hs : validIdent s <;> by_cases hk : k = "lib" <;>
      simp only [hb, hs, hk, hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, bne_self_eq_false,
        bne_iff_ne, ne_eq, not_false_eq_true, ite_true, ite_false] <;> grind
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [ofCells, cells]

/-- The rows of the table. A library stands once for a file: Lake refuses a file that declares it twice. -/
def read (text : String) : Except String (List Reviewed) := do
  let rows ← (← MitosTable.table header 4 text).mapM ofCells
  if (rows.map fun r => (r.blob, r.name)).Nodup then .ok rows
  else .error "a library appears twice for one file"

theorem read_nodup {text : String} {rows : List Reviewed} (h : read text = .ok rows) :
    (rows.map fun r => (r.blob, r.name)).Nodup := by
  simp only [read, bind, Except.bind] at h
  repeat' split at h
  all_goals first | cases h; assumption | cases h

/-- The name stands in the text where the row says. -/
def Stands (r : Reviewed) (text : List Char) : Prop :=
  (⟨r.start, r.name.utf8ByteSize⟩ : Span).text text = some r.name.toList

instance (r : Reviewed) (text : List Char) : Decidable (r.Stands text) := by
  unfold Stands; infer_instance

/-- The library with the root and the glob that Lake gives one that names neither. -/
def declared (r : Reviewed) (package : String) (dir : Loc) : Declared :=
  { target := ⟨package, r.name, dir, .lib [[r.name]] [.one [r.name]]⟩, name := some ⟨r.start, r.name⟩ }

/-- The libraries of the file with this blob, or the row that does not stand in its text. -/
def targets (rows : List Reviewed) (blob text package : String) (dir : Loc) :
    Except String (List Declared) :=
  let mine := rows.filter (·.blob == blob)
  let cs := text.toList
  match mine.find? fun r => !decide (r.Stands cs) with
  | some r => .error s!"{r.name} is not at byte {r.start} of the file {blob}"
  | none => .ok (mine.map (·.declared package dir))

/-- **A target comes from a row for this very file, whose name stands in it**, and every such row gives
one. -/
theorem targets_eq_ok_iff {rows : List Reviewed} {blob text package : String} {dir : Loc}
    {ds : List Declared} : targets rows blob text package dir = .ok ds ↔
      (∀ r ∈ rows, r.blob = blob → r.Stands text.toList) ∧
        ds = (rows.filter (·.blob == blob)).map (·.declared package dir) := by
  simp only [targets]
  split
  · rename_i r h
    have hm := List.mem_of_find?_eq_some h
    have hs := List.find?_some h
    simp only [List.mem_filter, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hm hs
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun ha => (hs (ha r hm.1 hm.2)).elim
  · rename_i h
    have : ∀ r ∈ rows, r.blob = blob → r.Stands text.toList := by simpa using h
    simp only [Except.ok.injEq]
    exact ⟨fun he => ⟨this, he.symm⟩, fun he => he.2.symm⟩

/-- A file that no row was read from gives no target. -/
theorem targets_of_unread {rows : List Reviewed} {blob text package : String} {dir : Loc}
    (h : ∀ r ∈ rows, r.blob ≠ blob) : targets rows blob text package dir = .ok [] := by
  refine targets_eq_ok_iff.2 ⟨fun r hr hb => (h r hr hb).elim, ?_⟩
  rw [List.filter_eq_nil_iff.2 (by simpa using h), List.map_nil]

end Reviewed

end MitosRun.LeanPilot
