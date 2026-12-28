module

public import Mitos.Core.Snapshot.Check
public import Mitos.Core.Snapshot.Schema

@[expose] public section

/-!
# What the reader and the writer of snapshots owe

The statements are about the bytes of the file. The reader gives a snapshot for exactly the bytes that
stand for it, so it takes no unknown, missing, repeated or moved field, no other spacing or escape, no
wrong count and nothing after the end. Every other file gets a `Refusal`, and `Correct` leaves no
choice of which (`Correct.unique`).
-/

namespace Mitos.Snapshot

/-- Ten levels hold every line (`fits_iff`), so only a number can be too large. -/
def limits : JsonText.Limits := ⟨10, Query.maxNumber⟩

def Fits (s : Snapshot) : Prop := ∀ v ∈ s.lines, v.Fits limits

instance (s : Snapshot) : Decidable s.Fits := by unfold Fits; infer_instance

/-- Why a file is refused. `version` and `rules` both ask for a new scan, and a response reports both as
`unsupported_snapshot_version`. -/
inductive Refusal where
  /-- The file has another version. Of 1 to 4, `graph.json` had each. -/
  | version (found : Nat)
  /-- The scan was made for another version of the rules. -/
  | rules (found : Nat)
  | malformed
  deriving DecidableEq, Repr

/-! ## Files of another version -/

/-- The file starts with these characters, whatever comes after. -/
def Starts (cs : String) (b : ByteArray) : Prop := ∃ rest, b = cs.toUTF8 ++ rest

def Ends (cs : String) (b : ByteArray) : Prop := ∃ front, b = front ++ cs.toUTF8

/-- The file starts with a manifest of version `n`. Its other fields are not looked at, so a later
version can change them. -/
def HasVersion (n : Nat) (b : ByteArray) : Prop :=
  ∃ c ∈ [",", "}"], Starts ("{\"version\":" ++ toString n ++ c) b

/-- The file ends as a `graph.json` of version `n` does, whose last field is its version. It can hold a
`null`, which `JsonText` does not read, and it is one long line, so nothing else of it is looked at.
Version 3 alone had a field after its version, so such a file is `malformed`. -/
def HasOldVersion (n : Nat) (b : ByteArray) : Prop :=
  Ends ("\"version\":" ++ toString n ++ "}\n") b

/-- The version that a refusal names: the one at the start of the file. Where the file does not start
as a snapshot, it is the version at its end, and that one is older than this format. -/
def OtherVersion (n : Nat) (b : ByteArray) : Prop :=
  n ≤ Query.maxNumber ∧ (HasVersion n b ∧ n ≠ version ∨
    (∀ m, ¬ HasVersion m b) ∧ HasOldVersion n b ∧ n < version)

/-- The file starts as this version does, for the rules of version `n`. -/
def OtherRules (n : Nat) (b : ByteArray) : Prop :=
  n ≤ Query.maxNumber ∧ n ≠ Rules.version ∧
    Starts ("{\"version\":" ++ toString version ++ ",\"rules\":" ++ toString n ++ ",") b

/-! ## Statements -/

abbrev Writer := Snapshot → Option ByteArray
abbrev Reader := ByteArray → Except Refusal Snapshot

/-- The writer writes each snapshot whose numbers fit, in the one encoding, and nothing for another. It
does not check `Ok`, which the scan owes. -/
def WriteExact (write : Writer) : Prop :=
  ∀ s b, write s = some b ↔ s.Fits ∧ b = s.encoding

/-- The reader gives `s` for the bytes of `s` alone, and only when `s` is well formed and fits. -/
def ReadExact (read : Reader) : Prop :=
  ∀ b s, read b = .ok s ↔ s.Ok ∧ s.Fits ∧ b = s.encoding

/-- The reader names another version exactly for a file that has one. -/
def ReadVersion (read : Reader) : Prop :=
  ∀ b n, read b = .error (.version n) ↔ OtherVersion n b

/-- The reader names another version of the rules exactly for a file that was made for one. -/
def ReadRules (read : Reader) : Prop :=
  ∀ b n, read b = .error (.rules n) ↔ OtherRules n b

structure Programs where
  write : Writer
  read  : Reader

/-- What the codec of snapshots owes, one constructor for each obligation. -/
inductive Obligation where
  | write_exact
  | read_exact
  | read_version
  | read_rules

def Obligation.Holds (p : Programs) : Obligation → Prop
  | .write_exact  => WriteExact p.write
  | .read_exact   => ReadExact p.read
  | .read_version => ReadVersion p.read
  | .read_rules   => ReadRules p.read

def Correct (p : Programs) : Prop := ∀ o : Obligation, o.Holds p

end Mitos.Snapshot
