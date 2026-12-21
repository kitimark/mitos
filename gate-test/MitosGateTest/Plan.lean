module

public import MitosGate.IndexMod
import all MitosGate.IndexMod
import Mathlib.Data.List.Basic

@[expose] public section

/-!
The driver's command line and the suites a run selects. `--shard k/n` takes every suite whose
position in the sorted list is `k` modulo `n`, as `mitos-gate suites verify` expects the rows of
shard `k` to be.
-/

namespace MitosGateTest.Plan

open MitosGate.IndexMod

structure Options where
  list : Bool := false
  suites : List String := []
  shard : Option Shard := none
  jobs : Option Nat := none
  recordDir : Option String := none
  deriving DecidableEq, Repr

def usage : String :=
  "usage: lake test -- [--list] [--suite NAME]... [--shard k/n] [--jobs N] [--record-dir DIR]"

def parseGo : List String → Options → Except String Options
  | [], o => .ok o
  | "--list" :: rest, o =>
    if o.list then .error "--list is given twice" else parseGo rest { o with list := true }
  | "--suite" :: v :: rest, o =>
    if v.isEmpty then .error "--suite needs a name" else parseGo rest { o with suites := o.suites ++ [v] }
  | "--shard" :: v :: rest, o =>
    if o.shard.isSome then .error "--shard is given twice"
    else match Shard.parse v with
      | some s => parseGo rest { o with shard := some s }
      | none => .error s!"--shard {v} must be k/n with 0 <= k < n"
  | "--jobs" :: v :: rest, o =>
    if o.jobs.isSome then .error "--jobs is given twice"
    else match parseCanonNat v with
      | some n => if n == 0 then .error "--jobs must be a positive integer"
        else parseGo rest { o with jobs := some n }
      | none => .error s!"--jobs {v} must be a positive integer"
  | "--record-dir" :: v :: rest, o =>
    if o.recordDir.isSome then .error "--record-dir is given twice"
    else if v.isEmpty then .error "--record-dir must be non-empty"
    else parseGo rest { o with recordDir := some v }
  | a :: _, _ => .error s!"unknown or incomplete option {a}"

def parseArgs (args : List String) : Except String Options := parseGo args {}

/-- The whole list, as one shard. -/
def allShard : Shard := ⟨1, 0, by decide, by decide⟩

/-- The suites a run executes: those `pick` keeps, then the shard's share by position. -/
def selectSuites {α : Type} (xs : List α) (pick : α → Bool) (s : Shard) : List α :=
  byMod (xs.filter pick) s.modulus s.residue

/-- The `n` shards of a selection together hold each picked suite exactly as often as the
selection does: their concatenation is a permutation of it. So no suite is run twice or left out
when every shard runs. -/
theorem selectSuites_shard_partition {α : Type} (xs : List α) (pick : α → Bool) {n : Nat}
    (hn : 0 < n) :
    ((List.range n).flatMap fun k =>
        if hk : k < n then selectSuites xs pick ⟨n, k, hn, hk⟩ else []).Perm (xs.filter pick) := by
  have h : ((List.range n).flatMap fun k =>
        if hk : k < n then selectSuites xs pick ⟨n, k, hn, hk⟩ else []) =
      (List.range n).flatMap (byMod (xs.filter pick) n) :=
    List.flatMap_congr fun k hk => by simp [List.mem_range.mp hk, selectSuites]
  rw [h]
  exact byMod_join_perm (xs.filter pick) hn

private def decExcept [DecidableEq ε] [DecidableEq α] : (a b : Except ε α) → Decidable (a = b)
  | .ok a, .ok b =>
    if h : a = b then isTrue (congrArg Except.ok h) else isFalse (fun he => h (Except.ok.inj he))
  | .error a, .error b =>
    if h : a = b then isTrue (congrArg Except.error h) else isFalse (fun he => h (Except.error.inj he))
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

@[no_expose]
local instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := decExcept

namespace Fixture

theorem ciArgs :
    parseArgs ["--jobs", "4", "--shard", "0/1", "--record-dir", "/tmp/lean-tests-0"] =
      .ok { jobs := some 4, shard := Shard.mk? 1 0, recordDir := some "/tmp/lean-tests-0" } := by
  decide

theorem noArgs : parseArgs [] = .ok {} := by decide

theorem suitesKeepOrder :
    parseArgs ["--suite", "B", "--list", "--suite", "A"] =
      .ok { list := true, suites := ["B", "A"] } := by
  decide

theorem rejectsZeroJobs : parseArgs ["--jobs", "0"] = .error "--jobs must be a positive integer" := by
  decide

theorem rejectsBadShard : parseArgs ["--shard", "1/1"] = .error "--shard 1/1 must be k/n with 0 <= k < n" := by
  decide

theorem rejectsTwoShards :
    parseArgs ["--shard", "0/2", "--shard", "1/2"] = .error "--shard is given twice" := by
  decide

theorem rejectsDanglingFlag :
    parseArgs ["--record-dir"] = .error "unknown or incomplete option --record-dir" := by
  decide

theorem rejectsPositional : parseArgs ["extra"] = .error "unknown or incomplete option extra" := by
  decide

theorem shardTakesEveryNth :
    selectSuites [0, 1, 2, 3, 4] (fun _ => true) ⟨2, 1, by decide, by decide⟩ = [1, 3] := by
  decide

theorem pickBeforeShard :
    selectSuites [0, 1, 2, 3, 4] (· != 1) ⟨2, 1, by decide, by decide⟩ = [2, 4] := by
  decide

end Fixture

end MitosGateTest.Plan
