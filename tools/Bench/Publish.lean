module

import Bench.Compare
meta import Bench.Compare

/-! The publisher trusts the request supplied by the main checkout. The artifact
is a closed projection of a local comparison. No verdict, log or prose crosses
the boundary. Recompute the decision and require the exact canonical bytes. -/

namespace Bench.Publish

open Bench.Compare
open Lean (Json toJson)

structure Request where
  pr : Nat
  comment : Nat
  run : Nat
  base : String
  head : String

def Request.plan (q : Request) : Plan := ⟨q.base, q.head, false, false⟩

def receipt (q : Request) (rows : List Row) : String :=
  (Json.mkObj [("schema", toJson "mitos-bench-result/1"), ("repository", toJson "kitimark/mitos"),
    ("pr", toJson q.pr), ("comment", toJson q.comment), ("run", toJson q.run),
    ("attempt", toJson 1), ("profile", toJson "sample"), ("request", toJson q.plan),
    ("plugins", toJson plugins), ("rows", toJson rows)]).compress

def bounded (r : Row) : Bool :=
  r.wallMs ≤ 600000 && r.programSha256.length == 64 &&
    r.programSha256.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def acceptable (q : Request) (rows : List Row) : Bool :=
  complete q.plan rows && rows.all bounded && rows.all fun a =>
    rows.all fun b => a.job.side != b.job.side || a.programSha256 == b.programSha256

def unpack (q : Request) (raw : String) : Option (List Row) := do
  let obj ← (Json.parse raw).toOption
  let rows ← (obj.getObjValAs? (List Row) "rows").toOption
  if acceptable q rows && raw == receipt q rows then some rows else none

theorem unpack_sound {q : Request} {raw : String} {rows : List Row}
    (h : unpack q raw = some rows) :
    raw = receipt q rows ∧ rows.map (·.job) = schedule q.plan ∧
    (∀ r ∈ rows, valid false r ∧ bounded r) ∧
    (∀ a ∈ rows, ∀ b ∈ rows, a.evidence = b.evidence) ∧
    (∀ a ∈ rows, ∀ b ∈ rows, a.job.side = b.job.side → a.programSha256 = b.programSha256) := by
  simp only [unpack, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, rs, _, hs⟩ := h
  split at hs
  · cases hs
    rename_i ok
    simp only [acceptable, complete, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    refine ⟨ok.2, ok.1.1.1.1.1, fun r hr => ⟨ok.1.1.1.1.2 r hr, ok.1.1.2 r hr⟩,
      agree_iff.1 ok.1.1.1.2, ?_⟩
    intro a ha b hb eq
    simpa [eq] using ok.1.2 a ha b hb
  · contradiction

/-- The worker reads its own verbose comparison. Verify its provenance and
verdict here, then omit all but the fields used in the independent replay. -/
def pack (q : Request) (obj : Json) : Option String := do
  let rows ← (obj.getObjValAs? (List Row) "rows").toOption
  let p ← (obj.getObjVal? "plan").toOption
  if (obj.getObjVal? "schema").toOption == some (toJson "mitos-bench/1") &&
      (obj.getObjVal? "harness").toOption == some (toJson q.base) &&
      (p.getObjVal? "profile").toOption == some (toJson "sample") &&
      (p.getObjVal? "request").toOption == some (toJson q.plan) &&
      (p.getObjVal? "plugins").toOption == some (toJson plugins) &&
      acceptable q rows && (obj.getObjVal? "summary").toOption == some (summary q.plan rows)
    then some (receipt q rows) else none

theorem pack_sound {q : Request} {obj : Json} {raw : String}
    (h : pack q obj = some raw) :
    ∃ rows p, raw = receipt q rows ∧ acceptable q rows ∧ (obj.getObjVal? "plan").toOption = some p ∧
      (p.getObjVal? "plugins").toOption == some (toJson plugins) ∧
      (obj.getObjVal? "summary").toOption == some (summary q.plan rows) := by
  simp only [pack, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rows, _, p, hp, hs⟩ := h
  split at hs
  · cases hs
    rename_i ok
    simp only [Bool.and_eq_true] at ok
    exact ⟨rows, p, rfl, ok.1.2, hp, ok.1.1.2, ok.2⟩
  · contradiction

def timing (xs : List Nat) : String :=
  let sorted := xs.mergeSort
  s!"{sorted[xs.length / 2]?.getD 0} ms ({sorted.head?.getD 0}–{sorted.getLast?.getD 0})"

def report (q : Request) (raw : String) : Option String := do
  let rows ← unpack q raw
  let ts := pairs rows
  let verdict := if gain q.plan rows then "repeatable" else "inconclusive"
  return "All 14 scans gave the same snapshot and answers, with the reference counts. Each median and range covers five first scans.\n\n" ++
    s!"- Base {timing (ts.map (·.baseMs))}\n- Head {timing (ts.map (·.headMs))}\n\n" ++
    s!"First scans were {trend ts}. Speedup is {verdict}."

theorem report_requires_receipt {q : Request} {raw text : String} (h : report q raw = some text) :
    ∃ rows, raw = receipt q rows ∧ rows.map (·.job) = schedule q.plan := by
  simp only [report, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rows, ok, _⟩ := h
  exact ⟨rows, (unpack_sound ok).1, (unpack_sound ok).2.1⟩

end Bench.Publish

open Bench.Publish

-- IO glue. Only rechecked request fields are on argv. Read data as bytes to
-- preserve even trailing whitespace when comparing the canonical receipt.
public def main (args : List String) : IO UInt32 := do
  let [mode, pr, comment, run, base, head, path] := args | return 2
  let some n := pr.toNat? | return 2
  let some c := comment.toNat? | return 2
  let some r := run.toNat? | return 2
  unless n > 0 && c > 0 && r > 0 && Bench.Compare.revision base && Bench.Compare.revision head do
    return 2
  let q : Request := ⟨n, c, r, base, head⟩
  let some raw := String.fromUTF8? (← IO.FS.readBinFile path) | return 1
  let result := match mode with
    | "pack" => (Lean.Json.parse raw).toOption.bind (pack q)
    | "report" => report q raw
    | _ => none
  let some out := result | return 1
  IO.print out
  return 0
