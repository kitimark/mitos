module

public import Lean.Data.Json

@[expose] public section

/-!
Accounting for one attempt, after local normalization and deduplication.
An unavailable counter is represented by an explicit null. No journal fields,
provider names or credentials enter the comparison harness.
-/
namespace Bench.Usage

structure Call where
  output : Option Nat
  cacheRead : Option Nat

def total (rows : List Call) (counter : Call → Option Nat) : Option Nat :=
  if none ∈ rows.map counter then none else some (rows.filterMap counter).sum

theorem total_exact (rows : List Call) (counter : Call → Option Nat) (n : Nat) :
    total rows counter = some n ↔
      (∀ r ∈ rows, counter r ≠ none) ∧ (rows.filterMap counter).sum = n := by
  simp [total, List.mem_map]

theorem total_unknown (rows : List Call) (counter : Call → Option Nat) :
    total rows counter = none ↔ ∃ r ∈ rows, counter r = none := by
  simp [total, List.mem_map]

theorem total_perm {xs ys : List Call} (h : xs.Perm ys) (counter : Call → Option Nat) :
    total xs counter = total ys counter := by
  unfold total
  simp only [(h.map counter).mem_iff, (h.filterMap counter).sum_nat]

def combined (rows : List Call) : Option Nat := do
  return (← total rows Call.output) + (← total rows Call.cacheRead)

theorem combined_exact (rows : List Call) {a b : Nat}
    (ha : total rows Call.output = some a) (hb : total rows Call.cacheRead = some b) :
    combined rows = some (a + b) := by
  simp [combined, ha, hb]

theorem combined_unknown (rows : List Call) :
    combined rows = none ↔ ∃ r ∈ rows, r.output = none ∨ r.cacheRead = none := by
  simp only [and_or_left, exists_or, ← total_unknown]
  unfold combined
  cases total rows Call.output <;> cases total rows Call.cacheRead <;> simp

open Lean

def report (rows : List Call) : Json :=
  Json.mkObj [("calls", toJson rows.length), ("output_tokens", toJson (total rows Call.output)),
    ("cache_read_tokens", toJson (total rows Call.cacheRead)), ("tokens", toJson (combined rows))]

theorem report_perm {xs ys : List Call} (h : xs.Perm ys) : report xs = report ys := by
  simp only [report, combined, h.length_eq, total_perm h]

open Std.Internal.Parsec Std.Internal.Parsec.String

/-- Read a JSON integer before exponent normalization. Even 1e0 is a float to
the Python helper. A minus sign is legal only on zero. -/
def field : Parser (String × Option Nat) := do
  ws
  skipChar '"'
  let key ← Json.Parser.str
  ws
  skipChar ':'
  ws
  if (← peek!) == 'n' then
    skipString "null"
    return (key, none)
  let sign ← Json.Parser.numSign
  let n ← Json.Parser.nat
  if sign < 0 && n != 0 then fail "negative counter"
  return (key, some n)

def row : Parser Call := do
  ws
  skipChar '{'
  let (k, a) ← field
  ws
  skipChar ','
  let (l, b) ← field
  ws
  skipChar '}'
  ws
  eof
  match k, l with
  | "output_tokens", "cache_read_tokens" => return ⟨a, b⟩
  | "cache_read_tokens", "output_tokens" => return ⟨b, a⟩
  | _, _ => fail "expected output_tokens and cache_read_tokens"

def finish : Except String (List Call) → Except String Json
  | .error e => .error e
  | .ok [] => .error "no calls supplied"
  | .ok rows => .ok (report rows)

theorem finish_success (attempt : Except String (List Call)) (j : Json) :
    finish attempt = .ok j ↔
      ∃ rows, attempt = .ok rows ∧ rows ≠ [] ∧ report rows = j := by
  cases attempt with
  | error => simp [finish]
  | ok rows => cases rows <;> simp [finish]

def summarize (input : String) : Except String Json :=
  let lines := (input.splitOn "\n").filter (!·.trimAscii.isEmpty)
  finish (lines.mapM (Parser.run row))

end Bench.Usage
