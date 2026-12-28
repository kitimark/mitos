module

public import Mitos.Core
public import Plugins.GoGrpcClient.Callers

public section

/-!
# The gRPC client calls of a Go file

The model reads a file as a list of tokens and answers each question by walking that list from its
start, for each position. This plugin gives the same answers in one pass over the text and a few
over the tokens:

1. `Shared.Go.readTokens` reads the tokens into an array, with loops that keep no stack.
2. `index` walks the array a fixed number of times. It finds where the block at each position ends,
   what follows each name, and which names an import cannot have.
3. `callersLoop` follows the variable of each `New…Client` once, from use to use, and notes the
   methods called on it. A method that two constructors reach has no caller.
4. `emitLoop` writes what stands at each position, from the last to the first.

Step 2 is in `GoGrpcClient/Index.lean`, step 3 in `Callers.lean`, and what both ask of the index in
`Questions.lean`.

`run_eq` says that `run` is the model's list (`spec`), entry by entry and in order. The three
obligations follow from it.

The walk of `callersLoop` stops at the first use that does more than read the variable. In code that
Go accepts, a second `x :=` in the same block is such a use, so the walks do not overlap.
-/

namespace GoGrpcClient

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcClient
open Shared.Go (readTokens readTokens_eq size size_eq)

/-! ## The observations -/

def fieldOf (name : String) (s : Stretch) : Mitos.Field :=
  { name := name, span := { start := s.1, len := size s.2 0 }, text := String.ofList s.2 }

def observe : Entry → Mitos.Observation
  | .call none q n m =>
    { type := "grpc.client-call"
      fields := [fieldOf "package" q, fieldOf "constructor" n, fieldOf "method" m] }
  | .call (some (x, r)) q n m =>
    { type := "grpc.client-call"
      fields := [fieldOf "client" x, fieldOf "package" q, fieldOf "constructor" n,
        fieldOf "receiver" r, fieldOf "method" m] }
  | .gap n => { type := "grpc.client-gap", fields := [fieldOf "constructor" n] }
  | .raw none c => { type := "grpc.raw-call", fields := [fieldOf "call" c] }
  | .raw (some r) c =>
    { type := "grpc.raw-call", fields := [fieldOf "receiver" r, fieldOf "call" c] }

def push (e : Option Entry) (out : List Mitos.Observation) : List Mitos.Observation :=
  match e with
  | some e => observe e :: out
  | none => out

/-- From the last position to the first. -/
def emitLoop (x : Index) (s : Callers) (served : Std.HashSet Nat) :
    Nat → List Mitos.Observation → List Mitos.Observation
  | 0, out => out
  | i + 1, out =>
    emitLoop x s served i
      (push (callFast x s i) (push (gapFast x served i) (push (rawFast x i) out)))

def run (s : String) : List Mitos.Observation :=
  let x := index (readTokens s.toList)
  let callers := callersLoop x x.toks.size Std.HashMap.emptyWithCapacity
  let served := servedLoop x callers x.toks.size Std.HashSet.emptyWithCapacity
  emitLoop x callers served x.toks.size []

theorem fieldOf_eq (name : String) (s : Stretch) : fieldOf name s = field name s := by
  rw [fieldOf, field, size_eq, Nat.zero_add]

theorem observe_eq (e : Entry) : observe e = e.observation := by
  rcases e with ⟨_ | ⟨_, _⟩, _, _, _⟩ | _ | ⟨_ | _, _⟩ <;>
    simp only [observe, Entry.observation, fieldOf_eq]

theorem push_eq (e : Option Entry) (out : List Mitos.Observation) :
    push e out = e.toList.map Entry.observation ++ out := by
  cases e with
  | none => rfl
  | some e => rw [push, observe_eq]; rfl

theorem emitLoop_eq {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) {served : Std.HashSet Nat}
    (hv : ∀ c, c ∈ served ↔ ∃ m < ts.length, caller ts m = some c) (n : Nat)
    (out : List Mitos.Observation) :
    emitLoop x s served n out =
      ((List.range n).flatMap (entriesAt ts)).map Entry.observation ++ out := by
  induction n generalizing out with
  | zero => simp [emitLoop]
  | succ n ih =>
    rw [emitLoop, ih, callFast_eq h hs, gapFast_eq h hv, rawFast_eq h, push_eq, push_eq, push_eq]
    simp [List.range_succ, entriesAt]

/-! ## What the model states, in order -/

/-- What the model states, position by position. -/
def spec (s : List Char) : List Mitos.Observation :=
  ((List.range (tokens s).length).flatMap (entriesAt (tokens s))).map Entry.observation

theorem mem_spec {s : String} {o : Mitos.Observation} : o ∈ spec s.toList ↔ model.Holds s o := by
  simp only [spec, model, States, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]

theorem site_start {ts : List Token} {i : Nat} {e : Entry} (h : e ∈ entriesAt ts i) :
    ∃ t, ts[i]? = some t ∧ e.site.1 = t.start := by
  obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 (entriesAt_site h)
  exact ⟨t, ht, by rw [← h]⟩

theorem before_same {ts : List Token} {i : Nat} :
    (entriesAt ts i).Pairwise
      fun a b => Mitos.Before types a.observation b.observation := by
  have key : ∀ a ∈ entriesAt ts i, ∀ b ∈ entriesAt ts i, a.typeName ≠ b.typeName →
      Mitos.Before types a.observation b.observation := by
    intro a ha b hb ht x hx y hy
    obtain ⟨t, h1, h2⟩ := site_start ha
    obtain ⟨u, h3, h4⟩ := site_start hb
    rw [h1] at h3
    cases h3
    rw [site_observation, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    refine ⟨by simp [h2, h4], fun h => absurd h ?_⟩
    simpa only [observation_type] using ht
  refine List.Pairwise.imp_of_mem (R := fun a b => a.typeName ≠ b.typeName)
    (fun ha hb h => key _ ha _ hb h) ?_
  have hc : ∀ e ∈ (callAt ts i).toList, e.typeName = "grpc.client-call" := by
    intro e he
    obtain ⟨_, _, _, _, _, -, -, -, -, rfl, -⟩ := callAt_parts (Option.mem_toList.1 he)
    rfl
  have hg : ∀ e ∈ (gapAt ts i).toList, e.typeName = "grpc.client-gap" := by
    intro e he
    obtain ⟨_, -, rfl⟩ := gapAt_parts (Option.mem_toList.1 he)
    rfl
  have hr : ∀ e ∈ (rawAt ts i).toList, e.typeName = "grpc.raw-call" := by
    intro e he
    obtain ⟨_, _, -, rfl, -⟩ := rawAt_parts (Option.mem_toList.1 he)
    rfl
  have one (o : Option Entry) : o.toList.Pairwise fun a b => a.typeName ≠ b.typeName := by
    cases o <;> simp
  unfold entriesAt
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨one _, one _, ?_⟩, one _, ?_⟩
  · intro a ha b hb
    rw [hc a ha, hg b hb]
    decide
  · intro a ha b hb
    rw [hr b hb]
    rcases List.mem_append.1 ha with ha | ha
    · rw [hc a ha]; decide
    · rw [hg a ha]; decide

theorem before_later {cs : List Char} {i j : Nat} {a b : Entry} (hij : i < j)
    (ha : a ∈ entriesAt (tokens cs) i) (hb : b ∈ entriesAt (tokens cs) j) :
    Mitos.Before types a.observation b.observation := by
  obtain ⟨t, h1, h2⟩ := site_start ha
  obtain ⟨u, h3, h4⟩ := site_start hb
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 h3
  have := List.pairwise_iff_getElem.1 (tokens_sorted cs) i j li lj hij
  refine Mitos.Before.of_lt fun x hx y hy => ?_
  rw [site_observation, Option.mem_def, Option.some.injEq] at hx hy
  subst hx hy
  simpa only [h2, h4] using this

theorem spec_anchored (s : String) :
    (∀ o ∈ spec s.toList, Mitos.Conforms types o ∧ Mitos.FieldsRead s o) ∧
      (spec s.toList).Pairwise (Mitos.Before types) := by
  constructor
  · intro o ho
    obtain ⟨e, he, rfl⟩ := mem_spec.1 ho
    exact ⟨conforms e, states_read he⟩
  · unfold spec
    rw [List.pairwise_map, List.pairwise_flatMap]
    refine ⟨fun i _ => before_same, ?_⟩
    exact List.pairwise_lt_range.imp fun hij a ha b hb => before_later hij ha hb

theorem run_eq (s : String) : run s = spec s.toList := by
  have h := index_ok (readTokens s.toList)
  rw [readTokens_eq] at h
  have hc := callers_ok h
  unfold run spec
  simp only
  rw [h.size_eq] at hc ⊢
  rw [emitLoop_eq h hc (fun c => ?_), List.append_nil]
  rw [servedLoop_spec h hc]
  simp

def extractor : Mitos.Extractor := ⟨run⟩

theorem anchored : Mitos.Anchored model extractor := fun s => by
  change (∀ o ∈ run s, _) ∧ (run s).Pairwise _
  rw [run_eq]
  exact spec_anchored s

theorem sound : Mitos.SoundWrt model extractor := fun s o h => by
  change o ∈ run s at h
  rw [run_eq] at h
  exact mem_spec.1 h

theorem complete : Mitos.CompleteWrt model extractor := fun s o h => by
  change o ∈ run s
  rw [run_eq]
  exact mem_spec.2 h

end GoGrpcClient
