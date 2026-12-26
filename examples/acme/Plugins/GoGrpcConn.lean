module

public import Mitos.Core
public import Models.GoGrpcConn
public import Plugins.GoGrpcConn.Uses

public section

/-!
# The GoGrpcConn extractor

The model `Models.GoGrpcConn` looks around each token of a file, often through the whole file. The
extractor gives the same entries in the same order (`run_eq`), in time linear in the file for Go
code whose names and keys have an ordinary length: each entry copies the text of its fields. It goes
through the file a fixed number of times, with no recursion that needs stack for each token or
character:

1. `Shared.Go.readTokens` reads the tokens of the model into an array.
2. `importList` finds the imports. A file that does not import grpc states nothing but its
   `package main`, so it stops here.
3. `File.of` gives the end of the block and the next comma for each token, and `packageNames` the
   names of the packages grpc and os.
4. `File.marks` says for each token in which function it stands, whether it is the argument of a
   `New…Client(…)`, and whether it may set the variable that it names.
5. `File.facts` adds whether its block only reads the variable after it.
6. `File.scan` meets the statements and the uses in order and gives the entries.

Step 2 and `packageNames` are in `GoGrpcConn/Imports.lean`, step 4 in `Functions.lean`, step 5 in
`Reads.lean`, and step 6 in `Dials.lean` (the statement) and `Uses.lean` (the pass).

For each step a theorem says that it gives the model's own answer. Many functions here are one of
the model, over the array and the tables. The comment names it. A theorem named `…_eq` or
`File.Right.…` states that the two agree, for the function itself or for one that uses it.
-/

namespace GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcConn Shared.Go

/-! ## The extractor -/

/-- Everything the file states, in the order of its tokens, as the model says it. -/
def entries (cs : List Char) : List Entry :=
  (List.range (tokens cs).length).flatMap (entriesAt (tokens cs))

/-- What a file with these tokens states, last first. Only one that imports grpc can state more than
its `package main`. -/
def readEntries (a : Array Token) : List Entry :=
  let imports := importList a
  if imports.any (·.2 == grpcPath.toList) then
    let f := File.of a
    let marks := f.marks a.toList 0 0 0 0 ∅ ∅ 0 false false []
    let names := ⟨packageNames a imports grpcPath "grpc", packageNames a imports "os" "os"⟩
    f.scan names (f.facts a.size marks ∅ []) 0 ∅ []
  else cons (mainEntry a 1) []

theorem useAt_none {ts : List Token} (h : importsGrpc ts = false) (u : Nat) :
    useAt ts u = none := by
  have hc (c : Option Stretch) : connection ts c u = none := by
    refine Option.eq_none_iff_forall_ne_some.2 fun e he => ?_
    obtain ⟨a, t, z, -, -, -, -, -, hd, -⟩ := connection_parts he
    have hp := (dials_target hd).2.2.2.2
    simp only [package, names, Bool.and_eq_true, someFrom_iff] at hp
    obtain ⟨⟨-, j, hj⟩, -⟩ := hp
    rw [← Bool.not_eq_true, importsGrpc, someFrom_iff] at h
    exact h ⟨j, hj.1, hj.2.1, hj.2.2.1⟩
  have hs (c : Option Stretch) (b : Bool) : said ts c u b = none := by
    unfold said
    rw [hc, h]
    cases b <;> rfl
  unfold useAt
  rw [hs, hs]
  split
  · rfl
  · split <;> rfl

theorem readEntries_eq (a : Array Token) :
    readEntries a = ((List.range a.toList.length).flatMap (entriesAt a.toList)).reverse := by
  unfold readEntries
  simp only [← importsGrpc_eq]
  cases hi : importsGrpc a.toList
  · have hm : ∀ i, i ≠ 1 → entriesAt a.toList i = [] := by
      intro i h
      simp [entriesAt, useAt_none hi, mainAt, h]
    simp only [Bool.false_eq_true, ite_false, cons_eq, List.append_nil]
    rw [mainEntry_eq]
    rcases hl : a.toList with _ | ⟨t, _ | ⟨u, ts⟩⟩
    · rfl
    · have := hm 0 (by decide)
      rw [hl] at this
      simp [this, mainAt, textAt]
    · rw [hl] at hm hi
      have h1 : entriesAt (t :: u :: ts) 1 = (mainAt (t :: u :: ts) 1).toList := by
        simp [entriesAt, useAt_none hi]
      have hr : ((List.range' 2 ts.length).flatMap (entriesAt (t :: u :: ts))) = [] :=
        List.flatMap_eq_nil_iff.2 fun i hi => hm i (by have := List.mem_range'_1.1 hi; omega)
      rw [List.range_eq_range', List.length_cons, List.length_cons, List.range'_succ,
        List.range'_succ, List.flatMap_cons, List.flatMap_cons, hr, hm 0 (by decide), h1]
      cases mainAt (t :: u :: ts) 1 <;> rfl
  · have hf := File.of_right a
    have hn : (Names.mk (packageNames a (importList a) grpcPath "grpc")
        (packageNames a (importList a) "os" "os")).Right a :=
      ⟨isPackage_eq a grpcPath "grpc", isPackage_eq a "os" "os"⟩
    have h1 := hf.marks a.toList 0 ∅ ∅ 0 false false [] rfl (Closes.zero _ _) (Closes.zero _ _)
      (fun n => by simp) rfl rfl
    have h2 := hf.facts a.size (Nat.le_refl _) ∅ [] (Next.start a.toList)
    have h3 := hf.scan hn hi a.size 0 (Nat.zero_add _) ∅ [] fun x => by
      rw [Std.HashMap.getD_empty]
      exact VarAt.zero _ x
    rw [List.append_nil] at h1 h2 h3
    rw [List.range_eq_range'] at h2 ⊢
    simp only [ite_true]
    exact (congrArg (fun m => (File.of a).scan _ ((File.of a).facts a.size m ∅ []) 0 ∅ []) h1).trans
      ((congrArg (fun l => (File.of a).scan _ l 0 ∅ []) h2).trans h3)

theorem mem_entries {cs : List Char} {e : Entry} : e ∈ entries cs ↔ States cs e := by
  simp only [entries, States, List.mem_flatMap, List.mem_range]

/-- `field` of the model. -/
def fieldOf (name : String) (at' : Stretch) : Mitos.Field :=
  { name := name, span := { start := at'.1, len := size at'.2 0 }, text := String.ofList at'.2 }

theorem fieldOf_eq (name : String) (at' : Stretch) : fieldOf name at' = field name at' := by
  simp only [fieldOf, field, size_eq, Nat.zero_add]

/-- `Entry.observation` of the model. -/
def observation : Entry → Mitos.Observation
  | .connection d x k (some c) u =>
    { type := "grpc.connection"
      fields := [fieldOf "dial" d, fieldOf "conn" x, fieldOf "key" k, fieldOf "constructor" c,
        fieldOf "use" u] }
  | .connection d x k none u =>
    { type := "grpc.connection"
      fields := [fieldOf "dial" d, fieldOf "conn" x, fieldOf "key" k, fieldOf "use" u] }
  | .gap (some c) u =>
    { type := "grpc.connection-gap", fields := [fieldOf "constructor" c, fieldOf "use" u] }
  | .gap none u => { type := "grpc.connection-gap", fields := [fieldOf "use" u] }
  | .main p => { type := "go.main", fields := [fieldOf "package" p] }

theorem observation_eq (e : Entry) : observation e = e.observation := by
  rcases e with ⟨_, _, _, _ | _, _⟩ | ⟨_ | _, _⟩ | _ <;>
    simp only [observation, Entry.observation, fieldOf_eq]

/-- `out` after the observations of `es`, which come last first. -/
def observations : List Entry → List Mitos.Observation → List Mitos.Observation
  | [], out => out
  | e :: es, out => observations es (observation e :: out)

theorem observations_eq (es : List Entry) (out : List Mitos.Observation) :
    observations es out = es.reverse.map Entry.observation ++ out := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih => simp [observations, ih, observation_eq]

def extractor : Mitos.Extractor where
  run s := observations (readEntries (readTokens s.toList)) []

theorem run_eq (s : String) : extractor.run s = (entries s.toList).map Entry.observation := by
  simp only [extractor, observations_eq, readEntries_eq, readTokens_eq, List.reverse_reverse,
    List.append_nil, entries]

theorem mem_run {s : String} {o : Mitos.Observation} :
    o ∈ extractor.run s ↔ ∃ e, States s.toList e ∧ o = e.observation := by
  simp only [run_eq, List.mem_map, mem_entries, eq_comm]

theorem sound : Mitos.SoundWrt model extractor := fun _ _ h => mem_run.1 h

theorem complete : Mitos.CompleteWrt model extractor := fun _ _ h => mem_run.2 h

theorem entriesAt_before {ts : List Token} {i : Nat} :
    (entriesAt ts i).Pairwise fun a b => Mitos.Before types a.observation b.observation := by
  have key (a b : Entry) (ha : useAt ts i = some a) (hb : mainAt ts i = some b) :
      Mitos.Before types a.observation b.observation := by
    intro x hx y hy
    have sa := entriesAt_site (mem_entriesAt.2 (.inl ha))
    have sb := entriesAt_site (mem_entriesAt.2 (.inr hb))
    rw [site_observation] at hx hy
    cases hx
    cases hy
    rw [sa] at sb
    refine ⟨Nat.le_of_eq (congrArg Prod.fst (Option.some.inj sb)), fun h => ?_⟩
    have := isMain_eq _ _ h
    obtain ⟨_, -, rfl⟩ := mainAt_parts hb
    rw [useAt_isMain ha] at this
    cases this
  unfold entriesAt
  cases ha : useAt ts i <;> cases hb : mainAt ts i <;> simp
  exact key _ _ ha hb

theorem anchored : Mitos.Anchored model extractor := by
  intro s
  refine ⟨fun o ho => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_run.1 ho
    exact ⟨conforms e, states_read he⟩
  · simp only [run_eq, entries, List.pairwise_map, List.pairwise_flatMap]
    refine ⟨fun i _ => entriesAt_before, List.pairwise_lt_range.imp fun {i j} hij a ha b hb => ?_⟩
    refine Mitos.Before.of_lt fun x hx y hy => ?_
    have hx' := (site_observation a).symm.trans hx
    have hy' := (site_observation b).symm.trans hy
    cases hx'
    cases hy'
    obtain ⟨t, ht, ha⟩ := Option.map_eq_some_iff.1 (entriesAt_site ha)
    obtain ⟨u, hu, hb⟩ := Option.map_eq_some_iff.1 (entriesAt_site hb)
    rw [← ha, ← hb]
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    exact List.pairwise_iff_getElem.1 (tokens_sorted s.toList) i j li lj hij

end GoGrpcConn
