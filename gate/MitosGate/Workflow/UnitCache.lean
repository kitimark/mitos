module

public import MitosGate.CodeAudit
public import MitosGate.Workflow.UnitCache.Encode
meta import MitosGate.Workflow.UnitCache.Encode
public import Batteries.Data.List.Lemmas
public import Mathlib.Data.Set.Function

@[expose] public section

/-!
When CI may take a unit's earlier pass instead of running it. A unit is a test suite, a cheat case,
a plugin, a scorecard fixture or a whole check. Its key is the SHA-256 of what it is and of everything it depends on, to
any depth, so a pass that `main` stored under that key was a pass on the same files.

`Workflow.UnitSkip` says which units CI skips by it. `UnitCache.Read` reads a checkout.

`gate_eq_full` rests on these assumptions, which are its hypotheses or a field:
* `Check.sees`: a unit's verdict depends only on what it declares.
* `Honest`: the ledger holds only keys stored after a pass.
* `uniq`: no two units share a name.
* `sub`: `all` holds the units of this run and every unit that a receipt is for, so a ledger may keep
  the receipts of a unit that was renamed or removed.
* `Set.InjOn sha (texts ..)`: SHA-256 gives no two texts that CI hashed the same digest. No hash
  of bounded length is injective on every text, so the assumption names the ones it needs.
-/

namespace MitosGate.Workflow.UnitCache

open CodeAudit

/-- One file or unit: its Git mode, its text, and the names it depends on. -/
structure Node where
  mode : String
  text : String
  deps : List String
  deriving DecidableEq, Repr

/-- The name of the node that is a file's text alone. No tracked path starts with a slash. -/
def textOf (path : String) : String := "/text/" ++ path

/-- What the checkout holds under each name. -/
abbrev Repo := String → Option Node

/-- What `m` depends on directly. -/
def deps (r : Repo) (m : String) : Array String := ((r m).elim [] (·.deps)).toArray

/-- `x` is `m`, or something that `m` depends on: the audits' relation, Mathlib's `ReflTransGen`. -/
abbrev Reach (r : Repo) (m x : String) : Prop := Reached (deps r) #[m] x

/-- What a key stands for: the name, then every node it reaches, itself included. -/
abbrev Input := String × List (String × Node)

/-- The input of `m`. A missing file gives none. `n` bounds the search and only has to be large enough
(`input_isSome_iff`). A cycle gives an input like any other: no unit with one passes, so none has a
receipt. -/
def input (n : Nat) (r : Repo) (m : String) : Option Input := do
  let names ← closure (deps r) #[m] n
  return (m, ← names.toList.mapM fun x => (r x).map (x, ·))

/-- The text that is hashed. -/
def encode : Input → String :=
  Encode.pair Encode.str <| Encode.list <| Encode.pair Encode.str fun x =>
    Encode.pair Encode.str (Encode.pair Encode.str (Encode.list Encode.str)) (x.mode, x.text, x.deps)

/-- **Different inputs give different texts.** -/
theorem encode_injective : Function.Injective encode := by
  open Encode in
  refine (pair_decodes str_decodes (list_decodes (pair_decodes str_decodes ?_))).injective
  intro ⟨m, x, d⟩ ⟨m', x', d'⟩ s t h
  obtain ⟨e, h⟩ := pair_decodes str_decodes (pair_decodes str_decodes (list_decodes str_decodes)) _ _ s t h
  simp_all

def key (sha : String → String) (n : Nat) (r : Repo) (m : String) : Option String :=
  (input n r m).map fun i => sha (encode i)

theorem input_eq_some {i : Input} : input n r m = some i ↔
    ∃ names, closure (deps r) #[m] n = some names ∧ i.1 = m ∧
      names.toList.mapM (fun x => (r x).map (x, ·)) = some i.2 := by
  simp only [input, bind, pure, Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨a, h, l, hl, rfl⟩; exact ⟨a, h, rfl, hl⟩
  · rintro ⟨a, h, rfl, hl⟩; exact ⟨a, h, _, hl, rfl⟩

/-- **An input holds exactly what the node reaches**, with what the checkout holds there. -/
theorem mem_input {i : Input} (hi : input n r m = some i) (x : String) (p : Node) :
    (x, p) ∈ i.2 ↔ Reach r m x ∧ r x = some p := by
  obtain ⟨names, hc, -, hl⟩ := input_eq_some.mp hi
  rw [List.mapM_eq_some_iff_forall₂] at hl
  rw [Reach, ← mem_closure_iff hc x, ← Array.mem_toList_iff]
  generalize names.toList = l at hl
  generalize i.2 = entries at hl
  clear hc hi
  induction hl with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [List.mem_cons, ih, Prod.mk.injEq]
    grind

theorem input_isSome_of_reach {i : Input} (hi : input n r m = some i) (hx : Reach r m x) :
    ∃ p, r x = some p := by
  obtain ⟨names, hc, -, hl⟩ := input_eq_some.mp hi
  obtain ⟨b, hb⟩ := List.exists_mapM_eq_some_iff.mp ⟨_, hl⟩ x (by simpa using (mem_closure_iff hc x).mpr hx)
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨p, hp⟩

/-- **Equal inputs, equal files.** No assumption about the hash. -/
theorem input_sound {i : Input} (a : input n r m = some i) (b : input n' r' m' = some i) :
    ∀ x, Reach r m x → r x = r' x := by
  intro x hx
  obtain ⟨p, hp⟩ := input_isSome_of_reach a hx
  rw [hp, ((mem_input b x p).mp ((mem_input a x p).mpr ⟨hx, hp⟩)).2]

/-- The search reads only what it reaches. -/
theorem closureLoop_congr {next next' : String → Array String} {roots : Array String}
    (same : ∀ a, Reached next roots a → next a = next' a) (pending : Array String) (cursor : Nat)
    (seen : Std.HashSet String) (order : Array String) (fuel : Nat)
    (ok : ∀ a ∈ pending, Reached next roots a) :
    closureLoop next pending cursor seen order fuel =
      closureLoop next' pending cursor seen order fuel := by
  fun_induction closureLoop next pending cursor seen order fuel with
  | case1 pending cursor seen order fuel hlt x hs ih =>
    rw [ih ok]; conv_rhs => rw [closureLoop]
    simp only [x] at hs
    simp [hlt, hs]
  | case2 pending cursor seen order fuel hlt x hs new hnew ih =>
    have e := same _ (ok _ (Array.getElem_mem hlt))
    rw [ih ok]; conv_rhs => rw [closureLoop]
    simp only [x, new, e] at hs hnew
    simp [hlt, x, hs, hnew]
  | case3 pending cursor seen order hlt x hs new hnew =>
    have e := same _ (ok _ (Array.getElem_mem hlt))
    simp only [x, new, e] at hs hnew
    rw [closureLoop]; simp [hlt, hs, hnew]
  | case4 pending cursor seen order hlt x hs new hnew fuel ih =>
    have hr := ok _ (Array.getElem_mem hlt)
    have e := same _ hr
    rw [ih (fun a ha => (Array.mem_append.mp ha).elim (ok a) hr.step)]
    conv_rhs => rw [closureLoop]
    simp only [x, new, e] at hs hnew
    simp [hlt, x, new, hs, hnew, e]
  | case5 pending cursor seen order fuel hge => rw [closureLoop]; simp [hge]

theorem closure_congr {next next' : String → Array String} {roots : Array String}
    (same : ∀ a, Reached next roots a → next a = next' a) :
    closure next roots n = closure next' roots n :=
  closureLoop_congr same _ _ _ _ _ fun a ha => ⟨a, ha, .refl⟩

theorem mapM_congr {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all [List.mapM_cons]

/-- **A node keeps its input when nothing it reaches changed.** -/
theorem unrelated_keeps (same : ∀ x, Reach r m x → r x = r' x) : input n r m = input n r' m := by
  have hc : closure (deps r) #[m] n = closure (deps r') #[m] n :=
    closure_congr fun a ha => by simp only [deps, same a ha]
  unfold input
  rw [← hc]
  cases e : closure (deps r) #[m] n with
  | none => rfl
  | some names =>
    have : names.toList.mapM (fun x => (r x).map (x, ·)) =
        names.toList.mapM (fun x => (r' x).map (x, ·)) :=
      mapM_congr fun x hx => by
        rw [same x ((mem_closure_iff e x).mp (by simpa using hx))]
    simp [this]

/-- **A key is missing only when a file is.** `univ` lists the files, and the fuel is their number. -/
theorem input_isSome_iff {univ : List String} (hu : ∀ a, (r a).isSome → a ∈ univ)
    (hn : univ.length ≤ n) : (input n r m).isSome ↔ ∀ x, Reach r m x → (r x).isSome := by
  obtain ⟨names, hc⟩ := Option.isSome_iff_exists.mp <|
    closure_isSome (next := deps r) (univ := univ) (fun a ha => hu a (by
      cases h : r a with
      | none => simp [deps, h] at ha
      | some => rfl)) #[m] hn
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨p, hp⟩ := input_isSome_of_reach hi hx
    simp [hp]
  · intro h
    have : (names.toList.mapM fun x => (r x).map (x, ·)).isSome := by
      rw [List.isSome_mapM]
      intro x hx
      simpa using h x ((mem_closure_iff hc x).mp (by simpa using hx))
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp this
    exact Option.isSome_iff_exists.mpr ⟨(m, l), input_eq_some.mpr ⟨names, hc, rfl, hl⟩⟩

/-- **Same input exactly when nothing it reaches changed.** -/
theorem input_eq_iff {i : Input} (hi : input n r m = some i) :
    input n r' m = some i ↔ ∀ x, Reach r m x → r x = r' x :=
  ⟨input_sound hi, fun same => unrelated_keeps same ▸ hi⟩

/-- **Equal keys, equal files**, when SHA-256 tells the two texts apart. -/
theorem key_sound (a : key sha n r m = some k) (b : key sha n' r' m' = some k)
    (inj : ∀ i i', input n r m = some i → input n' r' m' = some i' →
      sha (encode i) = sha (encode i') → encode i = encode i') :
    ∀ x, Reach r m x → r x = r' x := by
  obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨i', hi', e'⟩ := Option.map_eq_some_iff.mp b
  obtain rfl := encode_injective (inj i i' hi hi' (e.trans e'.symm))
  exact input_sound hi hi'

/-- A unit. `sees` is what CI enforces by removing every other file. -/
structure Check where
  node : String
  body : Repo → Bool
  sees : ∀ r r', (∀ x, Reach r node x → r x = r' x) → body r = body r'

/-- The texts that CI hashed: each unit's, on each checkout of `runs`. -/
def texts (runs : Set Repo) (cs : List Check) : Set String :=
  {t | ∃ r ∈ runs, ∃ c ∈ cs, ∃ n i, input n r c.node = some i ∧ encode i = t}

def hit (sha : String → String) (n : Nat) (ledger : List String) (r : Repo) (c : Check) : Bool :=
  (key sha n r c.node).any ledger.contains

def gate (sha : String → String) (n : Nat) (ledger : List String) (cs : List Check) (r : Repo) : Bool :=
  (cs.filter fun c => !hit sha n ledger r c).all (·.body r)

def full (cs : List Check) (r : Repo) : Bool := cs.all (·.body r)

/-- Every key in the ledger was stored after a unit passed on a checkout of `runs`. -/
def Honest (sha : String → String) (runs : Set Repo) (ledger : List String) (cs : List Check) : Prop :=
  ∀ k ∈ ledger, ∃ c ∈ cs, ∃ r ∈ runs, ∃ n, key sha n r c.node = some k ∧ c.body r = true

/-- **The cached gate and the full run give the same verdict.** `cs` are the units of this run. -/
theorem gate_eq_full (sub : cs ⊆ all) (inj : Set.InjOn sha (texts runs all))
    (ok : Honest sha runs ledger all) (uniq : ∀ a ∈ all, ∀ b ∈ all, a.node = b.node → a = b)
    (hr : r ∈ runs) :
    gate sha n ledger cs r = full cs r := by
  rw [Bool.eq_iff_iff]
  simp only [gate, full, List.all_eq_true, List.mem_filter, Bool.not_eq_true', and_imp]
  refine ⟨fun g c hc => ?_, fun f c hc _ => f c hc⟩
  cases hh : hit sha n ledger r c with
  | false => exact g c hc hh
  | true =>
    obtain ⟨k, hk, hl⟩ := (Option.any_eq_true _ _).mp hh
    obtain ⟨c', hc', r', hr', n', hk', pass⟩ := ok k (List.contains_iff_mem.mp hl)
    obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨i', hi', e'⟩ := Option.map_eq_some_iff.mp hk'
    obtain rfl := encode_injective <|
      inj ⟨r, hr, c, sub hc, n, i, hi, rfl⟩ ⟨r', hr', c', hc', n', i', hi', rfl⟩ (e.trans e'.symm)
    obtain rfl := uniq c (sub hc) c' hc' ((input_eq_some.mp hi).choose_spec.2.1.symm.trans
      (input_eq_some.mp hi').choose_spec.2.1)
    rw [c.sees r r' (input_sound hi hi'), pass]

/-- **A gate that skips only some of the units with a receipt gives the verdict of the full run too.** CI skips
fewer than it could (`UnitSkip.skips`). -/
theorem skip_eq_full (sub : cs ⊆ all) (inj : Set.InjOn sha (texts runs all))
    (ok : Honest sha runs ledger all) (uniq : ∀ a ∈ all, ∀ b ∈ all, a.node = b.node → a = b)
    (hr : r ∈ runs) (skip : Check → Bool) (hs : ∀ c ∈ cs, skip c = true → hit sha n ledger r c = true) :
    (cs.filter fun c => !skip c).all (·.body r) = full cs r := by
  have h := gate_eq_full (n := n) sub inj ok uniq hr
  rw [Bool.eq_iff_iff] at h ⊢
  simp only [gate, full, List.all_eq_true, List.mem_filter, Bool.not_eq_true', and_imp] at h ⊢
  refine ⟨fun g => h.mp fun c hc hh => g c hc ?_, fun f c hc _ => f c hc⟩
  rw [← Bool.not_eq_true]
  exact fun e => absurd (hs c hc e) (by simp [hh])

/-- Storing the key of a pass keeps the ledger honest, with no assumption about the hash. -/
theorem honest_cons (ok : Honest sha runs ledger cs) (hc : c ∈ cs) (hr : r ∈ runs)
    (hk : key sha n r c.node = some k) (pass : c.body r = true) : Honest sha runs (k :: ledger) cs :=
  List.forall_mem_cons.mpr ⟨⟨c, hc, r, hr, n, hk, pass⟩, ok⟩

/-! ## Fixtures -/

namespace Fixture

/-- `A` imports `B`, `B` imports `C`, and `D` imports nothing. -/
def base : Repo
  | "A" => some ⟨"100644", "a", ["B"]⟩
  | "B" => some ⟨"100644", "b", ["C"]⟩
  | "C" => some ⟨"100644", "c", []⟩
  | "D" => some ⟨"100644", "d", []⟩
  | _ => none

def edit (c : Option Node) : Repo
  | "C" => c
  | m => base m

/-- Which of the four keys are the same after `C` becomes `c`. The identity stands in for SHA-256. -/
def kept (c : Option Node) : List Bool :=
  ["A", "B", "C", "D"].map fun m => key id 4 base m == key id 4 (edit c) m

#guard kept (base "C") == [true, true, true, true]
#guard kept (some ⟨"100644", "c2", []⟩) == [false, false, false, true]
#guard kept (some ⟨"100755", "c", []⟩) == [false, false, false, true]
#guard kept (some ⟨"100644", "c", ["D"]⟩) == [false, false, false, true]
#guard kept none == [false, false, false, true]
#guard (key id 4 (edit none) "A").isNone && (key id 4 base "E").isNone
#guard (key id 4 (edit (some ⟨"100644", "c", ["A"]⟩)) "A").isSome

end Fixture

end MitosGate.Workflow.UnitCache
