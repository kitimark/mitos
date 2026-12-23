module

public import Cslib.Foundations.Control.Monad.Free
public import MitosGate.IndexMod
public import MitosGate.Parallel.Lts
public import MitosGate.Parallel.Reorder
public import MitosGate.Parallel.Sched

@[expose] public section

namespace MitosGate.Parallel

open Cslib

export MitosGate.IndexMod (Shard byMod firstEmpty exactly_one_byMod byMod_join_perm byMod_disjoint)

/-- What the driver asks of the outside world. The scheduler is a `FreeM` program over these
operations, so one program value is what IO runs and what the theorems below are about. -/
inductive Op (γ : Type) : Type → Type where
  | launch : Nat → Op γ Unit
  | await : Op γ (Nat × γ)
  | done : Nat → γ → Op γ Unit
  | ready : Nat → γ → Op γ Unit

/-- One operation and its answer, as the log of a run records it. -/
inductive Ev (γ : Type) where
  | launch (i : Nat)
  | await (i : Nat) (v : γ)
  | done (i : Nat) (v : γ)
  | ready (i : Nat) (v : γ)
  deriving DecidableEq, Repr

/-- The scheduler's state: the queue model of `Sched`, over the indices `0 … len - 1`; the results
in the order they arrived; and the buffer that releases them in input order. -/
structure Core (γ : Type) where
  sched : Sched Nat
  res : List (Nat × γ)
  buf : Reorder γ

def Core.init {γ : Type} (len : Nat) : Core γ := ⟨.init (List.range len), [], .init⟩

/-- Accepts the result `v` of job `i` only when `i` is running. It also returns what the buffer
releases in input order. -/
def Core.accept {γ : Type} (c : Core γ) (i : Nat) (v : γ) : Option (Core γ × List (Nat × γ)) :=
  if i ∈ c.sched.running then
    some (⟨c.sched.finish i, c.res ++ [(i, v)], (c.buf.push i v).1⟩, (c.buf.push i v).2)
  else none

inductive Failure where
  | outOfFuel
  | notRunning (i : Nat)
  | stalled
  deriving DecidableEq, Repr

def Failure.describe : Failure → String
  | .outOfFuel => "the scheduler ran out of steps"
  | .notRunning i => s!"a result came back for job {i}, which is not running"
  | .stalled => "the scheduler stopped with jobs left to start"

def emitReady {γ : Type} : List (Nat × γ) → FreeM (Op γ) Unit
  | [] => pure ()
  | (k, w) :: rest => do
    FreeM.lift (Op.ready k w)
    emitReady rest

/-- The control flow of a run. `fuel` bounds the steps (`loop_not_outOfFuel`), so the function is
total. Launch what `start?` returns; with nothing to start, await one result; with nothing running
either, stop. -/
def loop {γ : Type} (n : Nat) (heavy : Nat → Bool) : Nat → Core γ → FreeM (Op γ) (Except Failure (Core γ))
  | 0, _ => pure (.error .outOfFuel)
  | f + 1, c =>
    match c.sched.start? n heavy with
    | some (i, s) => do
      FreeM.lift (Op.launch i)
      loop n heavy f { c with sched := s }
    | none =>
      if c.sched.running.isEmpty then
        pure (if c.sched.pending.isEmpty then .ok c else .error .stalled)
      else do
        let (i, v) ← FreeM.lift Op.await
        match c.accept i v with
        | none => pure (.error (.notRunning i))
        | some (c', out) => do
          FreeM.lift (Op.done i v)
          emitReady out
          loop n heavy f c'

def fuelFor (len : Nat) : Nat := 2 * len + 1

def program {γ : Type} (n : Nat) (heavy : Nat → Bool) (len : Nat) :
    FreeM (Op γ) (Except Failure (Core γ)) :=
  loop n heavy (fuelFor len) (Core.init len)

/-! ### Reasoning about the program: every answer the outside world could give -/

/-- An outside world, as a function from the log so far to the next answer of `await`. Every
behaviour of the real one is such a function, because the log grows with each operation. -/
def modelHandler {γ : Type} (o : List (Ev γ) → Nat × γ) :
    {ι : Type} → Op γ ι → StateM (List (Ev γ)) ι
  | _, .launch i => modify (· ++ [.launch i])
  | _, .await => do
    let l ← get
    set (l ++ [.await (o l).1 (o l).2])
    pure (o l)
  | _, .done i v => modify (· ++ [.done i v])
  | _, .ready i v => modify (· ++ [.ready i v])

def model {γ α : Type} (o : List (Ev γ) → Nat × γ) (p : FreeM (Op γ) α) (l : List (Ev γ)) :
    α × List (Ev γ) :=
  (p.liftM (modelHandler o)).run l

theorem model_pure {γ α : Type} (o : List (Ev γ) → Nat × γ) (a : α) (l : List (Ev γ)) :
    model o (pure a : FreeM (Op γ) α) l = (a, l) := rfl

theorem model_launch {γ α : Type} (o : List (Ev γ) → Nat × γ) (i : Nat) (k : Unit → FreeM (Op γ) α)
    (l : List (Ev γ)) :
    model o (FreeM.lift (Op.launch i) >>= k) l = model o (k ()) (l ++ [.launch i]) := rfl

theorem model_await {γ α : Type} (o : List (Ev γ) → Nat × γ) (k : Nat × γ → FreeM (Op γ) α)
    (l : List (Ev γ)) :
    model o (FreeM.lift Op.await >>= k) l = model o (k (o l)) (l ++ [.await (o l).1 (o l).2]) := rfl

theorem model_done {γ α : Type} (o : List (Ev γ) → Nat × γ) (i : Nat) (v : γ)
    (k : Unit → FreeM (Op γ) α) (l : List (Ev γ)) :
    model o (FreeM.lift (Op.done i v) >>= k) l = model o (k ()) (l ++ [.done i v]) := rfl

theorem model_ready {γ α : Type} (o : List (Ev γ) → Nat × γ) (i : Nat) (v : γ)
    (k : Unit → FreeM (Op γ) α) (l : List (Ev γ)) :
    model o (FreeM.lift (Op.ready i v) >>= k) l = model o (k ()) (l ++ [.ready i v]) := rfl

theorem model_emitReady {γ α : Type} (o : List (Ev γ) → Nat × γ) (out : List (Nat × γ))
    (k : Unit → FreeM (Op γ) α) (l : List (Ev γ)) :
    model o (emitReady out >>= k) l = model o (k ()) (l ++ out.map fun p => Ev.ready p.1 p.2) := by
  induction out generalizing l with
  | nil =>
    simp only [emitReady, List.map_nil, List.append_nil]
    rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [emitReady, List.map_cons]
    show model o (FreeM.lift (Op.ready a b) >>= fun _ => emitReady rest >>= k) l = _
    rw [model_ready, ih]
    simp

def readyOf {γ : Type} (es : List (Ev γ)) : List (Nat × γ) :=
  es.filterMap fun | .ready i v => some (i, v) | _ => none

def doneOf {γ : Type} (es : List (Ev γ)) : List (Nat × γ) :=
  es.filterMap fun | .done i v => some (i, v) | _ => none

def launchOf {γ : Type} (es : List (Ev γ)) : List Nat :=
  es.filterMap fun | .launch i => some i | _ => none

/-- The events a run may produce from `c`: every launch is what `start?` returns, every accepted
result is one `accept` takes, and the hooks fire exactly for what `accept` releases. -/
inductive Trace {γ : Type} (n : Nat) (heavy : Nat → Bool) : Core γ → List (Ev γ) → Core γ → Prop
  | nil (c : Core γ) : Trace n heavy c [] c
  | launch {c : Core γ} {i : Nat} {s : Sched Nat} {es : List (Ev γ)} {c'' : Core γ} :
      c.sched.start? n heavy = some (i, s) → Trace n heavy { c with sched := s } es c'' →
      Trace n heavy c (.launch i :: es) c''
  | complete {c c' : Core γ} {out : List (Nat × γ)} {i : Nat} {v : γ} {es : List (Ev γ)}
      {c'' : Core γ} :
      c.accept i v = some (c', out) → Trace n heavy c' es c'' →
      Trace n heavy c (.await i v :: .done i v :: (out.map fun p => Ev.ready p.1 p.2) ++ es) c''

/-- What holds of every state the scheduler is in. -/
structure CInv {γ : Type} (n : Nat) (heavy : Nat → Bool) (len : Nat) (c : Core γ) : Prop where
  reach : (Sched.lts n heavy).CanReach (.init (List.range len)) c.sched
  res : c.res.map Prod.fst = c.sched.done
  buf : Reorder.Good c.buf c.res

theorem init_inv {γ : Type} (n : Nat) (heavy : Nat → Bool) (len : Nat) :
    CInv n heavy len (Core.init (γ := γ) len) :=
  ⟨.refl _ _, rfl, Reorder.good_init⟩

theorem launch_inv {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} {c : Core γ} {i : Nat}
    {s : Sched Nat} (h : c.sched.start? n heavy = some (i, s)) (hc : CInv n heavy len c) :
    CInv n heavy len { c with sched := s } := by
  obtain ⟨rest, hp, hm, rfl⟩ := Sched.start?_eq_some h
  exact ⟨canReach_step hc.reach (μ := .start i) h, hc.res, hc.buf⟩

theorem not_mem_done {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n)
    {c : Core γ} (hc : CInv n heavy len c) {i : Nat} (hi : i ∈ c.sched.running) :
    i ∉ c.res.map Prod.fst := by
  obtain ⟨⟨k, -, hperm⟩, -, -⟩ := Sched.inv hn hc.reach
  have hnd : (c.sched.done ++ c.sched.running).Nodup :=
    hperm.nodup_iff.mpr ((List.nodup_range).sublist (List.take_sublist _ _))
  rw [hc.res]
  intro hd
  exact (List.nodup_append.mp hnd).2.2 i hd i hi rfl

theorem accept_inv {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n)
    {c c' : Core γ} {out : List (Nat × γ)} {i : Nat} {v : γ} (hc : CInv n heavy len c)
    (h : c.accept i v = some (c', out)) :
    CInv n heavy len c' ∧ (∀ p ∈ out, p ∈ c.res ++ [(i, v)]) ∧
      ∃ m, c'.buf.next = c.buf.next + m ∧ out.map Prod.fst = List.range' c.buf.next m := by
  unfold Core.accept at h
  split at h
  · rename_i hi
    cases h
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ := Reorder.push_spec hc.buf (not_mem_done hn hc hi) v
    refine ⟨⟨canReach_step hc.reach (μ := .finish i) ⟨hi, rfl⟩, ?_, hm4⟩, hm3, m, hm1, hm2⟩
    show (c.res ++ [(i, v)]).map Prod.fst = (c.sched.finish i).done
    simp [Sched.finish, hc.res]
  · cases h

theorem accept_eq_none {γ : Type} {c : Core γ} {i : Nat} {v : γ} (h : c.accept i v = none) :
    i ∉ c.sched.running := by
  unfold Core.accept at h
  split at h
  · cases h
  · assumption

theorem trace_spec {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n)
    {c c' : Core γ} {es : List (Ev γ)} (t : Trace n heavy c es c') (hc : CInv n heavy len c) :
    CInv n heavy len c' ∧ c'.res = c.res ++ doneOf es ∧
      (∃ m, c'.buf.next = c.buf.next + m ∧ (readyOf es).map Prod.fst = List.range' c.buf.next m) ∧
      ∀ p ∈ readyOf es, p ∈ c'.res := by
  induction t with
  | nil c => exact ⟨hc, by simp [doneOf], ⟨0, by simp, by simp [readyOf]⟩, by simp [readyOf]⟩
  | launch h _ ih =>
    obtain ⟨h1, h2, ⟨m, h3, h4⟩, h5⟩ := ih (launch_inv h hc)
    exact ⟨h1, by simpa [doneOf] using h2, ⟨m, h3, by simpa [readyOf] using h4⟩,
      by simpa [readyOf] using h5⟩
  | @complete c c1 out i v es c2 ha _ ih =>
    obtain ⟨hi1, hsub, m1, hm1, hm2⟩ := accept_inv hn hc ha
    obtain ⟨h1, h2, ⟨m2, h3, h4⟩, h5⟩ := ih hi1
    have hres : c1.res = c.res ++ [(i, v)] := by
      unfold Core.accept at ha
      split at ha
      · cases ha; rfl
      · cases ha
    have hrd : readyOf (Ev.await i v :: Ev.done i v :: (out.map fun p => Ev.ready p.1 p.2) ++ es) =
        out ++ readyOf es := by
      simp [readyOf, List.filterMap_append, List.filterMap_map]
    have hdn : doneOf (Ev.await i v :: Ev.done i v :: (out.map fun p => Ev.ready p.1 p.2) ++ es) =
        (i, v) :: doneOf es := by
      simp [doneOf, List.filterMap_append, List.filterMap_map]
    rw [hrd, hdn]
    have hr2 : c2.res = c.res ++ (i, v) :: doneOf es := by
      rw [h2, hres]; simp
    refine ⟨h1, hr2, ⟨m1 + m2, ?_, ?_⟩, ?_⟩
    · omega
    · rw [List.map_append, hm2, h4, hm1]
      rw [← List.range'_append]
      simp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [hr2]
        have := hsub p hp
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
      · exact h5 p hp


/-- How a run ended, in terms of the events it produced and the state it ended in. -/
def Outcome {γ : Type} (n : Nat) (heavy : Nat → Bool) (c : Core γ) (es : List (Ev γ))
    (c' : Core γ) : Except Failure (Core γ) → Prop
  | .ok c2 => Trace n heavy c es c' ∧ c2 = c' ∧ c'.sched.running = [] ∧ c'.sched.pending = []
  | .error .outOfFuel => Trace n heavy c es c'
  | .error .stalled => False
  | .error (.notRunning j) =>
    ∃ es0 v, es = es0 ++ [Ev.await j v] ∧ Trace n heavy c es0 c' ∧ j ∉ c'.sched.running

theorem Outcome.launch {γ : Type} {n : Nat} {heavy : Nat → Bool} {c : Core γ} {i : Nat}
    {s : Sched Nat} {es : List (Ev γ)} {c' : Core γ} {r : Except Failure (Core γ)}
    (h : c.sched.start? n heavy = some (i, s)) (o : Outcome n heavy { c with sched := s } es c' r) :
    Outcome n heavy c (.launch i :: es) c' r := by
  rcases r with e | c2
  · rcases e with _ | j | _
    · exact Trace.launch h o
    · obtain ⟨es0, v, rfl, t, hj⟩ := o
      exact ⟨.launch i :: es0, v, rfl, Trace.launch h t, hj⟩
    · exact (False.elim o)
  · obtain ⟨t, rfl, h1, h2⟩ := o
    exact ⟨Trace.launch h t, rfl, h1, h2⟩

theorem Outcome.complete {γ : Type} {n : Nat} {heavy : Nat → Bool} {c c1 : Core γ} {i : Nat} {v : γ}
    {out : List (Nat × γ)} {es : List (Ev γ)} {c' : Core γ} {r : Except Failure (Core γ)}
    (h : c.accept i v = some (c1, out)) (o : Outcome n heavy c1 es c' r) :
    Outcome n heavy c (.await i v :: .done i v :: (out.map fun p => Ev.ready p.1 p.2) ++ es) c' r := by
  rcases r with e | c2
  · rcases e with _ | j | _
    · exact Trace.complete h o
    · obtain ⟨es0, w, rfl, t, hj⟩ := o
      exact ⟨.await i v :: .done i v :: (out.map fun p => Ev.ready p.1 p.2) ++ es0, w, by simp,
        Trace.complete h t, hj⟩
    · exact (False.elim o)
  · obtain ⟨t, rfl, h1, h2⟩ := o
    exact ⟨Trace.complete h t, rfl, h1, h2⟩

theorem loop_spec {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n) :
    ∀ (f : Nat) (c : Core γ) (o : List (Ev γ) → Nat × γ) (l : List (Ev γ)), CInv n heavy len c →
      ∃ es c', (model o (loop n heavy f c) l).2 = l ++ es ∧
        Outcome n heavy c es c' (model o (loop n heavy f c) l).1 := by
  intro f
  induction f with
  | zero =>
    intro c o l hc
    exact ⟨[], c, by simp [loop, model_pure], by simpa [loop, model_pure, Outcome] using Trace.nil c⟩
  | succ f ih =>
    intro c o l hc
    unfold loop
    split
    · rename_i i s hs
      rw [model_launch]
      obtain ⟨es, c', h1, h2⟩ := ih { c with sched := s } o (l ++ [.launch i]) (launch_inv hs hc)
      exact ⟨.launch i :: es, c', by simp [h1], Outcome.launch hs h2⟩
    · rename_i hs
      split
      · rename_i hrun
        have hr : c.sched.running = [] := List.isEmpty_iff.mp hrun
        have hp : c.sched.pending = [] := (Sched.complete hn hc.reach hr hs).1
        refine ⟨[], c, by simp [model_pure, hp], ?_⟩
        simp only [model_pure, hp]
        exact ⟨Trace.nil c, rfl, hr, hp⟩
      · rename_i hrun
        rw [model_await]
        generalize hans : o l = a
        obtain ⟨i, v⟩ := a
        dsimp only
        cases ha : c.accept i v with
        | none =>
          refine ⟨[.await i v], c, by simp [model_pure], ?_⟩
          simp only [model_pure]
          exact ⟨[], v, rfl, Trace.nil c, accept_eq_none ha⟩
        | some r =>
          obtain ⟨c1, out⟩ := r
          rw [model_done, model_emitReady]
          obtain ⟨hi1, -⟩ := accept_inv hn hc ha
          obtain ⟨es, c', h1, h2⟩ := ih c1 o _ hi1
          refine ⟨.await i v :: .done i v :: (out.map fun p => Ev.ready p.1 p.2) ++ es, c', ?_,
            Outcome.complete ha h2⟩
          rw [h1]
          simp

theorem loop_not_outOfFuel {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n) :
    ∀ (f : Nat) (c : Core γ) (o : List (Ev γ) → Nat × γ) (l : List (Ev γ)), CInv n heavy len c →
      c.sched.measure < f → (model o (loop n heavy f c) l).1 ≠ .error .outOfFuel := by
  intro f
  induction f with
  | zero => intro c o l hc h; omega
  | succ f ih =>
    intro c o l hc hf
    unfold loop
    split
    · rename_i i s hs
      rw [model_launch]
      have := start?_measure hs
      exact ih { c with sched := s } o _ (launch_inv hs hc) (by simpa using by omega)
    · rename_i hs
      split
      · simp [model_pure]
        split <;> simp
      · rw [model_await]
        generalize hans : o l = a
        obtain ⟨i, v⟩ := a
        dsimp only
        cases ha : c.accept i v with
        | none => simp [model_pure]
        | some r =>
          obtain ⟨c1, out⟩ := r
          rw [model_done, model_emitReady]
          obtain ⟨hi1, -⟩ := accept_inv hn hc ha
          have hi : i ∈ c.sched.running := by
            by_contra hni
            simp [Core.accept, hni] at ha
          have hm : c1.sched.measure < c.sched.measure := by
            simp only [Core.accept, hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ha
            rw [← ha.1]
            exact finish_measure hi
          exact ih c1 o _ hi1 (by omega)

theorem trace_launch {γ : Type} {n : Nat} {heavy : Nat → Bool} {c c' : Core γ} {es : List (Ev γ)}
    (t : Trace n heavy c es c') : launchOf es ++ c'.sched.pending = c.sched.pending := by
  induction t with
  | nil c => simp [launchOf]
  | @launch c i s es c'' h _ ih =>
    obtain ⟨rest, hp, -, rfl⟩ := Sched.start?_eq_some h
    simpa [launchOf, hp] using ih
  | @complete c c1 out i v es c2 ha _ ih =>
    have : c1.sched.pending = c.sched.pending := by
      unfold Core.accept at ha
      split at ha
      · cases ha; rfl
      · cases ha
    simpa [launchOf, List.filterMap_append, List.filterMap_map, Function.comp_def, this] using ih

/-! ### Assembling the table -/

def collect {γ : Type} (res : List (Nat × γ)) : List Nat → Option (List γ)
  | [] => some []
  | i :: is =>
    match res.lookup i, collect res is with
    | some v, some rest => some (v :: rest)
    | _, _ => none

theorem collect_sound {γ : Type} {res : List (Nat × γ)} :
    ∀ {is : List Nat} {vs : List γ}, collect res is = some vs →
      vs.length = is.length ∧ ∀ (j : Nat) (h1 : j < is.length) (h2 : j < vs.length),
        res.lookup is[j] = some vs[j]
  | [], vs, h => by
    simp only [collect, Option.some.injEq] at h
    subst h
    simp
  | i :: is, vs, h => by
    unfold collect at h
    cases hl : res.lookup i <;> cases hr : collect res is <;> simp only [hl, hr] at h
    · cases h
    · cases h
    · cases h
    · rename_i v rest
      cases h
      obtain ⟨h1, h2⟩ := collect_sound hr
      refine ⟨by simp [h1], ?_⟩
      intro j hj1 hj2
      cases j with
      | zero => simpa using hl
      | succ j => simpa using h2 j (by simpa using hj1) (by simpa using hj2)

theorem collect_complete {γ : Type} {res : List (Nat × γ)} :
    ∀ {is : List Nat}, (∀ i ∈ is, ∃ v, res.lookup i = some v) → ∃ vs, collect res is = some vs
  | [], _ => ⟨[], rfl⟩
  | i :: is, h => by
    obtain ⟨v, hv⟩ := h i (by simp)
    obtain ⟨vs, hvs⟩ := collect_complete (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact ⟨v :: vs, by simp only [collect, hv, hvs]⟩

def assemble {γ : Type} (res : List (Nat × γ)) (len : Nat) : Option (Array γ) :=
  (collect res (List.range len)).map List.toArray

/-- Whatever `assemble` returns holds, at each index, the result recorded for that index. -/
theorem assemble_sound {γ : Type} {res : List (Nat × γ)} {len : Nat} {arr : Array γ}
    (h : assemble res len = some arr) :
    arr.size = len ∧ ∀ (i : Nat) (hi : i < arr.size), res.lookup i = some arr[i] := by
  unfold assemble at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨vs, hvs, rfl⟩ := h
  obtain ⟨h1, h2⟩ := collect_sound hvs
  refine ⟨by simpa using h1, ?_⟩
  intro i hi
  have hi' : i < (List.range len).length := by simpa [h1] using hi
  have := h2 i hi' (by simpa using hi)
  simpa using this

theorem assemble_complete {γ : Type} {res : List (Nat × γ)} {len : Nat}
    (h : ∀ i, i < len → ∃ v, res.lookup i = some v) : ∃ arr, assemble res len = some arr := by
  obtain ⟨vs, hvs⟩ := collect_complete (res := res) (is := List.range len)
    (fun i hi => h i (List.mem_range.mp hi))
  exact ⟨vs.toArray, by simp [assemble, hvs]⟩

theorem lookup_of_mem {γ : Type} {res : List (Nat × γ)} (hnd : (res.map Prod.fst).Nodup)
    {p : Nat × γ} (hp : p ∈ res) : res.lookup p.1 = some p.2 := by
  induction res with
  | nil => cases hp
  | cons q t ih =>
    obtain ⟨a, b⟩ := q
    rw [List.lookup_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hnd' := List.nodup_cons.mp (show (a :: t.map Prod.fst).Nodup from hnd)
      have hne : p.1 ≠ a := fun h => hnd'.1 (h ▸ List.mem_map_of_mem hp)
      have : (p.1 == a) = false := by simpa using hne
      rw [this]
      exact ih hnd'.2 hp

/-- A run that ends with nothing running and nothing pending has launched every job once, in input
order; has reported each result once; has released them to `onReady` in input order, each with the
result recorded for it; and its results assemble. -/
theorem ok_spec {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n)
    {es : List (Ev γ)} {c' : Core γ} (t : Trace n heavy (Core.init len) es c')
    (hrun : c'.sched.running = []) (hpend : c'.sched.pending = []) :
    launchOf es = List.range len ∧ doneOf es = c'.res ∧
      ((doneOf es).map Prod.fst).Perm (List.range len) ∧
      (readyOf es).map Prod.fst = List.range len ∧ (∀ p ∈ readyOf es, p ∈ c'.res) ∧
      ∃ arr, assemble c'.res len = some arr := by
  obtain ⟨hc, hres, ⟨m, hm1, hm2⟩, hready⟩ := trace_spec hn t (init_inv n heavy len)
  have hres' : doneOf es = c'.res := by simpa [Core.init] using hres.symm
  have hlaunch := trace_launch t
  simp only [Core.init, Sched.init, hpend, List.append_nil] at hlaunch
  have hs : c'.sched.start? n heavy = none := by simp [Sched.start?, hpend]
  have hperm : (c'.res.map Prod.fst).Perm (List.range len) := by
    rw [hc.res]
    exact (Sched.complete hn hc.reach hrun hs).2
  have hnext := (Reorder.good_complete hc.buf hperm).1
  simp only [Core.init, Reorder.init] at hm1 hm2
  have hm : m = len := by omega
  subst hm
  refine ⟨hlaunch, hres', hres' ▸ hperm, by rw [hm2, List.range_eq_range'], hready, ?_⟩
  apply assemble_complete
  intro i hi
  have : i ∈ c'.res.map Prod.fst := hperm.mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
  exact ⟨p.2, lookup_of_mem (hperm.nodup_iff.mpr List.nodup_range) hp⟩

/-- For every answer the outside world could give: the run's log is a `Trace` of the model; it
ends in a result, or in a refusal of an answer that is not a running job; it never runs out of
steps; and it never reaches the `stalled` exit. -/
theorem program_spec {γ : Type} {n : Nat} {heavy : Nat → Bool} (len : Nat) (hn : 1 ≤ n)
    (o : List (Ev γ) → Nat × γ) :
    ∃ es c', (model o (program n heavy len) []).2 = es ∧
      Outcome n heavy (Core.init len) es c' (model o (program n heavy len) []).1 ∧
      (model o (program n heavy len) []).1 ≠ .error .outOfFuel := by
  obtain ⟨es, c', h1, h2⟩ := loop_spec (heavy := heavy) (len := len) hn (fuelFor len)
    (Core.init len) o [] (init_inv n heavy len)
  refine ⟨es, c', by simpa [program] using h1, by simpa [program] using h2, ?_⟩
  have := loop_not_outOfFuel (heavy := heavy) (len := len) hn (fuelFor len) (Core.init len) o []
    (init_inv n heavy len) (by simp [Sched.measure, Core.init, Sched.init, fuelFor])
  simpa [program] using this

/-! ### The bound on every prefix of the log -/

def awaitOf {γ : Type} (es : List (Ev γ)) : List Nat :=
  es.filterMap fun | .await i _ => some i | _ => none

/-- The jobs that the log launches and holds no `await` answer for, in launch order. -/
def inFlight {γ : Type} (es : List (Ev γ)) : List Nat :=
  (launchOf es).filter (· ∉ awaitOf es)

theorem inFlight_append_le {γ : Type} (l q : List (Ev γ)) (hq : launchOf q = []) :
    (inFlight (l ++ q)).length ≤ (inFlight l).length := by
  have hl : launchOf (l ++ q) = launchOf l := by
    rw [launchOf, List.filterMap_append]
    exact (congrArg (launchOf l ++ ·) hq).trans (List.append_nil _)
  rw [inFlight, inFlight, hl]
  refine (List.monotone_filter_right _ fun i hi => ?_).length_le
  rw [decide_eq_true_eq] at hi ⊢
  rw [awaitOf, List.filterMap_append, List.mem_append] at hi
  exact fun h => hi (.inl h)

/-- After a whole `Trace`, the jobs in flight in the log are the ones running in the state. -/
theorem trace_inFlight {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n)
    {c c' : Core γ} {es : List (Ev γ)} (t : Trace n heavy c es c') (hc : CInv n heavy len c) :
    ∀ l : List (Ev γ), awaitOf l = c.sched.done → inFlight l = c.sched.running →
      inFlight (l ++ es) = c'.sched.running := by
  induction t with
  | nil c => intro l _ hr; simpa using hr
  | @launch c i s es c'' h _ ih =>
    intro l hd hr
    have hc' := launch_inv h hc
    obtain ⟨rest, -, -, rfl⟩ := Sched.start?_eq_some h
    have hi : i ∉ c.sched.done := by
      have := not_mem_done hn hc' (i := i) (by simp)
      rwa [hc'.res] at this
    rw [List.append_cons]
    refine ih hc' (l ++ [.launch i]) (by simpa [awaitOf] using hd) ?_
    simp only [inFlight, hd] at hr
    simp only [inFlight, launchOf, awaitOf, List.filterMap_append] at hd hr ⊢
    simpa [hd, hi] using hr
  | @complete c c1 out i v es c2 ha _ ih =>
    intro l hd hr
    obtain ⟨hc1, -⟩ := accept_inv hn hc ha
    have hnd : c.sched.running.Nodup := by
      obtain ⟨⟨k, -, hperm⟩, -, -⟩ := Sched.inv hn hc.reach
      exact (List.nodup_append.mp (hperm.nodup_iff.mpr
        ((List.nodup_range).sublist (List.take_sublist _ _)))).2.1
    have hs : c1.sched = c.sched.finish i := by
      unfold Core.accept at ha
      split at ha
      · cases ha; rfl
      · cases ha
    rw [← List.append_assoc]
    refine ih hc1 _ ?_ ?_
    · simpa [hs, Sched.finish, awaitOf, List.filterMap_append, List.filterMap_map,
        Function.comp_def] using hd
    · rw [hs, Sched.finish, hnd.erase_eq_filter, ← hr]
      simp only [inFlight, launchOf, awaitOf, List.filterMap_append, List.filter_filter]
      simp [List.filterMap_map]
      grind

/-- Every prefix of a `Trace` is a shorter `Trace` and then events that launch nothing. -/
theorem trace_prefix {γ : Type} {n : Nat} {heavy : Nat → Bool} {c c' : Core γ}
    {es : List (Ev γ)} (t : Trace n heavy c es c') :
    ∀ p, p <+: es → ∃ es0 q c0, p = es0 ++ q ∧ Trace n heavy c es0 c0 ∧ launchOf q = [] := by
  induction t with
  | nil c =>
    intro p hp
    exact ⟨[], [], c, by simpa using hp, .nil c, rfl⟩
  | @launch c i s es c'' h _ ih =>
    intro p hp
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨p', rfl, hp'⟩
    · exact ⟨[], [], c, rfl, .nil c, rfl⟩
    · obtain ⟨es0, q, c0, rfl, t0, hq⟩ := ih p' hp'
      exact ⟨.launch i :: es0, q, c0, rfl, .launch h t0, hq⟩
  | @complete c c1 out i v es c2 ha _ ih =>
    intro p hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append _ es) with hp | ⟨p', rfl⟩
    · refine ⟨[], p, c, rfl, .nil c, ?_⟩
      obtain ⟨r, hr⟩ := hp
      have := congrArg launchOf hr
      simp only [launchOf, List.filterMap_append] at this ⊢
      simp [List.filterMap_map] at this
      simpa using this.1
    · obtain ⟨es0, q, c0, rfl, t0, hq⟩ := ih p' ((List.prefix_append_right_inj _).mp hp)
      exact ⟨_, q, c0, by rw [List.append_assoc], .complete ha t0, hq⟩

theorem trace_prefix_bound {γ : Type} {n : Nat} {heavy : Nat → Bool} {len : Nat} (hn : 1 ≤ n)
    {c' : Core γ} {es p : List (Ev γ)} (t : Trace n heavy (Core.init len) es c')
    (hp : p <+: es) : (inFlight p).length ≤ n := by
  obtain ⟨es0, q, c0, rfl, t0, hq⟩ := trace_prefix t p hp
  have hc := init_inv (γ := γ) n heavy len
  have h0 : inFlight es0 = c0.sched.running := by
    simpa using trace_inFlight hn t0 hc [] rfl rfl
  exact (inFlight_append_le es0 q hq).trans
    (h0 ▸ (Sched.inv hn (trace_spec hn t0 hc).1.reach).atMost)

/-- For every answer the outside world could give, and at every point of the run's log, at most `n`
jobs are launched and not yet awaited. It covers a run that ends by refusing an answer too. -/
theorem program_prefix_bound {γ : Type} {n : Nat} {heavy : Nat → Bool} (len : Nat) (hn : 1 ≤ n)
    (o : List (Ev γ) → Nat × γ) {p : List (Ev γ)}
    (hp : p <+: (model o (program n heavy len) []).2) : (inFlight p).length ≤ n := by
  obtain ⟨es, c', hes, hout, hfuel⟩ := program_spec (heavy := heavy) len hn o
  rw [hes] at hp
  generalize (model o (program n heavy len) []).1 = r at hout hfuel
  rcases r with (_ | j | _) | c2
  · exact absurd rfl hfuel
  · obtain ⟨es0, v, rfl, t, -⟩ := hout
    rcases List.prefix_concat_iff.mp hp with rfl | hp
    · exact (inFlight_append_le es0 [.await j v] rfl).trans
        (trace_prefix_bound hn t (List.prefix_refl _))
    · exact trace_prefix_bound hn t hp
  · exact hout.elim
  · exact trace_prefix_bound hn hout.1 hp

/-! ### Running it -/

/-- What a caller may hook into a run. Both run on the scheduler's thread, before the next job
starts, so a hook that throws stops the run, as `CheatsRun`'s progress line does. -/
structure Hooks (β : Type) where
  /-- Job `i` ended, in the order jobs end. -/
  onDone : Nat → Except IO.Error β → IO Unit := fun _ _ => pure ()
  /-- Job `i` ended, and so did every job before it, in input order. -/
  onReady : Nat → Except IO.Error β → IO Unit := fun _ _ => pure ()

/-- The one place where operations meet the world: `launch` starts `run items[i]` as a task and
tags it with `i`; `await` waits for any started task and returns its tag with its result. The
theorems hold for every answer of `await`; that this handler tags the right index is what they
leave to review and to `gate-test/MitosGateTest/Suite/Parallel.lean`. -/
def handler {α β : Type} (items : Array α) (run : α → IO β) (hooks : Hooks β)
    (running : IO.Ref (List (Task (Nat × Except IO.Error β)))) :
    {ι : Type} → Op (Except IO.Error β) ι → IO ι
  | _, .launch i => do
    let some a := items[i]? | throw (IO.userError s!"mitos parallel: no job {i}")
    let t ← IO.asTask (run a) .dedicated
    running.modify (· ++ [t.map (i, ·)])
  | _, .await => do
    let ts ← running.get
    if h : 0 < ts.length then
      let (r, rest) ← IO.waitAny' ts h
      running.set rest
      pure r
    else throw (IO.userError "mitos parallel: waited with nothing running")
  | _, .done i v => hooks.onDone i v
  | _, .ready i v => hooks.onReady i v

/-- Runs `run` on every item, at most `max n 1` at once and a `heavy` item alone, and returns the
results in input order. A job that throws gives `.error` at its own index, and the others still
run. If the scheduler's own checks fail the run throws (`Failure.describe`); the theorems say
that cannot happen. -/
def runJobs {α β : Type} (n : Nat) (items : List α) (run : α → IO β)
    (heavy : α → Bool := fun _ => false) (hooks : Hooks β := {}) :
    IO (Array (Except IO.Error β)) := do
  let arr := items.toArray
  let running ← IO.mkRef []
  let isHeavy (i : Nat) : Bool := (arr[i]?.map heavy).getD false
  match ← (program (max n 1) isHeavy arr.size).liftM (handler arr run hooks running) with
  | .error f => throw (IO.userError s!"mitos parallel: {f.describe}")
  | .ok c =>
    match assemble c.res arr.size with
    | some out => pure out
    | none => throw (IO.userError "mitos parallel: the results do not cover every job")

namespace Fixture

/-- The `k`-th `await` answers `order[k]` (result `100 + order[k]`), whatever the state is. -/
def inOrder (order : List Nat) (l : List (Ev Nat)) : Nat × Nat :=
  let k := l.countP fun | .await _ _ => true | _ => false
  (order.getD k 0, 100 + order.getD k 0)

def noHeavy : Nat → Bool := fun _ => false

/-- Two at once; job 1 ends before job 0. Job 2 starts as soon as job 1 ends, and results are
released in input order (job 1's waits for job 0's). -/
theorem reversedPair :
    (model (inOrder [1, 0, 2]) (program 2 noHeavy 3) []).2 =
      [.launch 0, .launch 1, .await 1 101, .done 1 101, .launch 2, .await 0 100, .done 0 100,
        .ready 0 100, .ready 1 101, .await 2 102, .done 2 102, .ready 2 102] := by
  decide

/-- `program_prefix_bound` is tight: two at once are reached, twice. A launch adds its job at once,
and the `await` that names a job removes it. -/
theorem prefixesOfReversedPair :
    (model (inOrder [1, 0, 2]) (program 2 noHeavy 3) []).2.inits.map inFlight =
      [[], [0], [0, 1], [0], [0], [0, 2], [2], [2], [2], [2], [], [], []] := by
  decide

/-- An answer for a job that is not running leaves the jobs in flight as they were. -/
theorem foreignAnswerInFlight :
    inFlight (model (fun _ => (7, 0)) (program 1 noHeavy 1) []).2 = [0] := by
  decide

/-- A heavy job waits for everything before it to end, and holds back the jobs behind it. -/
theorem heavyAlone :
    launchOf (model (inOrder [0, 1, 2]) (program 3 (fun i => i == 1) 3) []).2 = [0, 1, 2] ∧
    (model (inOrder [0, 1, 2]) (program 3 (fun i => i == 1) 3) []).2 =
      [.launch 0, .await 0 100, .done 0 100, .ready 0 100, .launch 1, .await 1 101, .done 1 101,
        .ready 1 101, .launch 2, .await 2 102, .done 2 102, .ready 2 102] := by
  decide

/-- One at a time: each job ends before the next starts. -/
theorem oneAtATime :
    (model (inOrder [0, 1]) (program 1 noHeavy 2) []).2 =
      [.launch 0, .await 0 100, .done 0 100, .ready 0 100, .launch 1, .await 1 101, .done 1 101,
        .ready 1 101] := by
  decide

/-- An answer for a job that is not running ends the run: nothing is recorded for it. -/
theorem foreignAnswerRejected :
    (model (fun _ => (7, 0)) (program 1 noHeavy 1) []).2 = [.launch 0, .await 7 0] ∧
    (model (fun _ => (7, 0)) (program 1 noHeavy 1) []).1 matches .error (.notRunning 7) := by
  decide

/-- A second answer for a job that already ended is refused as well. -/
theorem repeatedAnswerRejected :
    (model (fun _ => (0, 0)) (program 2 noHeavy 2) []).2 =
      [.launch 0, .launch 1, .await 0 0, .done 0 0, .ready 0 0, .await 0 0] := by
  decide

theorem noJobs : (model (fun _ => (0, 0)) (program 1 noHeavy 0) []).2 = [] := by decide

theorem assembleInOrder :
    assemble [(1, "b"), (0, "a"), (2, "c")] 3 = some #["a", "b", "c"] ∧
    assemble [(1, "b"), (2, "c")] 3 = none ∧
    assemble [(0, "a")] 0 = some #[] := by
  decide

end Fixture

end MitosGate.Parallel
