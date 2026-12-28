module

public import MitosGate.Parallel
public import MitosGateTest.Suite

@[expose] public section

/-!
Only the suites that use `runCases` import it: `MitosGate.Parallel`'s imports bring tokens, such as
`alias`, that other suites use as names.
-/

namespace MitosGateTest

structure CaseRan where
  results : Array CheckResult
  error : Option IO.Error := none

def collectCases : List CaseRan → Array CheckResult × Option IO.Error
  | [] => (#[], none)
  | c :: cs =>
    match c.error with
    | some e => (c.results, some e)
    | none => let (rs, e) := collectCases cs; (c.results ++ rs, e)

theorem collectCases_ok {cs : List CaseRan} (h : ∀ c ∈ cs, c.error = none) :
    (collectCases cs).1.toList = cs.flatMap (·.results.toList) ∧ (collectCases cs).2 = none := by
  induction cs with
  | nil => simp [collectCases]
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [collectCases, hc, List.flatMap_cons]
    exact ⟨by simp [h1], h2⟩

theorem collectCases_error {pre post : List CaseRan} {c : CaseRan} {e : IO.Error}
    (hpre : ∀ d ∈ pre, d.error = none) (hc : c.error = some e) :
    (collectCases (pre ++ c :: post)).1.toList = pre.flatMap (·.results.toList) ++ c.results.toList ∧
      (collectCases (pre ++ c :: post)).2 = some e := by
  induction pre with
  | nil => simp [collectCases, hc]
  | cons d pre ih =>
    have hd := hpre d List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun d' hd' => hpre d' (List.mem_cons_of_mem _ hd')
    simp only [List.cons_append, collectCases, hd, List.flatMap_cons]
    exact ⟨by simp [h1], h2⟩

def runCase (act : CheckM Unit) : IO CaseRan := do
  let ref ← IO.mkRef #[]
  try
    ReaderT.run act ref
    return { results := ← ref.get }
  catch e =>
    return { results := ← ref.get, error := some e }

/-- Run independent cases at most `limit` at once and record their results as a serial run of them
would: in the order of `cases`, whatever order they end in, and stopping with the error of the
first case that threw. Cases run at once must not share files or other state. -/
def runCases (ctx : Context) (limit : Nat) (cases : List (CheckM Unit)) : CheckM Unit := do
  let rs ← ctx.lendSlot (m := IO) <|
    MitosGate.Parallel.runJobs (min limit ctx.jobs) cases fun c => ctx.withSlot (runCase c)
  let ran := rs.toList.map fun
    | .ok c => c
    | .error e => { results := #[], error := some e }
  let (results, err) := collectCases ran
  modify (· ++ results)
  if let some e := err then throw e

end MitosGateTest
