import L4YAML.Parser.Composition
import Lean.Data.Json

/-! `lean --run ghauses.lean <file>...` prints one JSON line for each workflow file, in order:
`{"uses":[...]}` or `{"refused":"..."}`. README.md, "The truth of each oracle", is the contract. -/

open L4YAML

namespace GhaUses

def text? : YamlValue → Option String
  | .scalar s => some s.content
  | _ => none

/-- The values of `key` in a mapping. A mapping that passes `check` holds at most one. -/
def values (key : String) (pairs : Array (YamlValue × YamlValue)) : List YamlValue :=
  pairs.toList.filterMap fun (k, v) => if text? k = some key then some v else none

theorem mem_values : v ∈ values key pairs ↔ ∃ k, (k, v) ∈ pairs ∧ text? k = some key := by
  simp [values]

def fields (what : String) : YamlValue → Except String (Array (YamlValue × YamlValue))
  | .mapping _ pairs _ _ => .ok pairs
  | _ => .error s!"{what} is not a mapping"

def elements (job : String) : YamlValue → Except String (Array YamlValue)
  | .sequence _ items _ _ => .ok items
  | _ => .error s!"{job}.steps is not a sequence"

def name (what : String) : YamlValue → Except String String
  | .scalar s => .ok s.content
  | _ => .error s!"the uses of {what} is not a scalar"

/-- The lists that `f` gives for each element, joined, or the first error. -/
def gather (f : α → Except String (List β)) : List α → Except String (List β)
  | [] => .ok []
  | a :: as => do return (← f a) ++ (← gather f as)

def direct (what : String) (v : YamlValue) : Except String (List String) := do
  gather (fun u => return [← name what u]) (values "uses" (← fields what v))

def jobUses (job : String) (v : YamlValue) : Except String (List String) := do
  let steps ← gather (fun s => return (← elements job s).toList) (values "steps" (← fields job v))
  return (← direct job v) ++ (← gather (direct s!"a step of {job}") steps)

def usesValues (root : YamlValue) : Except String (List String) := do
  let jobs := values "jobs" (← fields "the file" root)
  if jobs.isEmpty then throw "the workflow has no jobs"
  gather (fun j => do gather (fun p => jobUses s!"jobs.{(text? p.1).getD ""}" p.2) (← fields "jobs" j).toList) jobs

/-! ## What `usesValues` reads -/

/-- `v` is a mapping that gives `key` the value `w`. -/
def Has (v : YamlValue) (key : String) (w : YamlValue) : Prop :=
  ∃ st pairs tag anchor k, v = .mapping st pairs tag anchor ∧ (k, w) ∈ pairs ∧ text? k = some key

def Direct (v : YamlValue) (s : String) : Prop := ∃ u : Scalar, Has v "uses" (.scalar u) ∧ u.content = s

def Step (job step : YamlValue) : Prop :=
  ∃ st items tag anchor, Has job "steps" (.sequence st items tag anchor) ∧ step ∈ items

def Job (root job : YamlValue) : Prop :=
  ∃ st pairs tag anchor id, Has root "jobs" (.mapping st pairs tag anchor) ∧ (id, job) ∈ pairs

theorem mem_gather {f : α → Except String (List β)} : ∀ {as : List α} {out}, gather f as = .ok out →
    ∀ b, b ∈ out ↔ ∃ a ∈ as, ∃ bs, f a = .ok bs ∧ b ∈ bs
  | [], out, h, b => by cases h; simp
  | a :: as, out, h, b => by
    simp only [gather] at h
    cases ha : f a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok x =>
      cases hs : gather f as with
      | error e => simp [ha, hs, bind, Except.bind] at h
      | ok xs =>
        simp only [ha, hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [ha, mem_gather hs]

theorem gather_ok {f : α → Except String (List β)} : ∀ {as : List α} {out}, gather f as = .ok out →
    ∀ a ∈ as, ∃ bs, f a = .ok bs
  | [], _, _, a, ha => by cases ha
  | a :: as, out, h, x, hx => by
    simp only [gather] at h
    cases ha : f a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok y =>
      cases hs : gather f as with
      | error e => simp [ha, hs, bind, Except.bind] at h
      | ok ys =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, ha⟩
        · exact gather_ok hs x hx

theorem fields_ok (h : fields what v = .ok pairs) : ∃ st tag anchor, v = .mapping st pairs tag anchor := by
  cases v <;> simp_all [fields]

theorem has_of_values (h : fields what v = .ok pairs) : w ∈ values key pairs ↔ Has v key w := by
  obtain ⟨st, tag, anchor, rfl⟩ := fields_ok h
  simp only [mem_values, Has, YamlValue.mapping.injEq]
  constructor
  · rintro ⟨k, hk, ht⟩
    exact ⟨st, pairs, tag, anchor, k, ⟨rfl, rfl, rfl, rfl⟩, hk, ht⟩
  · rintro ⟨_, _, _, _, k, ⟨_, rfl, _, _⟩, hk, ht⟩
    exact ⟨k, hk, ht⟩

theorem mem_direct (h : direct what v = .ok out) : s ∈ out ↔ Direct v s := by
  unfold direct at h
  cases hf : fields what v with
  | error e => simp [hf, bind, Except.bind] at h
  | ok pairs =>
    simp only [hf, bind, Except.bind] at h
    rw [mem_gather h]
    simp only [has_of_values hf, Direct]
    constructor
    · rintro ⟨u, hu, bs, hb, hs⟩
      cases u <;> simp_all [name, pure, Except.pure]
      subst hb
      exact ⟨_, hu, (List.mem_singleton.mp hs).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, [u.content], by simp [name, pure, Except.pure], by simp⟩

theorem mem_jobUses (h : jobUses what v = .ok out) :
    s ∈ out ↔ Direct v s ∨ ∃ step, Step v step ∧ Direct step s := by
  unfold jobUses at h
  cases hf : fields what v with
  | error e => simp [hf, bind, Except.bind] at h
  | ok pairs =>
    simp only [hf, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    next steps hs =>
    split at h
    · cases h
    next own ho =>
    split at h
    · cases h
    next rest hr =>
    cases h
    rw [List.mem_append, mem_direct ho, mem_gather hr]
    refine or_congr_right (exists_congr fun step => ?_)
    have hstep : step ∈ steps ↔ Step v step := by
      rw [mem_gather hs]
      simp only [has_of_values hf, Step]
      constructor
      · rintro ⟨l, hl, bs, hb, hm⟩
        cases l <;> simp [elements] at hb
        subst hb
        exact ⟨_, _, _, _, hl, by simpa using hm⟩
      · rintro ⟨st, items, tag, anchor, hl, hm⟩
        exact ⟨_, hl, items.toList, by simp [elements], by simpa using hm⟩
    rw [hstep]
    refine and_congr_right fun hv => ?_
    obtain ⟨bs, hb⟩ := gather_ok hr step (hstep.mpr hv)
    rw [← mem_direct hb]
    simp [hb]

/-- The answer holds exactly the `uses` values of the jobs and of their steps, and none from elsewhere. -/
theorem mem_usesValues (h : usesValues root = .ok out) :
    s ∈ out ↔ ∃ job, Job root job ∧ (Direct job s ∨ ∃ step, Step job step ∧ Direct step s) := by
  unfold usesValues at h
  cases hf : fields "the file" root with
  | error e => simp [hf, bind, Except.bind] at h
  | ok pairs =>
    simp only [hf, bind, Except.bind] at h
    split at h
    · cases h
    rw [mem_gather h]
    simp only [has_of_values hf, Job]
    constructor
    · rintro ⟨js, hj, bs, hb, hs⟩
      split at hb
      · cases hb
      next jobs hjobs =>
      obtain ⟨st, tag, anchor, rfl⟩ := fields_ok hjobs
      obtain ⟨⟨id, job⟩, hm, us, hu, hs⟩ := (mem_gather hb s).mp hs
      exact ⟨job, ⟨st, jobs, tag, anchor, id, hj, by simpa using hm⟩, (mem_jobUses hu).mp hs⟩
    · rintro ⟨job, ⟨st, jobs, tag, anchor, id, hj, hm⟩, hs⟩
      obtain ⟨bs, hb⟩ := gather_ok h _ ((has_of_values hf).mpr hj)
      refine ⟨_, hj, bs, hb, ?_⟩
      simp only [fields] at hb
      obtain ⟨us, hu⟩ := gather_ok hb (id, job) (by simpa using hm)
      exact (mem_gather hb s).mpr ⟨(id, job), by simpa using hm, us, hu, (mem_jobUses hu).mpr hs⟩

/-! ## What is refused before that: a mapping with a repeated key, or a key that is not a scalar -/

def keys : List (YamlValue × YamlValue) → Except String (List String)
  | [] => .ok []
  | (k, _) :: rest => do
    let some t := text? k | throw "a key is not a scalar"
    let ts ← keys rest
    if t ∈ ts then throw s!"the key '{t}' is repeated"
    return t :: ts

theorem keys_nodup : ∀ {pairs ts}, keys pairs = .ok ts →
    pairs.map (fun p => text? p.1) = ts.map some ∧ ts.Nodup
  | [], ts, h => by cases h; simp
  | (k, v) :: rest, ts, h => by
    simp only [keys] at h
    split at h
    next t ht =>
      cases hr : keys rest with
      | error e => simp [hr, bind, Except.bind] at h
      | ok us =>
        simp only [hr, bind, Except.bind] at h
        split at h
        · cases h
        next hn =>
          cases h
          simp [ht, keys_nodup hr, hn]
    · cases h

def check : YamlValue → Except String Unit
  | .scalar _ => .ok ()
  | .alias a => .error s!"the alias '{a}' is not resolved"
  | .sequence _ items _ _ => all items.toList
  | .mapping _ pairs _ _ => do
    discard <| keys pairs.toList
    allPairs pairs.toList
where
  all : List YamlValue → Except String Unit
    | [] => .ok ()
    | v :: vs => do check v; all vs
  allPairs : List (YamlValue × YamlValue) → Except String Unit
    | [] => .ok ()
    | (_, v) :: rest => do check v; allPairs rest

/-- `Within w v`: `w` is `v`, or lies in it at any depth, as an element or as the value of a key. -/
inductive Within : YamlValue → YamlValue → Prop
  | refl : Within v v
  | item : v ∈ items → Within w v → Within w (.sequence st items tag anchor)
  | value : (k, v) ∈ pairs → Within w v → Within w (.mapping st pairs tag anchor)

theorem seq_ok {a b : Except String Unit} (h : (do a; b) = .ok ()) : a = .ok () ∧ b = .ok () := by
  cases a <;> simp_all [bind, Except.bind]

theorem all_ok : ∀ {vs}, check.all vs = .ok () → ∀ v ∈ vs, check v = .ok ()
  | [], _, _, h => by cases h
  | v :: vs, h, w, hw => by
    simp only [check.all] at h
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (seq_ok h).1
    · exact all_ok (seq_ok h).2 w hw

theorem allPairs_ok : ∀ {ps}, check.allPairs ps = .ok () → ∀ p ∈ ps, check p.2 = .ok ()
  | [], _, _, h => by cases h
  | (k, v) :: ps, h, w, hw => by
    simp only [check.allPairs] at h
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (seq_ok h).1
    · exact allPairs_ok (seq_ok h).2 w hw

theorem check_mapping (h : check (.mapping st pairs tag anchor) = .ok ()) :
    (∃ ts, keys pairs.toList = .ok ts) ∧ check.allPairs pairs.toList = .ok () := by
  simp only [check] at h
  cases hk : keys pairs.toList with
  | error e => simp [hk, bind, Except.bind, discard, Functor.discard, Functor.mapConst, Except.map] at h
  | ok ts => exact ⟨⟨ts, rfl⟩, by simpa [hk, bind, Except.bind, discard, Functor.discard, Functor.mapConst, Except.map] using h⟩

/-- In a checked document every mapping, at any depth, has scalar keys, each once. -/
theorem check_sound (h : check v = .ok ()) (hw : Within (.mapping st pairs tag anchor) v) :
    ∃ ts : List String, pairs.toList.map (fun p => text? p.1) = ts.map some ∧ ts.Nodup := by
  generalize hm : YamlValue.mapping st pairs tag anchor = w at hw
  induction hw with
  | refl =>
    subst hm
    obtain ⟨⟨ts, hk⟩, _⟩ := check_mapping h
    exact ⟨ts, keys_nodup hk⟩
  | item hi _ ih => exact ih (all_ok (by simpa only [check] using h) _ (by simpa using hi)) hm
  | value hp _ ih => exact ih (allPairs_ok (check_mapping h).2 _ (by simpa using hp)) hm

def read (bytes : ByteArray) : Except String (List String) := do
  let some src := String.fromUTF8? bytes | throw "the file is not UTF-8"
  let docs ← (TokenParser.parseYaml src).mapError fun e => s!"L4YAML refuses it: {e}"
  let #[doc] := docs | throw s!"expected a single document, found {docs.size}"
  check doc.value
  usesValues doc.value

end GhaUses

def main (files : List String) : IO Unit := do
  for file in files do
    let line := match GhaUses.read (← IO.FS.readBinFile file) with
      | .ok uses => Lean.Json.mkObj [("uses", Lean.toJson uses)]
      | .error why => Lean.Json.mkObj [("refused", why)]
    IO.println line.compress
