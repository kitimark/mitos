module

public section

/-!
# Which CI lanes a pull request's changes can affect

This file imports only `Init`, so `ci-lane.sh select` can run it with `lean --run` and no build. Its
fixtures are `#guard`s, which the interpreter runs in milliseconds; the theorems carry the general
claims. It is a module whose `public section` runs to the file's end, so the `def main` that
`ci-lane.sh` appends after the last line is public: in a module, `lean --run` finds no private `main`.

`ci-lane.sh select` runs this file as the base commit has it (the blob of this file in `HEAD^1`,
then `lean --run` under the toolchain that the base commit's `lean-toolchain` names, in a folder
outside the checkout), before any code of the pull request runs, so a pull request cannot pick its
own lanes. `ci-lane.sh project <job>` runs it as the merge commit has it and deletes, before the
job's first step, every tracked file of an area the job does not read. A lane that starts to read such a
file fails in the pull request that adds the read, and that pull request must change this table:
a `gate/` change, so every lane runs and the owner merges it.

Module-level selection inside the Lean part of `gate/` is not in this table, on purpose: every lane
runs one linked binary, and no projection can tell which of its modules a lane uses (`docs/process.md`,
Lane selection).
-/
namespace MitosGate.Workflow.CiSelect

/-- Who reads a path. -/
inductive Area where
  /-- Read by no lane. The rules, prove and gate jobs, which run on every pull request, read some. -/
  | noLane
  /-- `eval/{diff,mutants,score,fixtures,oracle}/`: read by the eval family only. -/
  | evalWork
  /-- The non-Lean files of `gate/`: the helper scripts directly below it and the folders
  of `fixtureDirs`. Read by `core`, `gate-tests`, `lean-tests` and `run-tests` only. -/
  | gateScript
  /-- The Lean of the gate and its tests, the example workspace, the tools, the runner and the cheat
  corpus: read by every job but `kernel`, which replays core alone. -/
  | notKernel
  /-- Every other path: core, the toolchain and every pin, `.github/`, and every path no row names.
  Every job reads it. -/
  | shared
  deriving DecidableEq, Repr

/-- Names that pin a toolchain, a Lake workspace or Git's view of the tree. A path with one of
these segments is shared wherever it is. -/
def pinNames : List String :=
  ["lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json",
   ".gitattributes", ".gitignore", ".gitmodules"]

def badSegment (s : String) : Bool := s == "" || s == "." || s == ".."

def segments (path : String) : List String := (path.toList.splitOn '/').map String.ofList

/-- No piece of `List.splitOn` holds the separator. `Init` states the join (`intercalate_splitOn`)
but not this. -/
theorem not_mem_of_mem_splitOn (sep : Char) (cs : List Char) :
    ∀ w ∈ cs.splitOn sep, sep ∉ w := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    split
    · simpa using ih
    · next hc =>
      cases h : cs.splitOn sep with
      | nil => simp
      | cons w ws =>
        rw [h] at ih
        have hne : sep ≠ c := fun e => hc (by simp [e])
        simpa [hne] using ih

/-- `segments` characterized: the characters of the segments, joined by `/`, are the characters of
the path, and no segment holds a `/`. It splits at every `/` and nowhere else. -/
theorem segments_char (path : String) :
    List.intercalate ['/'] ((segments path).map String.toList) = path.toList ∧
      ∀ s ∈ segments path, '/' ∉ s.toList := by
  have hmap : (segments path).map String.toList = path.toList.splitOn '/' := by
    simp [segments, List.map_map, Function.comp_def]
  refine ⟨by rw [hmap]; exact List.intercalate_splitOn _, fun s hs => ?_⟩
  exact not_mem_of_mem_splitOn _ _ _ (hmap ▸ List.mem_map_of_mem hs)

def evalWorkDirs : List String := ["diff", "mutants", "score", "fixtures", "oracle"]

/-- The extensions of the helper scripts directly below `gate/`. A Lean file is not one. -/
def scriptExts : List String := [".sh", ".py", ".cjs"]

/-- Whether `f` ends with `ext`, on the character lists so that it does not depend on the string
pattern API of the toolchain. -/
def hasSuffix (ext f : String) : Bool := ext.toList.reverse.isPrefixOf f.toList.reverse

def isScript (f : String) : Bool := scriptExts.any (hasSuffix · f)

/-- The folders of captured inputs below `gate/` (read by the gate suites, never compiled). -/
def fixtureDirs : List String := ["workflow-fixtures"]

/-- The table. A folder row needs a file below the folder; the last row makes every path that no
other row names shared. The first two rows keep shared the retired Land files that core's
land-retirement.test.sh checks stay absent: land.sh, land-queue.py and a file under lib/. -/
def narrow : List String → Area
  | ".claude" :: "scripts" :: "lib" :: _ :: _ => .shared
  | [".claude", "scripts", "land.sh"] | [".claude", "scripts", "land-queue.py"] => .shared
  -- The benchmark usage parity fixture invokes the existing local helper.
  | [".agents", "scripts", "pilot-usage.py"] => .shared
  | "docs" :: _ :: _ | "plan" :: _ :: _ | "tasks" :: _ :: _ | "reports" :: _ :: _
  | "research_notes" :: _ :: _ | ".agents" :: _ :: _ | ".cursor" :: _ :: _ | ".claude" :: _ :: _ => .noLane
  | ["README.md"] | ["CLAUDE.md"] | ["AGENTS.md"] => .noLane
  | "eval" :: "cheats" :: _ :: _ => .notKernel
  | "eval" :: d :: _ :: _ => if evalWorkDirs.contains d then .evalWork else .shared
  | ["gate", f] => if isScript f then .gateScript else .notKernel
  | "gate" :: d :: _ :: _ => if fixtureDirs.contains d then .gateScript else .notKernel
  | "gate-test" :: _ :: _ | "examples" :: _ :: _ | "tools" :: _ :: _ | "run" :: _ :: _ => .notKernel
  | _ => .shared

/-- A path's area. A bad segment or a pin name anywhere makes it shared before the table is read. -/
def areaOf (path : String) : Area :=
  if (segments path).any badSegment || (segments path).any pinNames.contains then .shared
  else narrow (segments path)

/-- `gate-tests-0` is in the family `gate-tests`; `core` is its own family. -/
def family (lane : String) : String :=
  let r := lane.toList.reverse
  match r.takeWhile Char.isDigit, r.dropWhile Char.isDigit with
  | _ :: _, '-' :: rest => String.ofList rest.reverse
  | _, _ => lane

/-- The families that read the `gate/` scripts and fixtures. -/
def scriptReaders : List String := ["core", "gate-tests", "lean-tests", "run-tests"]

/-- The jobs the table names. A family it does not name reads everything. -/
def namedJobs : List String :=
  ["eval", "core", "gate-tests", "lean-tests", "run-tests", "cheat-shard", "accept", "build", "kernel"]

/-- Whether a job of the family reads files of the area. `build` is the build job: every lane
takes its tree, so it reads only what every lane reads but `kernel`, which takes only core's
packages from it. A family no row names reads everything. -/
def reads (f : String) : Area → Bool
  | .shared => true
  | .notKernel => f != "kernel"
  | .evalWork => f == "eval" || !namedJobs.contains f
  | .gateScript => scriptReaders.contains f || !namedJobs.contains f
  | .noLane => !namedJobs.contains f

def needed (paths : List String) (lane : String) : Bool :=
  paths.isEmpty || paths.any fun p => reads (family lane) (areaOf p)

/-- The lanes a run needs. An empty diff selects every lane. -/
def select (lanes paths : List String) : List String := lanes.filter (needed paths)

/-- The tracked files a job deletes before its first step: those of areas it does not read. -/
def drop (job : String) (files : List String) : List String :=
  files.filter fun f => !reads (family job) (areaOf f)

/-- A job's view of a tree (path to contents): the files of the areas it reads. -/
def project (job : String) (tree : String → Option α) : String → Option α :=
  fun p => if reads (family job) (areaOf p) then tree p else none

/-! ## What the selection guarantees -/

theorem select_sublist : (select lanes paths).Sublist lanes := List.filter_sublist

theorem select_nil : select lanes [] = lanes := by simp [select, needed]

theorem reads_shared : reads f .shared = true := by simp [reads]

/-- Which areas a job reads, on every input: the shared area always, the area of the gate, tests,
examples, tools, runner and cheat corpus for every job but `kernel`, the eval family's own area, the
`gate/` scripts for the four families that read them, and everything for a family the table does
not name. -/
theorem reads_iff : reads f a = true ↔ a = .shared ∨ (f ≠ "kernel" ∧ a = .notKernel) ∨
    (f = "eval" ∧ a = .evalWork) ∨ (f ∈ scriptReaders ∧ a = .gateScript) ∨ f ∉ namedJobs := by
  cases a <;> by_cases hk : f = "kernel" <;> simp_all [reads, namedJobs, scriptReaders]

/-- The files a job deletes are exactly the tracked files of areas it does not read. -/
theorem mem_drop : f ∈ drop job files ↔ f ∈ files ∧ reads (family job) (areaOf f) = false := by
  simp [drop]

theorem mem_select : l ∈ select lanes paths ↔
    l ∈ lanes ∧ (paths = [] ∨ ∃ p ∈ paths, reads (family l) (areaOf p) = true) := by
  simp [select, needed, List.isEmpty_iff]

/-- A changed shared path selects every lane, so a trust-path change skips nothing. -/
theorem select_shared (h : ∃ p ∈ paths, areaOf p = .shared) : select lanes paths = lanes := by
  obtain ⟨p, hp, ha⟩ := h
  apply List.filter_eq_self.mpr
  intro l _
  simp only [needed, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨p, hp, by rw [ha]; exact reads_shared⟩

/-- Lanes of one family are selected together, so prove may test a family by one member. -/
theorem select_family (h₁ : l₁ ∈ lanes) (h₂ : l₂ ∈ lanes) (hf : family l₁ = family l₂) :
    l₁ ∈ select lanes paths ↔ l₂ ∈ select lanes paths := by
  simp only [mem_select, hf, h₁, h₂, true_and]

/-- A lane that select leaves out reads the area of no changed path. -/
theorem skip_sound (hl : l ∈ lanes) (hs : l ∉ select lanes paths) :
    paths ≠ [] ∧ ∀ p ∈ paths, reads (family l) (areaOf p) = false := by
  have h := fun h' => hs (mem_select.mpr ⟨hl, h'⟩)
  refine ⟨fun hp => h (Or.inl hp), fun p hp => ?_⟩
  cases hr : reads (family l) (areaOf p)
  · rfl
  · exact absurd (Or.inr ⟨p, hp, hr⟩) h

/-- The selection theorem. When every path on which the base and the merge commit differ is in
the diff, a lane that select leaves out sees the same files at both. -/
theorem skipped_lane_sees_base (hl : l ∈ lanes) (hs : l ∉ select lanes paths)
    (hd : ∀ p, base p ≠ head p → p ∈ paths) : project l base = project l head := by
  funext p
  unfold project
  split
  · next hr =>
    apply Classical.byContradiction
    intro hne
    have := (skip_sound hl hs).2 p (hd p hne)
    rw [hr] at this
    contradiction
  · rfl

/-- The projection and the selection agree: a skipped lane would have deleted every changed path. -/
theorem skipped_lane_drops (hl : l ∈ lanes) (hs : l ∉ select lanes paths) (hp : p ∈ paths)
    (hf : p ∈ files) : p ∈ drop l files := by
  simp [drop, hf, (skip_sound hl hs).2 p hp]

/-! ## The classification fails closed -/

/-- Only a row of the table makes a path anything but shared, and only when the path has no bad
segment and no pin name. -/
theorem not_shared (h : areaOf path ≠ .shared) :
    narrow (segments path) = areaOf path ∧ (segments path).any badSegment = false ∧
      (segments path).any pinNames.contains = false := by
  unfold areaOf at *
  split at h
  · exact absurd rfl h
  · next hc =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    simp [hc]

/-- A path the table makes shared is shared. -/
theorem shared_of_narrow (h : narrow (segments path) = .shared) : areaOf path = .shared := by
  unfold areaOf; split <;> simp_all

/-- A path with a pin name in any segment is shared. -/
theorem pin_shared (hs : s ∈ segments path) (h : s ∈ pinNames) : areaOf path = .shared := by
  unfold areaOf
  have : (segments path).any pinNames.contains = true :=
    List.any_eq_true.mpr ⟨s, hs, List.elem_iff.mpr h⟩
  simp [this]

/-- A path the table makes shared or `notKernel` is one of the two: every job but `kernel` reads it. -/
theorem wide_of_narrow (h : narrow (segments path) = .shared ∨ narrow (segments path) = .notKernel) :
    areaOf path = .shared ∨ areaOf path = .notKernel := by
  unfold areaOf; split <;> simp_all

/-- The trust roots of the brief (with `examples/`, which every lane reads). `gate/` is not here:
its two narrow rows are the theorems below. -/
def trustRoots : List String :=
  ["gate-test", "core", "examples", ".github", "lean-toolchain",
   "lakefile.toml", "lake-manifest.json"]

/-- The trust roots that `kernel` reads too: core, the workflow side and the pins. -/
def kernelRoots : List String := ["core", ".github", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]

/- `trust_wide` and `kernel_shared` are vacuous for an empty list, so these pin the lists. -/
#guard trustRoots.length == 7
#guard ["gate-test", "core", "examples", ".github", "lean-toolchain",
  "lakefile.toml", "lake-manifest.json"].all trustRoots.contains
#guard kernelRoots.length == 5 && kernelRoots.all trustRoots.contains

/-- Production tools, their test sources and shared helpers select every lane but `kernel`. -/
theorem tools_wide (hs : segments path = "tools" :: rest) :
    areaOf path = .shared ∨ areaOf path = .notKernel := by
  apply wide_of_narrow
  rw [hs]
  cases rest <;> simp [narrow]

theorem usage_shared (hs : segments path = [".agents", "scripts", "pilot-usage.py"]) :
    areaOf path = .shared := by
  apply shared_of_narrow
  rw [hs]
  rfl

/-- Every path at or below a trust root selects every lane but possibly `kernel`. This covers the
selection logic's workflow side (`.github/`) and every spec path. -/
theorem trust_wide (hs : segments path = r :: rest) (h : r ∈ trustRoots) :
    areaOf path = .shared ∨ areaOf path = .notKernel := by
  apply wide_of_narrow
  rw [hs]
  simp only [trustRoots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases rest <;> simp [narrow]

/-- Every path at or below core, `.github/` or a root pin is shared, so it selects every lane,
`kernel` included. -/
theorem kernel_shared (hs : segments path = r :: rest) (h : r ∈ kernelRoots) :
    areaOf path = .shared := by
  apply shared_of_narrow
  rw [hs]
  simp only [kernelRoots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [narrow]

/-- Both test drivers use the same data. Build must keep it for the runner archive. -/
theorem contracts_shared (hs : segments path = "tests" :: "contracts" :: rest) :
    areaOf path = .shared := by
  apply shared_of_narrow
  rw [hs]
  simp [narrow]

/-- Below `gate/`, a file that is not a script directly below it selects every lane but `kernel`:
`Main.lean`, every other file of the folder itself; a lakefile is shared by its pin name. -/
theorem gate_file_wide (hs : segments path = ["gate", f]) (h : isScript f = false) :
    areaOf path = .shared ∨ areaOf path = .notKernel := by
  apply wide_of_narrow
  rw [hs]
  simp [narrow, h]

/-- Every path two or more folders below `gate/` selects every lane but `kernel` unless its first
folder is a fixture folder: every Lean module of the gate (`gate/MitosGate/`), the vendored parser
(`gate/vendor/`), and any folder that is added later. This includes the selection logic itself,
`gate/MitosGate/Workflow/CiSelect.lean`. -/
theorem gate_deep_wide (hs : segments path = "gate" :: d :: x :: xs) (hd : d ∉ fixtureDirs) :
    areaOf path = .shared ∨ areaOf path = .notKernel := by
  apply wide_of_narrow
  rw [hs]
  simp [narrow, hd]

/-- The Lean modules of the gate select every lane but `kernel`. -/
theorem gate_modules_wide (hs : segments path = "gate" :: "MitosGate" :: x :: xs) :
    areaOf path = .shared ∨ areaOf path = .notKernel :=
  gate_deep_wide hs (by simp [fixtureDirs])

/-- Every path below `eval/cheats/` selects every lane but `kernel`. -/
theorem cheats_wide (hs : segments path = "eval" :: "cheats" :: rest) :
    areaOf path = .shared ∨ areaOf path = .notKernel := by
  apply wide_of_narrow
  rw [hs]
  cases rest <;> simp [narrow]

/-- The retired Land scripts that core's guard reads are shared. -/
theorem land_shared (hs : segments path = [".claude", "scripts", n])
    (h : n = "land.sh" ∨ n = "land-queue.py") : areaOf path = .shared := by
  apply shared_of_narrow
  rw [hs]
  rcases h with rfl | rfl <;> simp [narrow]

def knownFamilies : List String :=
  ["core", "eval", "gate-tests", "lean-tests", "run-tests", "cheat-shard", "accept", "kernel"]

/-- A change of only `noLane` paths starts no lane of a known family. -/
theorem noLane_selects_none (hk : ∀ l ∈ lanes, family l ∈ knownFamilies)
    (h : ∀ p ∈ paths, areaOf p = .noLane) (hne : paths ≠ []) : select lanes paths = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro l hl
  have hf := hk l hl
  simp only [needed, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, not_or, not_exists,
    not_and]
  refine ⟨hne, fun p hp => ?_⟩
  rw [h p hp]
  simp only [knownFamilies, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf <;> simp [hf, reads, namedJobs]

/-- A change of only eval-tooling paths starts no lane of a known family but `eval`. -/
theorem evalWork_selects_only_eval (hk : ∀ l ∈ lanes, family l ∈ knownFamilies)
    (h : ∀ p ∈ paths, areaOf p = .evalWork) (hne : paths ≠ []) (hl : l ∈ select lanes paths) :
    family l = "eval" := by
  obtain ⟨hlane, hp⟩ := mem_select.mp hl
  rcases hp with hp | ⟨p, hp, hr⟩
  · exact absurd hp hne
  · have hf := hk l hlane
    rw [h p hp] at hr
    simp only [knownFamilies, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf | hf | hf | hf | hf | hf | hf <;> simp_all [reads, namedJobs]

/-- A change of only `gate/` script and fixture paths starts no lane of a known family but the four
that read them: `core`, `gate-tests`, `lean-tests` and `run-tests`. -/
theorem gateScript_selects_only_readers (hk : ∀ l ∈ lanes, family l ∈ knownFamilies)
    (h : ∀ p ∈ paths, areaOf p = .gateScript) (hne : paths ≠ []) (hl : l ∈ select lanes paths) :
    family l ∈ scriptReaders := by
  obtain ⟨hlane, hp⟩ := mem_select.mp hl
  rcases hp with hp | ⟨p, hp, hr⟩
  · exact absurd hp hne
  · have hf := hk l hlane
    rw [h p hp] at hr
    simp only [knownFamilies, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf | hf | hf | hf | hf | hf | hf <;> simp_all [reads, namedJobs, scriptReaders]

/-- A change of a path that only `kernel` leaves out starts every lane but `kernel`. -/
theorem notKernel_selects_all_but_kernel (h : ∃ p ∈ paths, areaOf p = .notKernel)
    (hl : l ∈ lanes) (hf : family l ≠ "kernel") : l ∈ select lanes paths := by
  obtain ⟨p, hp, ha⟩ := h
  exact mem_select.mpr ⟨hl, Or.inr ⟨p, hp, by rw [ha]; simp [reads, hf]⟩⟩

/-- `kernel` runs only when the diff is empty or changes a shared path: core, the toolchain, a pin,
`.github/` or a path no row names. -/
theorem kernel_needs_shared (hl : l ∈ select lanes paths) (hf : family l = "kernel") :
    paths = [] ∨ ∃ p ∈ paths, areaOf p = .shared := by
  obtain ⟨-, hp⟩ := mem_select.mp hl
  rcases hp with hp | ⟨p, hp, hr⟩
  · exact Or.inl hp
  · refine Or.inr ⟨p, hp, ?_⟩
    rw [hf] at hr
    cases ha : areaOf p <;> simp_all [reads, namedJobs, scriptReaders]

/-! ## Fixtures, from real pull requests -/

def ciLanes : List String :=
  ["core", "kernel", "eval", "eval-1", "gate-tests-0",
   "lean-tests-0", "lean-tests-1", "lean-tests-2", "lean-tests-3", "run-tests-0", "cheat-shard-0", "cheat-shard-1", "cheat-shard-2",
   "accept"]

/-- Every lane of `ci-lane.sh --lanes` is in a family that the table names, so the three
`*_selects_*` theorems above apply to the real lane list. -/
theorem ciLanes_known : ∀ l ∈ ciLanes, family l ∈ knownFamilies := by decide

/-- Each configured PR worker projects the same files as the serial control. -/
def acceptWorkers (n : Nat) := (List.range n).map fun k => "accept-" ++ Nat.repr k

def prLanes (n : Nat) := ciLanes.dropLast ++ acceptWorkers n

theorem workerFamily {n : Nat} {j : String} (h : j ∈ acceptWorkers n) :
    family j = "accept" ∧ j ≠ "accept" := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  have digits : ∀ c ∈ (Nat.toDigits 10 k).reverse, Char.isDigit c = true :=
    fun _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) (List.mem_reverse.mp hc)
  constructor
  · simp only [family]
    rw [String.toList_append, Nat.toList_repr, List.reverse_append,
      List.takeWhile_append_of_pos digits, List.dropWhile_append_of_pos digits]
    cases h : (Nat.toDigits 10 k).reverse with
    | nil => exact absurd h (List.reverse_ne_nil_iff.mpr Nat.toDigits_ne_nil)
    | cons => rfl
  · intro eq
    have h := congrArg String.toList eq
    rw [String.toList_append] at h
    have len := congrArg List.length h
    rw [List.length_append] at len
    change 7 + _ = 6 at len
    omega

theorem prLanes_known (n : Nat) : ∀ l ∈ prLanes n, family l ∈ knownFamilies := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact (show ∀ j ∈ ciLanes.dropLast, family j ∈ knownFamilies by decide) l h
  · rw [(workerFamily h).1]; decide

theorem acceptWorker {n : Nat} {j : String} (h : j ∈ acceptWorkers n) :
    j ∈ prLanes n ∧ j ∉ ciLanes ∧ family j = "accept" ∧ j ≠ "accept" := by
  obtain ⟨hf, ne⟩ := workerFamily h
  have only : ∀ l ∈ ciLanes, family l = "accept" → l = "accept" := by decide
  exact ⟨List.mem_append_right _ h, fun hj => ne (only j hj hf), hf, ne⟩

theorem sameReaders (paths files : List String) {n : Nat} {job : String}
    (h : job ∈ acceptWorkers n) :
    (job ∈ select (prLanes n) paths ↔ "accept" ∈ select ciLanes paths) ∧
    drop job files = drop "accept" files := by
  have mem := (acceptWorker h).1
  have hf : family job = family "accept" := (workerFamily h).1
  have old : "accept" ∈ ciLanes := by decide
  simp only [mem_select, mem, old, drop, hf, true_and]

/- #1002, the plan PR of the owner's ask: no lane; rules, prove and gate run. -/
#guard select ciLanes ["docs/process.md", "plan/phase-3.md"] == []
/- #922 and #786: hooks, skills, the roster, the pre-PR check, plan-tasks.pending: no lane. -/
#guard select ciLanes [".agents/scripts/agents-roster.tsv", ".claude/hooks/pr-state.sh",
  ".claude/skills/kitimark-mode/SKILL.md", ".claude/scripts/pre-pr-check.sh",
  ".claude/scripts/plan-tasks.pending", "README.md", "CLAUDE.md", "AGENTS.md",
  "tasks/P2-021/run.py", "reports/x.md", "research_notes/y.md", ".cursor/rules/z.mdc"] == []
/- #783: the hook `pr-state.sh` and its test. No lane today, and the PR the table would have got wrong
on 1 December: the gate-tests suite `gate/provenance-hook-test.sh` (#736 to #916) ran `pr-state.test.sh`
from the working tree. Projection is what keeps such a reader honest: the gate-tests lane drops both. -/
#guard select ciLanes [".claude/hooks/pr-state.sh", ".claude/hooks/pr-state.test.sh",
  ".claude/skills/kitimark-mode/SKILL.md", ".agents/scripts/agents-roster.tsv"] == []
#guard ["tools/Bench/Acceptance.lean", "tools/BenchTest/Suite/Trial.lean",
    "gate-test/MitosGateTest/Suite/Vendor.lean", "gate/MitosGate/Vendor.lean",
    "tools/TestSupport/Shared.lean", "tools/TestSupport/Offline.lean",
    "tools/PRTest/Suite/Land.lean", "tools/PR/Main.lean"].all fun p =>
  select ciLanes [p] == ciLanes.erase "kernel" && drop "build" [p] == [] &&
    (ciLanes.erase "kernel").all fun lane => drop lane [p] == []
#guard [".github/scripts/vendor-provenance.test.sh", ".github/scripts/land-command/land.py",
    ".agents/scripts/pilot-usage.py"].all fun p =>
  select ciLanes [p] == ciLanes && drop "build" [p] == [] && ciLanes.all fun lane => drop lane [p] == []

#guard drop "gate-tests-0" [".claude/hooks/pr-state.sh", ".claude/hooks/pr-state.test.sh",
  "gate/land_capture.py", ".claude/scripts/land.sh"] == [".claude/hooks/pr-state.sh", ".claude/hooks/pr-state.test.sh"]
#guard [".github/scripts/land-command/test_land.py", "gate/workflow-tree-check.py",
    "gate/vendor-test.sh", "gate/workflow-fixtures/cases.json"].all fun path =>
  (select ciLanes [path]).contains "gate-tests-0" && drop "gate-tests-0" [path] == []

/- #311 and #547: mutants and scorecard work runs the eval lane only. -/
#guard select ciLanes ["eval/mutants/Mutants/Output.lean", "eval/score/Score/Nightly.lean",
  "eval/diff/cases/x/module.json", "eval/fixtures/a/labels.tsv", "eval/oracle/refresh.sh",
  "docs/process.md"] == ["eval", "eval-1"]
/- #1000, #858, #848: gate helper scripts and fixtures: the four families that read them. -/
#guard select ciLanes ["gate/workflow-tree-check.py", "plan/phase-3.md"] ==
  ["core", "gate-tests-0", "lean-tests-0", "lean-tests-1",
   "lean-tests-2", "lean-tests-3", "run-tests-0"]
#guard select ciLanes ["gate/land_capture.py", "gate/test_land_capture.py",
  "gate/workflow-fixtures/placement-land-336.yml",
  "gate/app-token-input-contract.test.cjs", "tasks/x.md"] ==
  ["core", "gate-tests-0", "lean-tests-0", "lean-tests-1",
   "lean-tests-2", "lean-tests-3", "run-tests-0"]
/- A gate Lean module, `Main.lean`, the vendored parser, an unknown folder or a script in a folder
no row names: every lane but `kernel`. A lakefile, a bad segment or `gate` itself: every lane.
#988 is the PR whose Sandbox.lean an import-closure rule would have missed. -/
#guard [["gate/MitosGate/Sandbox.lean", "gate/MitosGate/SandboxCli.lean"],
    ["gate/Main.lean"], ["gate/vendor/l4yaml/Parser.lean"], ["gate/new-folder/x.sh"],
    ["gate/workflow-fixtures"], ["gate/x.lean"],
    ["gate/MitosGate/Workflow/CiSelect.lean", "docs/process.md"], ["gate/run.bash"]].all
  (select ciLanes · == ciLanes.erase "kernel")
#guard [["gate/lakefile.toml"], ["gate/sub/lakefile.toml"],
    ["gate/workflow-fixtures/../Main.lean"], ["gate/workflow-fixtures//x.yml"], ["gate"]].all
  (select ciLanes · == ciLanes)
/- The gate, its tests, the cheat corpus, the example workspace and the runner: every lane but
`kernel`, which replays core alone. -/
#guard [["gate/Main.lean"], ["docs/process.md", "gate/MitosGate/Lint.lean"],
    ["gate-test/MitosGateTest/Discover.lean"], ["eval/cheats/lib_trace_term/expect"],
    ["examples/acme/Models/GoLex.lean"], ["gate/MitosGate/Workflow/CiSelect.lean"],
    ["run/RunTest.lean"]].all (select ciLanes · == ciLanes.erase "kernel")
/- Core, the workflow side, every lakefile or pin name anywhere, and every unknown path: every lane,
`kernel` included. -/
#guard [["core/Mitos/Core/Spec.lean"], [".github/workflows/ci.yml"], [".claude/scripts/land.sh"],
    ["examples/acme/lakefile.toml"], ["gate-test/MitosGateTest/Suite/X.lean", "core/Mitos/Impl/Resolve.lean"], [".claude/scripts/lib/land-snapshot.sh"], ["lean-toolchain"],
    ["eval/score/lakefile.toml"], ["docs/lakefile.toml"], ["tasks/x/.gitattributes"],
    ["docs/.gitignore"], ["plan/lakefile.lean"], ["docs/a/lake-manifest.json"], ["research_notes/.gitmodules"],
    ["docs/a/lean-toolchain"], ["eval/diff/lean-toolchain"], [".claude/hooks/lakefile.toml"],
    ["eval/diff"], ["eval/oracle"], ["eval/mutants/.gitignore"],
    ["Makefile"], ["ops/other.json"], ["Docs/process.md"], ["docs"], ["docs/../gate/Main.lean"],
    ["docs//x.md"], ["eval/new-thing/x"], []].all (select ciLanes · == ciLanes)
#guard
  let inputs := ["tests/contracts/extract.json", "tests/contracts/run.jsonl",
    "tests/contracts/web/go.mod", "tests/contracts/sdk/go.mod", "run/RunTest/mkfixtures.sh",
    "core/MitosProtocol/Identifier.lean", "core/MitosProtocol/PathClass.lean",
    "core/MitosProtocol/PathList.lean", "core/MitosProtocol/ByteSplit.lean"]
  (inputs.all fun p => (select ciLanes [p]).erase "kernel" == ciLanes.erase "kernel") &&
    ("build" :: ciLanes.erase "kernel").all fun job => drop job inputs == []
/- `kernel` keeps core, the pins and `.github/`, and drops the gate, the cheat corpus, the example
workspace and every file no lane reads. -/
#guard drop "kernel" ["core/Mitos/Core.lean", "gate/MitosGate/Lint.lean",
    "examples/acme/Plugins/GoMod.lean", "lean-toolchain", ".github/scripts/ci-lane.sh",
    "eval/cheats/lib_trace_term/expect", "eval/diff/x", "gate/land_capture.py", "docs/a.md"] ==
  ["gate/MitosGate/Lint.lean", "examples/acme/Plugins/GoMod.lean", "eval/cheats/lib_trace_term/expect",
    "eval/diff/x", "gate/land_capture.py", "docs/a.md"]
/- A lane this table does not know runs on any change. -/
#guard select ["core", "new-lane-0"] ["docs/process.md"] == ["new-lane-0"]
#guard drop "eval" ["gate/Main.lean", "eval/diff/x", "docs/a.md", ".claude/scripts/land.sh",
    "gate/land_capture.py"] == ["docs/a.md", "gate/land_capture.py"]
#guard drop "core" ["docs/a.md", "run/Main.lean", ".claude/scripts/land.sh",
  ".claude/scripts/pre-pr-check.sh", "eval/score/S.lean", "gate/land_capture.py"] ==
  ["docs/a.md", ".claude/scripts/pre-pr-check.sh", "eval/score/S.lean"]
#guard drop "cheat-shard" ["gate/land_capture.py", "gate/workflow-fixtures/alias.yml",
  "gate/MitosGate/Lint.lean", "docs/a.md", "eval/score/S.lean"] ==
  ["gate/land_capture.py", "gate/workflow-fixtures/alias.yml", "docs/a.md", "eval/score/S.lean"]
#guard drop "build" ["gate/Main.lean", "eval/score/S.lean", "tasks/x.md", "README.md",
  "gate/land_capture.py"] ==
  ["eval/score/S.lean", "tasks/x.md", "README.md", "gate/land_capture.py"]
#guard ["gate-tests-12", "cheat-shard-0", "core", "lean-tests-"].map family ==
  ["gate-tests", "cheat-shard", "core", "lean-tests-"]
#guard ciLanes.map family == ["core", "kernel", "eval", "eval", "gate-tests", "lean-tests",
  "lean-tests", "lean-tests", "lean-tests", "run-tests", "cheat-shard", "cheat-shard", "cheat-shard", "accept"]

/-! ## The command line that ci-lane.sh calls -/

/-- NUL-separated paths, as `git diff-tree -z` and `git ls-files -z` write them. -/
def readPaths (file : String) : IO (List String) := do
  return ((← IO.FS.readFile file).splitOn "\x00").filter (!·.isEmpty)

def jsonList (xs : List String) : String :=
  "[" ++ ",".intercalate (xs.map fun x => "\"" ++ x ++ "\"") ++ "]"

/-- `select <changed> <result> <lane>...` writes the lanes a run needs to the file `<result>`, as a
JSON list. `drop <tracked> <result> <job>` writes the tracked files the job deletes to `<result>`, each
ended by NUL. Nothing goes to stdout, which Lean's own messages share: `ci-lane.sh` fails the call on any
byte there. -/
def cli : List String → IO UInt32
  | "select" :: changed :: result :: lanes => do
    IO.FS.writeFile result (jsonList (select lanes (← readPaths changed)) ++ "\n")
    return 0
  | ["drop", tracked, result, job] => do
    IO.FS.writeFile result (String.join ((drop job (← readPaths tracked)).map (· ++ "\x00")))
    return 0
  | _ => do
    IO.eprintln "usage: CiSelect select <changed-paths> <result-file> <lane>... | drop <tracked-paths> <result-file> <job>"
    return 2

end MitosGate.Workflow.CiSelect
