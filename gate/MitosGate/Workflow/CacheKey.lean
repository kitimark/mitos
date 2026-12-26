module

public import MitosGate.Yaml
public import MitosGate.Util
public import MitosGate.Workflow.PinNode

public section

namespace MitosGate.Workflow.CacheKey

open Yaml PinNode Base.Text

/-!
`mitos-gate workflow cache-key <repo-root>`: only `main-cache.yml` saves the Lean tree, and it does
so on main alone; `ci.yml` builds the tree as `main-cache.yml` does and hands it to its lanes and to
`prove`; the setup action keys the tree on every toolchain and manifest, computes the key before any
tree is restored or unpacked, and falls back to main's newest tree. This replaces
`.github/scripts/cache-key.test.sh` and its 27 mutations.

The counts of the three cache actions are counts of text over every file under `.github/workflows`
and `.github/actions`, as the script's `grep -rhoE` made them. Everything the script read out of a
workflow with `awk` and `grep -x` is read from the YAML reader's tree instead: the writer is
compared with the one it must be and the jobs and steps are looked up by key. The files that name
the tree artifact are those whose text has `name: lake-tree` (every file, as the script's `grep -F`
read them) and those with a decoded `name` of it. A file the reader refuses is a problem.
The check prints the first problem only, as the script stopped at its first `fail`.
-/

/-- The text that `.github/workflows/main-cache.yml` must decode to, as the script's heredoc gave it. -/
def writer : String := r#"name: main-cache

on:
  push:
    branches: [main]
  workflow_run:
    workflows: [Land]
    types: [completed]
  workflow_dispatch:

permissions: {}

jobs:
  dispatch:
    if: >-
      (github.event.workflow_run.event == 'issue_comment' || github.event.workflow_run.event == 'workflow_run') &&
      github.event.workflow_run.conclusion == 'success'
    runs-on: ubuntu-24.04
    timeout-minutes: 5
    permissions:
      actions: write
    steps:
      - env:
          GH_TOKEN: ${{ github.token }}
          GH_REPO: ${{ github.repository }}
        run: gh workflow run main-cache.yml --ref main

  build:
    if: github.ref == 'refs/heads/main' && github.event_name != 'workflow_run'
    concurrency:
      group: main-cache
    runs-on: ubuntu-24.04
    timeout-minutes: 30
    permissions:
      contents: read
    env:
      LAKE_NO_CACHE: '1'
    steps:
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0
        with:
          persist-credentials: false
      - id: setup
        uses: ./.github/actions/setup
        with:
          tree: cache
      - name: Build the gate once, and pack the tree
        run: .github/scripts/ci-lane.sh build
      - name: Save the tree as main's cache
        if: github.ref == 'refs/heads/main'
        uses: actions/cache/save@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0
        with:
          path: ${{ runner.temp }}/lake-tree.tar.zst
          key: ${{ steps.setup.outputs.key }}
      - name: Fail unless main's cache now holds this key
        uses: actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830 # v4.3.0
        with:
          path: ${{ runner.temp }}/lake-tree.tar.zst
          key: ${{ steps.setup.outputs.key }}
          lookup-only: true
          fail-on-cache-miss: true

      - name: Lint the plugins before building the example workspace
        run: lake exe mitos-gate accept --all --lint-only
      - name: Build the example workspace in the sandbox
        run: lake exe mitos-gate sandbox build --workspace examples/acme
      - name: Check the scorer can take the sandbox outputs as built
        run: lake --dir eval/score build --no-build acme/Models acme/Plugins
      - name: Publish only the example build for matching eval jobs
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02 # v4.6.2
        with:
          name: acme-build
          path: examples/acme/.lake/build
          include-hidden-files: true
          if-no-files-found: error
          retention-days: 1
          overwrite: true
"#

def ciPath : String := ".github/workflows/ci.yml"
def writerPath : String := ".github/workflows/main-cache.yml"
def setupPath : String := ".github/actions/setup/action.yml"

def treeFile : String := "${{ runner.temp }}/lake-tree.tar.zst"
def keyPrefix : String := "lake-tree-${{ hashFiles('**/lean-toolchain', '**/lake-manifest.json') }}-"
def setupUse : String := "./.github/actions/setup"

/-- How often `pat` occurs in the text of every file. -/
def occurrences (pat : String) (files : List (String × String)) : Nat :=
  (files.map fun (_, text) => count pat.toList text.toList).sum

private def textAt (n : Node) (p : List Seg) : Option String :=
  match n.get? p with
  | some (.text t) => some t
  | _ => none

private def stepsAt (d : Doc) (p : List Seg) : List Node :=
  match d.root.get? p with
  | some (.seq xs) => xs
  | _ => []

private def jobSteps (d : Doc) (job : String) : List Node :=
  stepsAt d [.key "jobs", .key job, .key "steps"]

private def actionSteps (d : Doc) : List Node := stepsAt d [.key "runs", .key "steps"]

private def stepWith (s : Node) (key value : String) : Bool :=
  textAt s [.key "with", .key key] == some value

private def setupStep (s : Node) (tree : String) : Bool :=
  textAt s [.key "uses"] == some setupUse && stepWith s "tree" tree

/-- The index of the last step whose name begins with `name`. -/
private def lastNamed (steps : List Node) (name : String) : Option Nat :=
  ((steps.zipIdx.filter fun (s, _) =>
    (textAt s [.key "name"]).any fun t => List.isPrefixOf name.toList t.toList).map Prod.snd).getLast?

/-- The workflow starts on the completion of the workflow named `Land`. -/
def followsLand (d : Doc) : Bool :=
  match d.root.get? [.key "on", .key "workflow_run", .key "workflows"] with
  | some (.seq xs) => xs.any fun | .text "Land" => true | _ => false
  | some (.text "Land") => true
  | _ => false

/-- The workflow starts on another workflow's run: its `on` has `workflow_run`. -/
def followsAnother (d : Doc) : Bool :=
  match d.root.get? [.key "on"] with
  | some (.map es) => es.any (·.1 == "workflow_run")
  | some (.seq xs) => xs.any fun | .text "workflow_run" => true | _ => false
  | some (.text "workflow_run") => true
  | _ => false

private def lastTwo (l : Leaf) : Option (String × String) :=
  match l.path.reverse with
  | .key k :: .key w :: _ => some (w, k)
  | _ => none

/-- A decoded `name` that begins `lake-tree`, at any depth. -/
def namesTree (d : Doc) : Bool :=
  d.leaves.any fun l => match l.path.getLast?, l.value with
    | some (.key "name"), .text v => List.isPrefixOf "lake-tree".toList v.toList
    | _, _ => false

/-- The `with: name: lake-tree` entries of the steps of `job`, or of every job. -/
def treeNames (d : Doc) (job : Option String) : Nat :=
  (d.leaves.filter fun l =>
    l.value == .text "lake-tree" && lastTwo l == some ("with", "name") &&
      job.all fun j => l.path.take 2 == [.key "jobs", .key j]).length

/-- A `save` or a `cache` key, with any value or none, at any depth: the retired inputs of the setup
action. A decoded tree cannot tell `cache:` from `cache: ''`, so both are refused (the script
refused only the second). -/
def retiredInput (d : Doc) : Bool :=
  d.leaves.any fun l => match l.path.getLast? with
    | some (.key k) => k == "save" || k == "cache"
    | _ => false

/-- The file names the tree artifact: its text has `name: lake-tree`, as the script's `grep -F` read
every file under the two directories, or it decodes to a `name` that begins `lake-tree`. -/
def namesTreeFile (text : String) (d : Option Doc) : Bool :=
  hasSub "name: lake-tree".toList text.toList || d.any namesTree

private def isYaml (path : String) : Bool :=
  let cs := path.toList
  ".yml".toList.isSuffixOf cs || ".yaml".toList.isSuffixOf cs

private theorem isYaml_eq (path : String) :
    isYaml path = (path.endsWith ".yml" || path.endsWith ".yaml") := by
  rw [Bool.eq_iff_iff]
  simp only [isYaml, Bool.or_eq_true,
    List.isSuffixOf_iff_suffix, String.endsWith_eq_endsWith_toSlice,
    String.Slice.endsWith_string_iff, String.copy_toSlice]

/-- The decoded files, and the refusal of each file the reader refused. -/
private def read (files : List (String × String)) :
    List (String × Doc) × List String :=
  files.foldl (fun (docs, bad) (path, text) =>
    if !isYaml path then (docs, bad) else
    match Yaml.read text with
    | .ok d => (docs ++ [(path, d)], bad)
    | .error r => (docs, bad ++ [path ++ r.render])) ([], [])

/-- The three counts of the cache actions and what they must be, in the script's order. -/
def counts (files : List (String × String)) : List (Bool × String) :=
  [ (occurrences "actions/cache/save@" files == 1, "not exactly one tree save"),
    (occurrences "actions/cache/restore@" files == 2,
      "not exactly one tree restore besides main-cache's lookup"),
    (occurrences "actions/cache@" files == 1, "a cache other than the bubblewrap .deb") ]

/-- Every other rule, in the script's order, over the decoded files. -/
def rules (files : List (String × String)) (docs : List (String × Doc)) (expected : Option Doc) :
    List (Bool × String) :=
  let ci := docs.lookup ciPath
  let wr := docs.lookup writerPath
  let su := docs.lookup setupPath
  let build := (ci.map (jobSteps · "build")).getD []
  let steps := (su.map actionSteps).getD []
  let ciText := (files.lookup ciPath).getD ""
  let followers := (docs.filter fun (p, d) => List.isPrefixOf ".github/workflows/".toList p.toList &&
    followsLand d).map Prod.fst
  let namers := (files.filter fun (p, text) => namesTreeFile text (docs.lookup p)).map Prod.fst
  let namers := namers.toArray.qsort (· < ·) |>.toList
  let key := lastNamed steps "Key of this commit"
  let restore := lastNamed steps "Restore main"
  let unpack := lastNamed steps "Unpack the tree"
  [ (steps.any (stepWith · "key" "${{ steps.bwrap.outputs.key }}"),
      "the one plain cache is not the bubblewrap .deb"),
    (!hasSub "actions/cache".toList ciText.toList, "ci.yml names a cache action"),
    ((match wr, expected with
      | some w, some e => same w.root e.root
      | _, _ => false), "main-cache.yml is not exactly the main-only writer"),
    (followers == [writerPath], "a workflow other than main-cache follows Land"),
    (!(ci.any followsAnother), "ci.yml follows another workflow"),
    (build.any (textAt · [.key "run"] == some ".github/scripts/ci-lane.sh build"),
      "ci's build job does not build as main-cache does"),
    (build.any (setupStep · "cache"), "ci's build job does not start from main's tree"),
    (build.any (stepWith · "path" treeFile), "build does not hand over the packed tree"),
    (steps.any (textAt · [.key "env", .key "PREFIX"] == some keyPrefix),
      "the key does not hash every toolchain and manifest"),
    (steps.any (stepWith · "path" treeFile), "setup restores another path"),
    (steps.any (stepWith · "restore-keys" "${{ steps.key.outputs.prefix }}"),
      "setup does not fall back to main's newest tree"),
    (match key, restore, unpack with
      | some k, some r, some u => k < r && r < u
      | _, _, _ => false, "the key is computed after a tree is restored or unpacked"),
    (namers == [setupPath, ciPath], "a workflow other than ci reads or writes lake-tree"),
    ((ci.map (treeNames · none)) == some 2, "ci names lake-tree outside build and prove"),
    ((ci.map (treeNames · (some "prove"))).getD 0 != 0, "prove does not read the build job's tree"),
    (!(docs.any fun (p, d) => List.isPrefixOf ".github/workflows/".toList p.toList && retiredInput d),
      "a workflow passes a retired setup input"),
    (((ci.map (jobSteps · "lane")).getD []).any (setupStep · "artifact"),
      "the lanes do not take this run's tree") ]

/-- The problems of the workflows and the setup action, the first of which the check reports. -/
def problems (files : List (String × String)) : List String :=
  let (docs, refused) := read files
  let expected := (Yaml.read writer).toOption
  let missing := [ciPath, writerPath, setupPath].filter fun p => (docs.lookup p).isNone
  ((counts files).filter (!·.1)).map (·.2) ++ refused ++
    (if refused.isEmpty then missing.map (· ++ " is missing") else []) ++
    ((rules files docs expected).filter (!·.1)).map (·.2)

/-- `none` when every rule holds, and otherwise the problem that the script's first `fail` printed. -/
def check (files : List (String × String)) : Option String := (problems files).head?

theorem check_eq_none_iff (files : List (String × String)) :
    check files = none ↔ problems files = [] := by
  simp [check]

/-- An accepted tree has exactly one save and two restores of the tree, and one plain cache. -/
theorem check_counts (files : List (String × String)) (h : check files = none) :
    occurrences "actions/cache/save@" files = 1 ∧ occurrences "actions/cache/restore@" files = 2 ∧
      occurrences "actions/cache@" files = 1 := by
  have hp := (check_eq_none_iff files).mp h
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hp
  have ok := hp.1.1.1
  simp only [counts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at ok
  simpa using ok

theorem occurrences_eq_zero_iff (files : List (String × String)) (pat : String) (h : pat ≠ "") :
    occurrences pat files = 0 ↔ ∀ f ∈ files, hasSub pat.toList f.2.toList = false := by
  have hp : pat.toList ≠ [] := by simpa [String.toList_eq_nil_iff] using h
  rw [occurrences, List.sum_eq_zero_iff_forall_eq_nat]
  constructor
  · intro hz f hf
    exact (count_eq_zero_iff hp).mp (hz _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  · intro hf n hn
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp hn
    exact (count_eq_zero_iff hp).mpr (hf f hmem)

example : occurrences "actions/cache@" [("a", "uses: actions/cache@x\nuses: actions/cache/save@y")] = 1 := by
  decide +kernel
example : occurrences "actions/cache/save@" [("a", "actions/cache/save@actions/cache/save@")] = 2 := by
  decide +kernel
example : (counts []).all (·.1) = false := by decide +kernel
example : isYaml "a/b.yml" = true := by decide +kernel
example : isYaml "a/b.yaml" = true := by decide +kernel
example : isYaml "a/b.yml.txt" = false := by decide +kernel

/-- Every regular file under `dir`, at any depth, as `rel` and its name: a directory is walked
whatever its depth, and a loop of symlinks ends in the system's error, which `run` turns into exit 2. -/
private partial def collect (dir : System.FilePath) (rel : String) :
    IO (List (String × String)) := do
  let entries ← dir.readDir
  let mut found : List (String × String) := []
  for entry in entries.qsort (·.fileName < ·.fileName) do
    let name := s!"{rel}/{entry.fileName}"
    let kind := (← entry.path.metadata).type
    if kind == .dir then found := found ++ (← collect entry.path name)
    else if kind == .file then
      found := found ++ [(name, ← IO.FS.readFile entry.path)]
  return found

def run (root : System.FilePath) : IO UInt32 := do
  let files ← try
      let w ← collect (root / ".github" / "workflows") ".github/workflows"
      let a ← collect (root / ".github" / "actions") ".github/actions"
      pure (w ++ a)
    catch _ =>
      IO.eprintln "workflow cache-key: workflow or action file IO error"
      return 2
  match check files with
  | none => return 0
  | some problem =>
    IO.eprintln (ciLine ("workflow cache-key: " ++ problem))
    return 1

end MitosGate.Workflow.CacheKey
