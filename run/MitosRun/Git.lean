module

public import MitosRun.Tables
public import MitosRun.CatFile
public import MitosProtocol.ByteSplit
public import Std.Data.HashSet
public import Std.Data.HashMap

@[expose] public section

/-!
`run/MitosRun/Git.lean`: what the runner asks git. A bare clone per repository row,
fetched at its pinned commit; the tree of that commit as `git ls-tree -r -z --full-tree` prints
it; and the bytes of blobs, read through one `git cat-file --batch` (`MitosRun.CatFile`). The
tree reader checks that its entries render back to git's output.
-/

namespace MitosRun

open MitosTable

/-- The modes `git ls-tree -r` prints: a file, an executable file, a symbolic link, a submodule. -/
inductive Mode where
  | file
  | exec
  | link
  | submodule
  deriving DecidableEq, Repr

def Mode.text : Mode → String
  | .file => "100644" | .exec => "100755" | .link => "120000" | .submodule => "160000"

def Mode.objType : Mode → String
  | .submodule => "commit"
  | _ => "blob"

def Mode.all : List Mode := [.file, .exec, .link, .submodule]

def Mode.ofText? (s : String) : Option Mode := Mode.all.find? (·.text == s)

theorem Mode.ofText?_text (m : Mode) : Mode.ofText? m.text = some m := by cases m <;> rfl

/-- One entry of a commit's tree. -/
structure TreeEntry where
  mode : Mode
  oid : String
  path : String
  deriving DecidableEq, Repr

/-- The entry as `git ls-tree -z` prints it, before its NUL. -/
def TreeEntry.line (e : TreeEntry) : String :=
  e.mode.text ++ " " ++ e.mode.objType ++ " " ++ e.oid ++ "\t" ++ e.path

def TreeEntry.Valid (e : TreeEntry) : Prop := validOid e.oid = true ∧ e.path ≠ ""

/-- One entry: the mode, type and id before the first tab, the path after it. Accepted only when
the entry renders back to the line. -/
def TreeEntry.ofLine (s : String) : Except String TreeEntry :=
  match splitStr '\t' s with
  | head :: rest =>
    match splitStr ' ' head with
    | [m, _, oid] =>
      match Mode.ofText? m with
      | none => .error s!"the mode {m} is not a file, a link or a submodule"
      | some mode =>
        let e : TreeEntry := ⟨mode, oid, "\t".intercalate rest⟩
        if !validOid oid then .error s!"`{oid}` is not a 40-digit object id"
        else if e.path.isEmpty then .error "an entry has no path"
        else if e.line != s then .error s!"the entry `{s}` does not read back"
        else .ok e
    | _ => .error s!"`{head}` is not a mode, a type and an object id"
  | [] => .error "an empty entry"

theorem TreeEntry.ofLine_eq_ok {s : String} {e : TreeEntry} (h : TreeEntry.ofLine s = .ok e) :
    s = e.line ∧ e.Valid := by
  unfold TreeEntry.ofLine at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i hv hp hl
              cases h
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hl
              simp only [Bool.not_eq_true', Bool.not_eq_false] at hv
              exact ⟨hl.symm, hv, by simpa [String.isEmpty_iff] using hp⟩
    · cases h
  · cases h

theorem Mode.text_no_space (m : Mode) : ' ' ∉ m.text.toList ∧ '\t' ∉ m.text.toList := by
  cases m <;> decide

theorem Mode.objType_no_space (m : Mode) : ' ' ∉ m.objType.toList ∧ '\t' ∉ m.objType.toList := by
  cases m <;> decide

theorem validOid_no_space {s : String} (h : validOid s = true) :
    ' ' ∉ s.toList ∧ '\t' ∉ s.toList := by
  have := (validOid_iff.1 h).2
  exact ⟨fun hm => by have := this _ hm; revert this; decide,
    fun hm => by have := this _ hm; revert this; decide⟩

/-- The line's head: mode, type and object id, before the first tab. -/
def TreeEntry.head (e : TreeEntry) : String := e.mode.text ++ " " ++ e.mode.objType ++ " " ++ e.oid

theorem TreeEntry.line_eq (e : TreeEntry) : e.line = e.head ++ "\t" ++ e.path := rfl

theorem TreeEntry.head_split {e : TreeEntry} (hv : validOid e.oid = true) :
    splitStr ' ' e.head = [e.mode.text, e.mode.objType, e.oid] := by
  have h1 := Mode.text_no_space e.mode
  have h2 := Mode.objType_no_space e.mode
  have h3 := validOid_no_space hv
  have e1 : e.head = e.mode.text ++ " " ++ (e.mode.objType ++ " " ++ e.oid) := by
    simp [TreeEntry.head, String.append_assoc]
  rw [e1, splitStr_append rfl h1.1]
  have e2 : e.mode.objType ++ " " ++ e.oid = e.mode.objType ++ " " ++ e.oid := rfl
  rw [splitStr_append rfl h2.1]
  unfold splitStr
  rw [List.splitOn_eq_singleton h3.1]
  simp [String.ofList_toList]

theorem TreeEntry.head_no_tab {e : TreeEntry} (hv : validOid e.oid = true) :
    '\t' ∉ e.head.toList := by
  have h1 := Mode.text_no_space e.mode
  have h2 := Mode.objType_no_space e.mode
  have h3 := validOid_no_space hv
  simp only [TreeEntry.head, String.toList_append, List.mem_append, not_or]
  exact ⟨⟨⟨⟨h1.2, by decide⟩, h2.2⟩, by decide⟩, h3.2⟩

theorem TreeEntry.ofLine_line {e : TreeEntry} (hv : e.Valid) : TreeEntry.ofLine e.line = .ok e := by
  obtain ⟨hoid, hpath⟩ := hv
  have hs : splitStr '\t' e.line = e.head :: splitStr '\t' e.path := by
    rw [TreeEntry.line_eq]
    exact splitStr_append rfl (TreeEntry.head_no_tab hoid)
  have hp : "\t".intercalate (splitStr '\t' e.path) = e.path := intercalate_splitStr _
  unfold TreeEntry.ofLine
  rw [hs]
  simp only [TreeEntry.head_split hoid, Mode.ofText?_text, hp, hoid]
  simp [hpath, TreeEntry.line_eq]

theorem TreeEntry.ofLine_eq_ok_iff {s : String} {e : TreeEntry} :
    TreeEntry.ofLine s = .ok e ↔ s = e.line ∧ e.Valid := by
  refine ⟨fun h => TreeEntry.ofLine_eq_ok h, fun ⟨hs, hv⟩ => ?_⟩
  subst hs
  exact TreeEntry.ofLine_line hv

/-- Whether no path of `ps` is in `seen` and no path of `ps` repeats, read once through a hash set
(#1160): `decide ps.Nodup` compares every pair, 7 s on kubernetes's 31,268 paths. -/
def nodupFrom (seen : Std.HashSet String) : List String → Bool
  | [] => true
  | p :: ps => if seen.contains p then false else nodupFrom (seen.insert p) ps

theorem nodupFrom_eq_true_iff {seen : Std.HashSet String} {ps : List String} :
    nodupFrom seen ps = true ↔ ps.Nodup ∧ ∀ p ∈ ps, p ∉ seen := by
  induction ps generalizing seen with
  | nil => simp [nodupFrom]
  | cons p ps ih =>
    unfold nodupFrom
    split
    · rename_i h
      simp only [Bool.false_eq_true, false_iff, not_and, not_forall]
      exact fun _ => ⟨p, List.mem_cons_self, by simpa using h⟩
    · rename_i h
      rw [ih]
      simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or, List.nodup_cons, List.mem_cons,
        forall_eq_or_imp]
      have hp : p ∉ seen := by simpa using h
      constructor
      · rintro ⟨hnd, hall⟩
        exact ⟨⟨fun hm => (hall p hm).1 rfl, hnd⟩, hp, fun q hq => (hall q hq).2⟩
      · rintro ⟨⟨hnm, hnd⟩, -, hall⟩
        exact ⟨hnd, fun q hq => ⟨fun h => hnm (h ▸ hq), hall q hq⟩⟩

/-- `decide ps.Nodup`, in linear expected time. -/
def pathsNodup (ps : List String) : Bool := nodupFrom {} ps

theorem pathsNodup_eq_decide (ps : List String) : pathsNodup ps = decide ps.Nodup := by
  rw [Bool.eq_iff_iff, pathsNodup, nodupFrom_eq_true_iff, decide_eq_true_iff]
  simp [Std.HashSet.not_mem_empty]

/-- The entries of `git ls-tree -r -z --full-tree <commit>`, each followed by a NUL. A path listed
twice is refused (a crafted tree: `git fsck` rejects it, a fetch without `transfer.fsckObjects`
does not). -/
def parseTree (out : String) : Except String (List TreeEntry) := do
  let es ← ((splitStr '\x00' out).dropLast).mapM TreeEntry.ofLine
  if String.join (es.map (·.line ++ "\x00")) != out then throw "the tree listing does not read back"
  if !pathsNodup (es.map (·.path)) then throw "a path is listed twice"
  return es

theorem TreeEntry.line_no_nul_of_ofLine {s : String} {e : TreeEntry} (hs : s = e.line)
    (hnul : '\x00' ∉ s.toList) : '\x00' ∉ e.path.toList := by
  subst hs
  intro hm
  apply hnul
  simp only [TreeEntry.line, String.toList_append, List.mem_append]
  exact Or.inr hm

theorem TreeEntry.line_clean {e : TreeEntry} (hv : e.Valid) (hnul : '\x00' ∉ e.path.toList) :
    '\x00' ∉ e.line.toList := by
  have h1 := Mode.text_no_space e.mode
  have h2 := Mode.objType_no_space e.mode
  have h3 := validOid_clean hv.1
  have h4 := (validOid_iff.1 hv.1).2
  have h5 : '\x00' ∉ e.oid.toList := fun hm => by have := h4 _ hm; revert this; decide
  have h6 : '\x00' ∉ e.mode.text.toList := by cases e.mode <;> decide
  have h7 : '\x00' ∉ e.mode.objType.toList := by cases e.mode <;> decide
  simp only [TreeEntry.line, String.toList_append, List.mem_append, not_or]
  exact ⟨⟨⟨⟨⟨⟨h6, by decide⟩, h7⟩, by decide⟩, h5⟩, by decide⟩, hnul⟩

theorem parseTree_eq_ok_iff {out : String} {es : List TreeEntry} :
    parseTree out = .ok es ↔ out = String.join (es.map (·.line ++ "\x00")) ∧
      (∀ e ∈ es, e.Valid ∧ '\x00' ∉ e.path.toList) ∧ (es.map (·.path)).Nodup := by
  constructor
  · intro h
    unfold parseTree at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i es' hes
      split at h
      · cases h
      · rename_i hj
        split at h
        · cases h
        · rename_i hnd
          cases h
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hj
          simp only [pathsNodup_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not,
            Decidable.not_not] at hnd
          refine ⟨hj.symm, fun e he => ?_, hnd⟩
          obtain ⟨piece, hpiece, hx⟩ := mem_of_mapM_ok hes e he
          obtain ⟨hs, hv⟩ := TreeEntry.ofLine_eq_ok_iff.1 hx
          refine ⟨hv, ?_⟩
          have hmem : piece ∈ (splitStr '\x00' out).dropLast := hpiece
          have hall := List.dropLast_subset _ hmem
          have : piece.toList ∈ out.toList.splitOn '\x00' := by
            unfold splitStr at hall
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hall
            simpa using hq
          exact TreeEntry.line_no_nul_of_ofLine hs (sep_not_mem_split _ _ _ this)
  · rintro ⟨hj, hv, hnd⟩
    have hlines : ∀ l ∈ es.map (fun e => e.line.toList), '\x00' ∉ l := by
      intro l hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      exact TreeEntry.line_clean (hv e he).1 (hv e he).2
    have hsplit : splitStr '\x00' out = (es.map (·.line)) ++ [""] := by
      unfold splitStr
      have : out.toList = ((es.map fun e => e.line.toList).flatMap (· ++ ['\x00'])) := by
        rw [hj]
        simp [String.toList_join, List.flatMap_map]
      rw [this, splitOn_terminated hlines]
      simp [Function.comp_def, String.ofList_toList]
    have hdrop : (splitStr '\x00' out).dropLast = es.map (·.line) := by
      rw [hsplit]; simp
    have hm : (es.map (·.line)).mapM TreeEntry.ofLine = .ok es :=
      mapM_cells (cells := (·.line)) fun e he => TreeEntry.ofLine_line (hv e he).1
    unfold parseTree
    simp only [bind, Except.bind, pure, Except.pure, hdrop, hm]
    have h1 : (String.join (es.map (·.line ++ "\x00")) != out) = false := by simpa using hj.symm
    simp [h1, hnd, pathsNodup_eq_decide]

theorem parseTree_paths_nodup {out : String} {es : List TreeEntry} (h : parseTree out = .ok es) :
    (es.map (·.path)).Nodup := (parseTree_eq_ok_iff.1 h).2.2

/-! ## Git, as a program -/

/-- `git` with no system or global configuration, no hooks and no prompt, in `dir`, with `input`
on its standard input; its standard output as bytes, or why it failed. A `dir` that is not there
is a failure too: since Lean v4.37 the spawn throws there, where git used to exit 255. The input
is written from its own thread, so that git can print while it reads. -/
def gitBytesIn (dir : Option System.FilePath) (args : Array String) (input : ByteArray) :
    IO (Except String ByteArray) := do
  let spawned ← (IO.Process.spawn
    { cmd := "git", args := #["-c", "core.hooksPath=/dev/null"] ++ args, cwd := dir,
      env := #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null"),
        ("GIT_TERMINAL_PROMPT", some "0")],
      stdin := .piped, stdout := .piped, stderr := .piped }).toBaseIO
  let child ← match spawned with
    | .ok child => pure child
    | .error e => return .error s!"git {args.toList.take 2}: {e}"
  let (stdin, child) ← child.takeStdin
  let feed ← IO.asTask (do stdin.write input; stdin.flush) .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let out ← child.stdout.readBinToEnd
  let code ← child.wait
  let fed ← IO.wait feed
  let err ← IO.ofExcept (← IO.wait err)
  if code != 0 then return .error s!"git {args.toList.take 2} exited {code}: {err}"
  if let .error e := fed then return .error s!"git {args.toList.take 2}: writing its input: {e}"
  return .ok out

/-- `git` as `gitBytesIn` runs it, with no standard input; its standard output as bytes, or why it
failed. -/
def gitBytes (dir : Option System.FilePath) (args : Array String) : IO (Except String ByteArray) := do
  let spawned ← (IO.Process.spawn
    { cmd := "git", args := #["-c", "core.hooksPath=/dev/null"] ++ args, cwd := dir,
      env := #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null"),
        ("GIT_TERMINAL_PROMPT", some "0")],
      stdin := .null, stdout := .piped, stderr := .piped }).toBaseIO
  let child ← match spawned with
    | .ok child => pure child
    | .error e => return .error s!"git {args.toList.take 2}: {e}"
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let out ← child.stdout.readBinToEnd
  let code ← child.wait
  let err ← IO.ofExcept (← IO.wait err)
  return if code == 0 then .ok out else .error s!"git {args.toList.take 2} exited {code}: {err}"

/-- Whether `dir` holds the commit `commit`, as a commit object. -/
def holds (dir : System.FilePath) (commit : String) : IO Bool := do
  match ← gitBytes (some dir) #["cat-file", "-e", commit ++ "^{commit}"] with
  | .ok _ => return true
  | .error _ => return false

/-- The bare clone of `r` under `clones`, holding `r.commit` under `refs/mitos/pin`: reused when it
already holds the commit, fetched at depth 1 otherwise. What happened goes to standard error. -/
def fetch (clones : System.FilePath) (r : Repo) : IO (Except String System.FilePath) := do
  let dir := clones / (r.name ++ ".git")
  IO.FS.createDirAll clones
  if (← dir.pathExists) && (← holds dir r.commit) then
    IO.eprintln s!"mitos-run: {r.name}: clone reused"
    return .ok dir
  IO.eprintln s!"mitos-run: {r.name}: fetching {r.commit}"
  if !(← dir.pathExists) then
    if let .error e ← gitBytes none #["init", "--bare", "--quiet", dir.toString] then return .error e
  if let .error e ← gitBytes (some dir)
      #["fetch", "--quiet", "--depth", "1", "--no-tags", "--", r.url, r.commit] then
    return .error e
  if let .error e ← gitBytes (some dir) #["update-ref", "refs/mitos/pin", r.commit] then
    return .error e
  if !(← holds dir r.commit) then return .error s!"the fetch did not give the commit {r.commit}"
  return .ok dir

/-- What `git ls-tree` gives for one commit: the entries whose bytes are UTF-8, and how many are
not, which no `Reading` can name (`Reading.path : String`). -/
structure Listing where
  entries : List TreeEntry
  notUtf8 : Nat

/-- The pieces of `bytes` that a NUL ends. What follows the last NUL is left out: nothing, in git's
output. -/
def splitNul (bytes : ByteArray) : List ByteArray :=
  (MitosProtocol.ByteSplit.split 0 bytes).dropLast

theorem splitNul_eq (bytes : ByteArray) :
    (splitNul bytes).map (·.data.toList) = (bytes.data.toList.splitOn 0).dropLast := by
  rw [splitNul, List.map_dropLast, MitosProtocol.ByteSplit.split_eq]

/-- The entries of the tree of `r.commit` in the clone `dir`: the bytes split at NUL, each piece
decoded, then read by `parseTree` over the pieces that decode. -/
def listTree (dir : System.FilePath) (r : Repo) : IO (Except String Listing) := do
  match ← gitBytes dir #["ls-tree", "-r", "-z", "--full-tree", r.commit] with
  | .error e => return .error e
  | .ok out =>
    let pieces := (splitNul out).map String.fromUTF8?
    let texts := pieces.filterMap id
    return (parseTree (String.join (texts.map (· ++ "\x00")))).map fun es =>
      { entries := es, notUtf8 := pieces.length - texts.length }

/-- Keep the first occurrence of each key. Ordering matters for the first error. -/
def firstByAux {α : Type} (key : α → String) (seen : Std.HashSet String) (acc : List α) :
    List α → List α
  | [] => acc.reverse
  | x :: xs =>
    if key x ∈ seen then firstByAux key seen acc xs
    else firstByAux key (seen.insert (key x)) (x :: acc) xs

def firstBy {α : Type} (key : α → String) (xs : List α) : List α :=
  firstByAux key {} [] xs

theorem firstByAux_keys {α : Type} (key : α → String) (k : String)
    (seen : Std.HashSet String) (acc xs : List α) :
    k ∈ (firstByAux key seen acc xs).map key ↔
      k ∈ acc.map key ∨ (k ∈ xs.map key ∧ k ∉ seen) := by
  induction xs generalizing seen acc with
  | nil => simp [firstByAux]
  | cons x xs ih =>
    simp only [firstByAux]
    split <;> simp [ih] <;> grind

theorem firstBy_keys {α : Type} (key : α → String) (k : String) (xs : List α) :
    k ∈ (firstBy key xs).map key ↔ k ∈ xs.map key := by
  simp [firstBy, firstByAux_keys]

/-- Ask Git for each object once per tree, then restore all requested occurrences.
The existing batch parser checks object names, types, sizes and framing. -/
def readBlobs (dir : System.FilePath) (oids : List String) : IO (Except String (List ByteArray)) := do
  if oids.isEmpty then return .ok []
  let ids := firstBy id oids
  let input := (String.join (ids.map (· ++ "\n"))).toUTF8
  let output ← gitBytesIn dir #["cat-file", "--batch", "--buffer"] input
  return do
    let blobs ← output.bind (parseBatch ids)
    if ids.length == oids.length then return blobs
    let byId : Std.HashMap String ByteArray := .ofList (ids.zip blobs)
    oids.mapM fun oid => do
      let some bytes := byId[oid]? | throw s!"no response for {oid}"
      return bytes

/-- The bytes at `<commit>:<path>`, for the pinned check; `none` when the path is not there. -/
def readAt (dir : System.FilePath) (commit path : String) : IO (Option ByteArray) := do
  return (← gitBytes dir #["cat-file", "blob", commit ++ ":" ++ path]).toOption

end MitosRun
