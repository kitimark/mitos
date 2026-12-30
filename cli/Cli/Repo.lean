module

public import Std.Data.HashSet

public section

/-!
# The files of a Git working tree, and what changed in it
-/

namespace Cli

private def install (cmd : String) : String :=
  if ["lean", "lake"].contains cmd then ". Install Lean (https://lean-lang.org/install), or add ~/.elan/bin to PATH." else ""

/-- Run a command and take its output. A failure is an error that shows what it printed: Lean prints
its errors with its output. -/
def sh (cmd : String) (args : Array String) (cwd : Option String := none)
    (env : Array (String × Option String) := #[]) : IO String := do
  let out ← try IO.Process.output { cmd, args, cwd := cwd.map System.FilePath.mk, env } catch
    | .noFileOrDirectory .. => throw (.userError s!"this needs `{cmd}`, and no program with that name was found{install cmd}")
    | e => throw e
  -- A program that was stopped had no time to say why, and what it printed until then is its normal output.
  if out.exitCode > 128 && out.exitCode < 160 && out.stderr.trimAscii.isEmpty then
    let why := if out.exitCode == 137 then ". The system does that when memory runs out" else ""
    throw (.userError s!"{cmd} was stopped by signal {out.exitCode - 128}{why}")
  if out.exitCode != 0 then
    throw (.userError s!"{cmd} {" ".intercalate args.toList}: {(if out.stderr.trimAscii.isEmpty then out.stdout else out.stderr).trimAscii}")
  return out.stdout

/-- Reasons that differ only in their first word, such as a file, become one line. -/
def alike (xs : List String) : List String := Id.run do
  let kind (x : String) := " ".intercalate ((x.splitOn " ").drop 1)
  let size := xs.foldl (init := (∅ : Std.HashMap String Nat)) fun m x => m.insert (kind x) (m.getD (kind x) 0 + 1)
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for x in xs do
    let k := kind x
    unless seen.contains k do
      seen := seen.insert k
      let n := size.getD k 1
      out := out.push (if n == 1 then x else s!"{x} [{n - 1} more like this]")
  return out.toList

#guard alike ["a is new", "b is old", "c is new", "d"] == ["a is new [1 more like this]", "b is old", "d"]

def lines (s : String) : List String := (s.splitOn "\n").filter (· != "")

/-- Remove `.` and `..` from a path relative to the root of the repository. -/
def clean (path : String) : String :=
  let ps := (path.splitOn "/").foldl (init := ([] : List String)) fun out p =>
    if p == "" || p == "." then out else if p == ".." then out.drop 1 else p :: out
  "/".intercalate ps.reverse

def join (dir path : String) : String := clean (dir ++ "/" ++ path)

/-- Whether `path` is below `dir`. The root is the empty name. -/
def below (dir path : String) : Bool := dir == "" || path.startsWith (dir ++ "/")

/-- `*` stands for a part of one name and `**` for any number of folders. A pattern ending in `/` means
everything below. -/
def globMatch (pattern path : String) : Bool :=
  let pattern := if pattern.endsWith "/" then pattern ++ "**" else pattern
  go (pattern.splitOn "/") (path.splitOn "/")
where
  go : List String → List String → Bool
    | [], [] => true
    | ["**"], _ :: _ => true
    | "**" :: ps, [] => go ps []
    | "**" :: ps, x :: xs => go ps (x :: xs) || go ("**" :: ps) xs
    | p :: ps, x :: xs => name p.toList x.toList && go ps xs
    | _, _ => false
  termination_by ps xs => ps.length + xs.length
  name : List Char → List Char → Bool
    | [], [] => true
    | '*' :: ps, [] => name ps []
    | '*' :: ps, x :: xs => name ps (x :: xs) || name ('*' :: ps) xs
    | p :: ps, x :: xs => p == x && name ps xs
    | _, _ => false
  termination_by ps xs => ps.length + xs.length

#guard globMatch "eval/mutants/cases*/**" "eval/mutants/cases-json/a/Refute.lean"
#guard globMatch "docs/" "docs/a/b.md"
#guard globMatch "**/*.md" "README.md"
#guard !globMatch "*.md" "docs/a.md"
#guard clean "eval/score/../../run" == "run"

def root : IO String := return (← sh "git" #["rev-parse", "--show-toplevel"]).trimAscii.copy

/-- Tracked files and new ones that Git does not ignore, without those that were deleted. -/
def files (root : String) : IO (List String) := do
  let all := lines (← sh "git" #["-c", "core.quotePath=false", "ls-files", "-co", "--exclude-standard"] root)
  all.eraseReps.filterM fun f => return !(← System.FilePath.isDir s!"{root}/{f}") && (← System.FilePath.pathExists s!"{root}/{f}")

/-- What the working tree changes since it left `base`: committed, not committed and new files. A renamed
file counts under both names, because what used the old one may break. -/
def changed (root base : String) : IO (List String) := do
  let since := (← sh "git" #["merge-base", base, "HEAD"] root).trimAscii.copy
  let diff := lines (← sh "git" #["-c", "core.quotePath=false", "diff", "--name-only", "--no-renames", since] root)
  let new := lines (← sh "git" #["-c", "core.quotePath=false", "ls-files", "-o", "--exclude-standard"] root)
  return (diff ++ new).eraseDups

/-- The branches that can be the main one, the best first. -/
def mainNames : List String := ["origin/HEAD", "origin/main", "origin/master", "main", "master"]

/-- The main branch. Without one nobody knows what a branch changed: `HEAD` in its place would hide each commit of it. -/
def pickBase (there : String → Bool) : Except String String :=
  match mainNames.find? there with
  | some b => .ok b
  | none => .error s!"this found no main branch, so nobody knows what changed. It looked for {", ".intercalate mainNames}. Give the branch or the commit where the work began, as in `--base trunk`"

/-- **It is a branch that is there, or an error.** -/
theorem pickBase_there {there : String → Bool} {b : String} (h : pickBase there = .ok b) : there b = true ∧ b ∈ mainNames := by
  unfold pickBase at h
  split at h
  · next hf => cases h; exact ⟨List.find?_some hf, List.mem_of_find?_eq_some hf⟩
  · cases h

/-- **And no error if one is there.** -/
theorem pickBase_found {there : String → Bool} {b : String} (hb : b ∈ mainNames) (h : there b = true) : ∃ c, pickBase there = .ok c := by
  unfold pickBase
  split
  · exact ⟨_, rfl⟩
  · next hf => exact absurd h (List.find?_eq_none.1 hf b hb)

def defaultBase (root : String) : IO String := do
  let there ← mainNames.filterM fun b =>
    return (← IO.Process.output { cmd := "git", args := #["rev-parse", "--verify", "-q", b ++ "^{commit}"], cwd := some root }).exitCode == 0
  match pickBase there.contains with
  | .ok b => return b
  | .error e => throw (.userError e)

/-- A count with its word. A kind of thing can have a name of your own, such as `service` or `proxy`. -/
def many (n : Nat) (one : String) : String :=
  let ends (es : List String) := es.any fun e => one.endsWith e
  let more := if ends ["s", "x", "ch", "sh"] then one ++ "es"
    else if ends ["y"] && !ends ["ay", "ey", "oy", "uy"] then (one.dropEnd 1).copy ++ "ies" else one ++ "s"
  s!"{n} {if n == 1 then one else more}"

#guard many 1 "proxy" == "1 proxy"
#guard many 2 "declaration" == "2 declarations"
#guard [many 0 "proxy", many 2 "key", many 2 "batch"] == ["0 proxies", "2 keys", "2 batches"]

end Cli
