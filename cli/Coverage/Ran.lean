module

public import Coverage.Compiled
import all Cli.Reader
import Std.Data.HashSet.Lemmas

public section

/-!
# The calls that really happen in a program, against the links of the reader for TypeScript

No compiler of TypeScript writes down who calls whom. So the project runs its own tests on a copy, where each function writes down who called it (`ran.mjs`).
What ran is a call that the reader has to have. What no test runs is not in it, and neither is a name that the reader has too many.
-/

namespace Coverage.Ran
open Mitos Coverage.Compiled

/-- A function of the project, with each name that the reader can give it. -/
structure Function where
  /-- It has a name of its own. One without it can have the name of the function around it. -/
  named : Bool
  place : String
  names : List String
  deriving BEq

/-- A caller, and the names that what it called can have. -/
abbrev Called := String × List String

/-- The call in names that the reader knows. A function that runs one of its own that has no name is no call to look for. -/
def call (known : String → Bool) (a b : Function) : Option Called :=
  if !b.named && a.names.any b.names.contains then none else
  match a.names.find? known, b.names.filter known with
  | some x, y :: ys => some (x, y :: ys)
  | _, _ => none

#guard call (fun _ => true) ⟨true, "", ["f"]⟩ ⟨false, "", ["f.func1", "f"]⟩ == none
#guard call (· != "g.func1") ⟨true, "", ["f"]⟩ ⟨false, "", ["g.func1", "g"]⟩ == some ("f", ["g"])
#guard call (· != "g") ⟨true, "", ["f"]⟩ ⟨true, "", ["g"]⟩ == none && call (· != "f") ⟨true, "", ["f"]⟩ ⟨true, "", ["g"]⟩ == none

/-- The calls to which no way of any length leads. -/
def lost (next : String → List String) (fuel : Nat) (cs : List Called) : List Called :=
  let gone := Std.HashSet.ofList (beyond next fuel (cs.flatMap fun (a, bs) => bs.map (a, ·)))
  cs.filter fun (a, bs) => bs.all fun b => gone.contains (a, b)

/-- **A call is listed exactly if it ran and no way of links leads to any name of what it called.** -/
theorem mem_lost {next : String → List String} {fuel : Nat} {cs : List Called} {names : List String}
    (hf : names.length ≤ fuel) (hs : ∀ c ∈ cs, c.1 ∈ names) (hn : ∀ a, ∀ b ∈ next a, b ∈ names) {c : Called} :
    c ∈ lost next fuel cs ↔ c ∈ cs ∧ ∀ b ∈ c.2, ¬ ∃ n, Way next n c.1 b := by
  have hs' : ∀ x ∈ cs.flatMap (fun (a, bs) => bs.map (a, ·)), x.1 ∈ names := by
    intro x hx
    obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    exact hs d hd
  simp only [lost, List.mem_filter, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem, mem_beyond hf hs' hn, and_congr_right_iff]
  intro hc
  exact forall₂_congr fun b hb => and_iff_right (List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨b, hb, rfl⟩⟩)

/-- info: 'Coverage.Ran.mem_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_lost

/-! ### The run -/

private def rels := ["uses", "takes", "can-be"]

private def readFunctions (text : String) : Array Function :=
  ((Cli.lines text).map fun l => match l.splitOn "\t" with
    | kind :: place :: names => ⟨kind == "named", place, names⟩
    | _ => ⟨false, "", []⟩).toArray

/-- What the tests said last, for a person who wonders why some fail. -/
private def ending (text : String) (n : Nat) : String := let ls := Cli.lines text; "\n".intercalate ((ls.drop (ls.length - n)).map ("  " ++ ·))

/-- Run `tests` in a copy of the checkout, and give each function in `folders` with one that it called, once. -/
def calls (checkout : String) (folders : List String) (tests : String) : IO (IO.Process.Output × List (Function × Function)) := do
  let root := (← IO.FS.realPath checkout).toString
  let some r := Cli.readers.find? (·.name == "ts") | throw (.userError "no reader is named ts")
  let built := (← Cli.built r root "" (← Cli.files root)).parent.get!
  let some app := (← built.readDir).find? (·.fileName.startsWith "app-") | throw (.userError s!"the reader is not whole: {built}")
  IO.FS.withTempDir fun tmp => do
    let copy := (tmp / "copy").toString
    discard <| Cli.sh "cp" #["-R", root, copy]
    let program := tmp / "ran.mjs"
    IO.FS.writeFile program (include_str "ran.mjs")
    discard <| Cli.sh "node" (#[program.toString, app.path.toString, copy] ++ folders.toArray)
    let out ← IO.Process.output { cmd := "sh", args := #["-c", tests], cwd := some copy }
    let functions := readFunctions (← IO.FS.readFile s!"{copy}/.ran/functions")
    let mut pairs : Std.HashSet String := ∅
    for f in ← (System.FilePath.mk copy / ".ran").readDir do
      if f.fileName.startsWith "calls." then pairs := pairs.insertMany (Cli.lines (← IO.FS.readFile f.path))
    if pairs.isEmpty then throw (.userError s!"no function in {", ".intercalate folders} wrote down a call. The tests ended with {out.exitCode}:\n{ending (out.stdout ++ out.stderr) 20}")
    let function (n : String) : Option Function := do functions[(← n.toNat?) - 1]?
    return (out, pairs.toList.filterMap fun p => match p.splitOn " " with | [a, b] => (function a).bind fun a => (function b).map (a, ·) | _ => none)

def compare (checkout : String) (folders : List String) (tests : String) : IO UInt32 := do
  let root := (← IO.FS.realPath checkout).toString
  let some r := Cli.readers.find? (·.name == "ts") | throw (.userError "no reader is named ts")
  let found ← r.found root (← Cli.files root)
  if let some why := found.failed then throw (.userError s!"the reader failed: {why}")
  let (out, all) ← calls root folders tests
  let next := table found rels id
  let known := (found.names.map (·.2)).foldl (·.insert ·) (next.fold (fun s a bs => (s.insert a).insertMany bs) (∅ : Std.HashSet String))
  let ran := unique (all.filterMap fun (a, b) => call known.contains a b)
  if ran.isEmpty then throw (.userError s!"{Cli.many all.length "call"} ran, and none is between two functions that the reader knows, so nothing was compared")
  let fuel := next.fold (fun n _ bs => n + 1 + bs.length) (2 * ran.length)
  let gone := lost (next.getD · []) fuel ran
  -- A caller that gets to a hole has an answer that says so.
  let holes := (found.parts.flatMap (·.holes)).filter (rels.contains ·.rel)
  let (told, silent) := gone.partition fun (a, _) =>
    let near := (reached (next.getD · []) fuel a).toList
    holes.any fun h => near.any (h.src.has found.inside)
  let (direct, canBe) := (table found ["uses", "takes"] id, table found ["can-be"] id)
  let far := ran.filter fun (a, bs) => a ∉ bs && bs.all fun b => !leads (direct.getD · []) (canBe.getD · []) (a, b)
  unless out.exitCode == 0 do IO.println s!"The tests ended with {out.exitCode} in the copy. See if they do so without it too:\n{ending (out.stdout ++ out.stderr) 12}"
  IO.println s!"{Cli.many all.length "call"} ran, and {ran.length} can be compared. The answer about the caller lacks {gone.length} of them, and says for {told.length} that something can be missing."
  IO.println s!"{far.length} are only found by a long way: the caller does not use them, or something that can be them in three steps."
  for l in (silent.map fun (a, bs) => s!"  {a} --to {bs.headD ""}").mergeSort.take 40 do IO.println l
  if silent.length > 40 then IO.println s!"  and {silent.length - 40} more"
  return if silent.isEmpty then 0 else 1
where
  unique (cs : List Called) : List Called := (Std.HashSet.ofList cs).toList

end Coverage.Ran
