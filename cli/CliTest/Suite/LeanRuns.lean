module

public import CliTest.Suite.Grpc
-- The proofs about what this suite tries out. Nothing else builds them.
import Cli.Registered.RunsProofs

public section

/-! What a compiled program runs and no term names. The program itself says what is true: it prints each name that it runs. -/

namespace CliTest.Suite

private def hooks : String := "initialize hook : IO.Ref (Nat → IO Unit) ← IO.mkRef fun _ => pure ()
initialize count : IO.Ref Nat ← IO.mkRef 0
def says (name : String) : IO Unit := IO.println name
"

private def parts : String := "import K.Hooks
def early : IO Unit := says \"early\"
initialize early
def stored (_ : Nat) : IO Unit := says \"stored\"
initialize hook.set stored
def bumped : IO Unit := do says \"bumped\"; count.modify (· + 1)
@[export k_there] def there (n : Nat) : Nat := dbgTrace \"there\" fun _ => n + 1
def quick (n : Nat) : Nat := dbgTrace \"quick\" fun _ => n
def slow (n : Nat) : Nat := n
@[implemented_by quick] def given (n : Nat) : Nat := n
def swapped (n : Nat) : Nat := dbgTrace \"swapped\" fun _ => 0 + n
def before (n : Nat) : Nat := slow n
@[csimp] theorem slow_eq : @slow = @swapped := by funext n; simp [slow, swapped, dbgTrace]
def after (n : Nat) : Nat := slow n
@[noinline] def thrice (n : Nat) : Nat := n * 3
def picked (xs : List Nat) : List Nat := xs.map fun x => match x with | 0 => thrice 1 | n + 1 => thrice n
def other (xs : List Nat) : List Nat := xs.map fun x => match x with | 0 => thrice 2 | n + 1 => thrice (n + 1)
"

private def program : String := "import K.Parts
@[extern \"k_there\"] opaque here (n : Nat) : Nat
def calls : IO Unit := do (← hook.get) 1
def reads : IO Unit := do IO.println s!\"count {← count.get}\"
def main (args : List String) : IO Unit := do
  match args with
  | [\"calls\"] => calls
  | [\"reads\"] => reads
  | [\"here\"] => IO.println (here 1)
  | [\"given\"] => IO.println (given 1)
  | [\"after\"] => IO.println (after 1)
  | [\"before\"] => IO.println (before 1)
  | _ => pure ()
"

def leanRuns : Suite where
  name := "LeanRuns"
  run c := do
    let p ← c.project "runs" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\"]\n"),
      ("lakefile.toml", "name = \"k\"\ndefaultTargets = [\"k\"]\n[[lean_lib]]\nname = \"K\"\n[[lean_exe]]\nname = \"k\"\nroot = \"Main\"\n"),
      ("K/Hooks.lean", hooks), ("K/Parts.lean", parts), ("Main.lean", program)]
    discard <| must p.dir "lake" #["build"]
    /- Whether the program runs `target` if it is started for `start`. -/
    let runs (start target : String) : CheckM Bool := do
      let r ← exec p.dir ".lake/build/bin/k" #[start]
      return ((r.out ++ r.err).splitOn "\n").contains target
    for (what, start, target) in [("a function with one C name", "here", "there"), ("what an `initialize` puts into a reference", "calls", "stored"),
        ("implemented_by", "given", "quick"), ("a csimp theorem above it", "after", "swapped")] do
      p.case what do
        expect "the program runs it" (← runs start target)
        reaches (← p.answer 0 ["ask", start]) s!"declaration:{target}"
        reaches (← p.answer 0 ["ask", target, "--back"]) s!"declaration:{start}"
    p.case "what runs before main" do
      expect "the program runs it" (← runs "none" "early")
      reaches (← p.answer 0 ["ask", "main"]) "declaration:early"
    p.case "a csimp theorem below it, and a reference to a number" do
      for (start, target) in [("before", "swapped"), ("reads", "bumped")] do
        expect s!"{start} does not run {target}" (!(← runs start target))
        expectEq s!"the answer about {start}" (← text (← p.answer 0 ["ask", start, "--to", target]) "leads") "no"
    p.case "the compiled code as a judge" do
      -- Two calls go only through `spec`, `match_1` and `_lam_0`, which Lean makes. `other` has the same match as `picked`, and does not call it.
      let judge (mitos : String) : CheckM Ran := do exec p.dir (c.cli / ".lake" / "build" / "bin" / "mitos-coverage").toString #["calls", ".", "--mitos", mitos]
      let r ← judge p.mitos.toString
      r.code? 0; r.says [" 0 lost, 0 open"]; r.silent "0 calls"
      -- A `mitos` that finds nothing and says that this is complete loses each of them.
      p.write "nothing.sh" "#!/bin/sh\necho '{\"reached\": [], \"complete\": true}'\n"
      discard <| must p.dir "chmod" #["+x", "nothing.sh"]
      let r ← judge (p.dir / "nothing.sh").toString
      r.code? 1; r.says ["lost: here -> there", "lost: other -> thrice", "lost: picked -> thrice", " 0 reached"]; for made in ["other -> picked", "match_", "_lam", "spec"] do r.silent made
      p.write "nothing.sh" "#!/bin/sh\nexit 1\n"
      let r ← judge (p.dir / "nothing.sh").toString
      r.code? 1; r.says ["mitos gave no answer about any of"]
      p.append "K/Hooks.lean" "def later : Nat := 1\n"
      let r ← judge p.mitos.toString
      r.code? 1; r.says ["lake build --no-build"]
      discard <| must p.dir "lake" #["build"]
    p.case "the relation says that no term names it" do
      let j ← p.answer 0 ["ask", "here", "--to", "there"]
      expectEq "rel" (← (← items j "way").mapM (text · "rel")) ["runs"]
      -- No term has it, so the answer must not say so.
      let r ← p.run ["ask", "here", "--to", "there"]
      r.whole; r.says ["yes, in 1 step", "wrong: none, the compiled files or the source have it"]

end CliTest.Suite
