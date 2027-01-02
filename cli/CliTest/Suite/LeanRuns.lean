module

public import CliTest.Suite.Grpc
public import Coverage.Compiled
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

/-- Each `via` runs the `target` that `main` hands to it, in another way, and `only` gets another function. `c_twice` is in C: only then the steps of the compiled code are read. -/
private def handing : String := "@[noinline] def target (n : Nat) : Nat := n + 41
@[noinline] def plain (n : Nat) : Nat := n
structure Box where
  run : Nat → Nat
  tag : Nat
@[extern \"c_twice\"] opaque twice (n : UInt32) : UInt32
@[noinline] def viaArgument (f : Nat → Nat) (n : Nat) : Nat := f n + 1
@[noinline] def viaBox (b : Box) (n : Nat) : Nat := b.run (n + b.tag)
@[noinline] def viaList (fs : List (Nat → Nat)) (n : Nat) : Nat := fs.foldl (fun a f => f a) n
@[noinline] def viaRef (r : IO.Ref (Nat → Nat)) (n : Nat) : IO Nat := do return (← r.get) n
@[noinline] def viaTwo (f : Nat → Nat → Nat) (n : Nat) : Nat := f n n
@[noinline] def adds (m n : Nat) : Nat := target m + n
@[noinline] def viaInner (f : Nat → Nat) (n : Nat) : Nat := viaArgument (fun x => f (x + 1)) n
@[noinline] def viaTask (f : Nat → Nat) : Nat := (Task.spawn fun _ => f 3).get
@[noinline] def only (f : Nat → Nat) (n : Nat) : Nat := f n + 7
@[noinline] def toC (f : UInt32 → UInt32) (n : UInt32) : UInt32 := f n + 1
def main : IO Unit := do
  IO.println (viaArgument target 1); IO.println (viaBox ⟨target, 1⟩ 1); IO.println (viaList [plain, target] 1)
  let r ← IO.mkRef plain; r.set target; IO.println (← viaRef r 1)
  IO.println (viaTwo adds 1); IO.println (viaInner target 1); IO.println (viaTask target); IO.println (only plain 1); IO.println (toC twice 4)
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
      let judge : CheckM Ran := do exec p.dir (c.cli / ".lake" / "build" / "bin" / "mitos-coverage").toString #["compiled", "lean", "."]
      let r ← judge
      r.code? 0; r.says [", 0 of them the reader lacks"]
      let root := (← IO.FS.realPath p.dir).toString
      let calls ← Coverage.Compiled.leanCompiled root []
      -- Some calls go only through `spec`, `match_1` and `_lam_0`, which Lean makes. `other` has the same match as `picked`, and does not call it.
      for call in [("here", "there"), ("picked", "thrice"), ("other", "thrice"), ("after", "swapped")] do expect s!"{call} is there" (calls.contains call)
      expect "no other name" (calls.all fun (a, b) => [a, b].all fun n => ["match_", "_lam", "spec", "_closed"].all (!has n ·) && (a, b) != ("other", "picked"))
      -- A reader without what the compiled code says lacks each call that no term names.
      let some reader := Cli.readers.find? (·.name == "lean") | throw (.userError "no reader for Lean")
      let some lean := Coverage.Compiled.languages.find? (·.name == "lean") | throw (.userError "no judge for Lean")
      let files ← Cli.files root
      let found ← reader.found root files
      let poor := { found with parts := found.parts.map fun q => { q with links := q.links.filter fun l => !["runs", "uses"].contains l.rel } }
      let lost (f : Cli.Found) : List (String × String) := (lean.judge f (lean.named f calls)).1
      expectEq "with it" (lost found) []
      expect "without it" ((lost poor).contains ("here", "there") && (lost poor).contains ("after", "swapped") && !(lost poor).contains ("picked", "thrice"))
      p.append "K/Hooks.lean" "def later : Nat := 1\n"
      let r ← judge
      r.code? 1; r.says ["lake build --no-build"]
      discard <| must p.dir "lake" #["build"]
    p.case "the relation says that no term names it" do
      let j ← p.answer 0 ["ask", "here", "--to", "there"]
      expectEq "rel" (← (← items j "way").mapM (text · "rel")) ["runs"]
      -- No term has it, so the answer must not say so.
      let r ← p.run ["ask", "here", "--to", "there"]
      r.whole; r.says ["yes, in 1 step", "wrong: none, the compiled files or the source have it"]
    let h ← c.project "handed" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\", \"grpc\"]\n"),
      ("lakefile.toml", "name = \"h\"\ndefaultTargets = [\"H\"]\n[[lean_lib]]\nname = \"H\"\n"), ("H.lean", handing), ("h.c", "unsigned c_twice(unsigned n) { return 2 * n; }\n"),
      ("compile_commands.json", "[{\"directory\": \".\", \"file\": \"h.c\", \"command\": \"clang -c h.c\"}]\n")]
    discard <| must h.dir "lake" #["build"]
    h.case "a function that gets another one runs it" do
      for via in ["viaArgument", "viaBox", "viaList", "viaRef", "viaTwo", "viaInner", "viaTask"] do
        let j ← h.answer 0 ["ask", s!"declaration:{via}", "--to", "declaration:target"]
        expectEq via (← text j "leads") "yes"
      let j ← h.answer 0 ["ask", "declaration:only", "--to", "declaration:target"]
      expectEq "one that gets another function" (← text j "leads") "no"
      expectEq "a function in C" (← text (← h.answer 0 ["ask", "declaration:toC", "--to", "code:c_twice"]) "leads") "yes"
    h.case "what the compiler makes of a function is that function" do
      let all := (← reached (← h.answer 0 ["ask", "declaration:target", "--back"])).filter (·.any fun c => c == '#')
      expectEq "no other name" all []
    -- C finds a function of Lean by a name that only the run makes. The hole starts at code, and it can end at a declaration.
    let n ← c.project "by-name" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\", \"grpc\"]\n"),
      ("lakefile.toml", "name = \"h\"\ndefaultTargets = [\"H\"]\n[[lean_lib]]\nname = \"H\"\n"),
      ("H.lean", "@[export l_target] def target (n : UInt32) : UInt32 := n + 41\n@[extern \"c_run\"] opaque run (n : UInt32) : UInt32\ndef main : IO Unit := IO.println (run 1)\n"),
      ("h.c", "#define _GNU_SOURCE\n#include <dlfcn.h>\ntypedef unsigned (*fn)(unsigned);\nunsigned c_run(unsigned n) { char s[9] = \"l_targe\"; s[7] = 't'; fn f = (fn)dlsym(RTLD_DEFAULT, s); return f ? f(n) : 7; }\n"),
      ("compile_commands.json", "[{\"directory\": \".\", \"file\": \"h.c\", \"command\": \"clang -c h.c\"}]\n")]
    discard <| must n.dir "lake" #["build"]
    n.case "what is not known in C can be a declaration of Lean" do
      let why := "h.c:4 calls something that is not known: a function by its name"
      openFor (← n.answer 3 ["ask", "declaration:target", "--back"]) why
      openFor (← n.answer 3 ["ask", "declaration:main", "--to", "declaration:target"]) why
    -- C keeps what Lean hands to it, and gives it back or calls it. `#include` of Lean needs its folder, and the reader reads the command as it stands.
    let inc := (← must n.dir "lean" #["--print-prefix"]).trimAscii.copy ++ "/include"
    let k ← c.project "kept" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\", \"grpc\"]\n"),
      ("lakefile.toml", "name = \"h\"\ndefaultTargets = [\"H\"]\n[[lean_lib]]\nname = \"H\"\n"),
      ("H.lean", "@[noinline] def target (n : Nat) : Nat := n + 41\n@[extern \"c_keep\"] opaque keep (f : Nat → Nat) : BaseIO Unit\n@[extern \"c_kept\"] opaque kept : BaseIO (Nat → Nat)\n" ++
        "@[extern \"c_apply\"] opaque apply (f : @& (Nat → Nat)) (n : Nat) : Nat\n@[noinline] def back (n : Nat) : BaseIO Nat := do let f ← kept; return f n\n" ++
        "@[noinline] def there (f : Nat → Nat) (n : Nat) : Nat := apply f n\ndef main : IO Unit := do keep target; IO.println (← back 1); IO.println (there target 1)\n"),
      ("h.c", "#include <lean/lean.h>\nstatic lean_object *held;\nlean_obj_res c_keep(lean_obj_arg f) { lean_mark_persistent(f); held = f; return lean_box(0); }\nlean_obj_res c_kept(void) { return held; }\n" ++
        "lean_obj_res c_apply(b_lean_obj_arg f, lean_obj_arg n) { lean_inc(f); return lean_apply_1(f, n); }\n"),
      ("compile_commands.json", s!"[\{\"directory\": \".\", \"file\": \"h.c\", \"command\": \"clang -I{inc} -c h.c\"}]\n")]
    discard <| must k.dir "lake" #["build"]
    k.case "a function that goes through C" do
      for f in ["back", "there"] do
        let r ← k.run ["ask", s!"declaration:{f}", "--to", "declaration:target"]
        r.code? (if has r.out "? yes" then 0 else 3); expect f (has r.out "? yes") r.show
    -- Three packages with a module `Main`, and two with modules below `Shared` that have a name in common. Lake never loads them together.
    let chain ← IO.FS.readFile (c.cli / "lean-toolchain")
    let exe (name root more : String) := s!"name = \"{name}\"\ndefaultTargets = [\"{root.takeWhile (· != '.')}\", \"{name}1\"]\n{more}[[lean_lib]]\nname = \"{root.takeWhile (· != '.')}\"\nroots = [\"{root}\"]\n[[lean_exe]]\nname = \"{name}1\"\nroot = \"Main\"\n"
    let main (module what uses : String) := s!"import {module}\ndef {what} : Nat := {uses}\ndef main : IO Unit := IO.println {what}\n"
    let s ← c.project "packages" [("lean-toolchain", chain), ("one/lean-toolchain", chain), ("two/lean-toolchain", chain), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\"]\n"),
      ("lakefile.toml", exe "top" "Top" "[[require]]\nname = \"one\"\npath = \"one\"\n"), ("one/lakefile.toml", exe "one" "Shared.A" ""), ("two/lakefile.toml", exe "two" "Shared.B" ""),
      ("one/Shared/A.lean", "def Shared.scope : Nat := 1\ndef Shared.inOne : Nat := scope + 1\n"), ("two/Shared/B.lean", "def Shared.scope : Nat := 2\ndef Shared.inTwo : Nat := scope + 2\n"),
      ("Top.lean", "import Shared.A\ndef top : Nat := Shared.inOne\n"), ("Main.lean", main "Top" "ofTop" "top"), ("one/Main.lean", main "Shared.A" "ofOne" "Shared.inOne"),
      ("two/Main.lean", main "Shared.B" "ofTwo" "Shared.inTwo")]
    for d in [".", "one", "two"] do discard <| must (s.dir / d) "lake" #["build"]
    s.case "packages with modules of one name" do
      for (file, want) in [("Main.lean", ["ofTop", "top", "Shared.inOne", "one/Shared/A.lean/Shared.scope"]), ("one/Main.lean", ["ofOne", "Shared.inOne", "one/Shared/A.lean/Shared.scope"]),
          ("two/Main.lean", ["ofTwo", "Shared.inTwo", "two/Shared/B.lean/Shared.scope"])] do
        let j ← s.answer 0 ["ask", s!"{file}/main"]
        expectEq file (← (← items j "reached").mapM (text · "name")) want

end CliTest.Suite
