module

public import CliTest.Suite.Grpc
-- The proofs about what this suite tries out. Nothing else builds them.
import Cli.Registered.QuietProofs

public section

/-! What Lean unfolds while it reads a declaration, so that the compiled declaration does not name it. -/

namespace CliTest.Suite

private def kit : String := "structure Mid where
  mid : Nat
instance natMid : Coe Nat Mid := ⟨Mid.mk⟩

structure Fn where
  f : Nat → Nat
instance fnFun : CoeFun Fn (fun _ => Nat → Nat) := ⟨Fn.f⟩

structure Ty where
  T : Type
instance tySort : CoeSort Ty Type := ⟨Ty.T⟩

class Named (α : Type) extends Coe α String
instance midNamed : Named Mid where
  coe m := toString m.mid

structure Box (α : Type) where
  val : α
instance : Monad Box where
  pure := Box.mk
  bind x f := f x.val
structure Cup (α : Type) where
  val : α
instance : Monad Cup where
  pure := Cup.mk
  bind x f := f x.val
instance liftBox : MonadLift Box Cup := ⟨fun x => ⟨x.val⟩⟩
def three : Box Nat := ⟨3⟩

structure Foo where
  n : Nat
instance addFoo : Add Foo := ⟨fun a _ => a⟩

def twice (n : Nat) : Nat := n + n
def twiceInt (n : Nat) : Int := twice n
@[norm_cast] theorem cast_twice (n : Nat) : ((twice n : Nat) : Int) = twiceInt n := rfl

structure Hint where
  Car : Type
  op : Car → Car
def natHint : Hint := ⟨Nat, id⟩

class Upper (α : Type) where
  up : α → α
class Lower (α : Type) extends Upper α where
  low : α
instance fooLower : Lower Foo := { up := id, low := ⟨1⟩ }
instance mulFoo : Mul Foo := ⟨fun a _ => a⟩

def toMid (s : String) : Mid := ⟨s.length⟩
def midOf : Coe String Mid := ⟨toMid⟩

class Tag (α : Type) where
  tag : Nat
class Deep (α : Type) where
  deep : Nat
instance [Deep α] : Tag α := ⟨1⟩
structure Tagged where
  n : Nat
instance deepTagged : Deep Tagged := ⟨2⟩
instance [Tag α] : CoeOut α String := ⟨fun _ => \"tagged\"⟩
"

/-- A file with one declaration, what it is called, and the name that it needs. It does not compile without that name. -/
private def users : List (String × String × String × String) := [
  ("Value", "useMid", "natMid", "def useMid (n : Nat) : Mid := n"),
  ("Function", "useFn", "fnFun", "def useFn (f : Fn) := f 3"),
  ("Type", "useTy", "tySort", "def useTy (t : Ty) (x : t) := x"),
  ("Parent", "useNamed", "midNamed", "def useNamed (m : Mid) : String := m"),
  ("Tactic", "viaTactic", "natMid", "theorem viaTactic (n : Nat) (h : ∀ m : Mid, m.mid = m.mid) : True := by\n  have := h (n : Mid)\n  trivial"),
  ("Lift", "useLift", "liftBox", "def useLift : Cup Nat := do\n  let x ← three\n  return x"),
  ("Copy", "barAdd", "addFoo", "def Bar := Foo\ninstance barAdd : Add Bar := inferInstanceAs (Add Foo)"),
  ("Derive", "instAddBaz", "addFoo", "def Baz := Foo\n  deriving Add"),
  ("Later", "instAddQux", "addFoo", "def Qux := Foo\nderiving instance Add for Qux"),
  ("Through", "barUpper", "fooLower", "def Bar1 := Foo\ninstance barUpper : Upper Bar1 := inferInstanceAs (Upper Foo)"),
  ("Below", "instAddBar2", "addFoo", "def Bar2 := Foo\nderiving\n  Add"),
  ("Second", "instMulBar3", "mulFoo", "def Bar3 := Foo\n  deriving Add,\n    Mul"),
  ("Local", "useLocal", "charMid", "local instance charMid : Coe Char Mid := ⟨fun c => ⟨c.toNat⟩⟩\ndef useLocal (c : Char) : Mid := c"),
  ("Attribute", "useAttribute", "midOf", "attribute [local instance] midOf\ndef useAttribute (s : String) : Mid := s"),
  ("ForOne", "useOnce", "midOf", "attribute [local instance] midOf in\ndef useOnce (s : String) : Mid := s"),
  ("Condition", "useTag", "deepTagged", "def useTag (m : Tagged) : String := m"),
  ("Cast", "viaCast", "cast_twice", "theorem viaCast (n : Nat) (m : Int) (h : ((twice n : Nat) : Int) = m) : twiceInt n = m := by exact_mod_cast h"),
  ("Simproc", "viaProc", "nilProc", "theorem viaProc (g : Nat → Nat) (h : g 0 = 5) : g (nil 3) = 5 := by simp [h]"),
  ("SimpSet", "viaSet", "zero_eq", "theorem viaSet (g : Nat → Nat) (h : g 0 = 5) : g (zero 3) = 5 := by simp only [mine, h]"),
  ("Hint", "useHint", "natOp", "unif_hint natOp (h : Hint) where\n  h ≟ natHint\n  ⊢ h.Car ≟ Nat\ndef useHint (n : Nat) : Nat := Hint.op _ n")]

def leanUnfolds : Suite where
  name := "LeanUnfolds"
  run c := do
    let p ← c.project "unfolds" ([("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\"]\n"),
      ("lakefile.toml", "name = \"unfolds\"\ndefaultTargets = [\"K\"]\n[[lean_lib]]\nname = \"K\"\nglobs = [\"K.+\"]\n"), ("K/Kit.lean", kit),
      ("K/Own.lean", "structure In where\n  n : Nat\ndef before (n : Nat) : In := ⟨n⟩\ninstance natIn : Coe Nat In := ⟨In.mk⟩\ndef after (n : Nat) : In := n\n"),
      ("K/Pal.lean", "import K.Kit\nstructure Lone where\n  n : Nat\nstructure Pal where\n  n : Nat\ninstance lonePal : Coe Lone Pal := ⟨fun x => ⟨x.n⟩⟩\n"),
      ("K/Plain.lean", "import K.Kit\ndef plain (n : Nat) : Nat := n + 1\ntheorem proved (n : Nat) : n + 0 = n := by simp\ndef made (n : Nat) : Mid := Mid.mk n\n"),
      ("K/Set.lean", "import Lean\nregister_simp_attr mine\n"),
      ("K/Simp.lean", "import K.Set\ndef zero (_ : Nat) : Nat := 0\n@[mine] theorem zero_eq (n : Nat) : zero n = 0 := rfl\ndef nil (_ : Nat) : Nat := 0\n" ++
        "simproc nilProc (nil _) := fun _ => return .done { expr := Lean.mkNatLit 0 }\ntheorem viaOwn (g : Nat → Nat) (h : g 0 = 5) : g (nil 3) = 5 := by simp [h]\n"),
      -- A module keeps what is private in another file than what it shows.
      ("K/Base.lean", "module\npublic structure Pub where\n  public n : Nat\npublic instance natPub : Coe Nat Pub := ⟨Pub.mk⟩\n"),
      ("K/Module.lean", "module\nimport K.Base\ndef usePub (n : Nat) : Pub := n\n"),
      -- `simp` makes `useMid.eq_1` here, and this file has a coercion of its own.
      ("K/Again.lean", "import K.Value\ntheorem again (n : Nat) (m : Mid) (h : m = useMid n) : m.mid = n := by simp [h, useMid]\ndef more (n : Nat) : Mid := n\n")] ++
      users.map fun (f, _, _, text) => (s!"K/{f}.lean", s!"import K.{if f.startsWith "Sim" then "Simp" else "Kit"}\n\n{text}\n"))
    discard <| must p.dir "lake" #["build"]
    /- The names that use `n`, and those that may. -/
    let about (n : String) : CheckM (List String × List String) := do
      let j ← IO.ofExcept (Lean.Json.parse (← p.run ["ask", n, "--back", "--json"]).out)
      return (← (← items j "reached").mapM (text · "name"), ← texts j "open_because")
    let may (n user : String) : CheckM Bool := do
      let (users, why) ← about n
      return users.contains user || why.any fun w => has w s!"{user} can have an instance that Lean unfolds" || has w s!"{n} is a simp theorem that holds by rfl" || has w s!"{n} is a simproc"
    for (f, user, n, _) in users do
      p.case s!"{f}: {user} needs {n}" do
        expect "it is a user, or it can be one" (← may n user)
    p.case "in the same file, and in a module" do
      expect "below it" (← may "natIn" "after")
      expect "a private use in a module" (← may "natPub" "usePub")
      expectEq "what stands above it cannot use it" ((← about "natIn").2.filter (has · "before can")) []
    p.case "a later file in which Lean made an equation of `useMid`" do
      reaches (← p.answer 3 ["ask", "again"]) "declaration:useMid"
      let (_, why) ← about "natMid"
      expectEq "`useMid` has the hole once, where it is" (why.filter (·.startsWith "useMid can")).length 1
    p.case "what simp leaves no trace of" do
      expect "a simproc in the same file" (← may "nilProc" "viaOwn")
      -- Lean says that this file took nothing of `K.Kit`.
      discard <| p.answer 0 ["ask", "proved"]
      expectEq "a theorem that stands above it" ((← texts (← p.answer 0 ["ask", "zero_eq"]) "open_because")) []
    p.case "what cannot have it" do
      let (_, why) ← about "natMid"
      for d in ["plain", "made", "useFn", "useLift"] do expectEq d (why.filter (·.startsWith s!"{d} can")) []
      -- No file has unfolded something of this kind that gets to `Pal`.
      let note := "Lean can use lonePal without a trace. The known ways are followed (README)."
      (← p.run ["ask", "lonePal", "--back"]).says ["missing: none, unless Lean takes it by itself, as an instance"]
      (← p.run ["ask", "lonePal", "--back", "--direct"]).says ["missing: none, unless Lean takes it by itself, as an instance"]
      for more in [[], ["--direct"]] do
        expectEq "in the JSON" (← texts (← p.answer 0 (["ask", "lonePal", "--back"] ++ more)) "not_followed") [note]
    p.case "a NO and a rule about such a name say it too" do
      let note := "Lean can use lonePal without a trace. The known ways are followed (README)."
      for args in [["ask", "plain", "--to", "lonePal"], ["ask", "lonePal", "--to", "plain", "--back"]] do
        let r ← p.run args; r.code? 0; r.says ["? no, unless Lean takes it by itself, as an instance"]
        expectEq "in the JSON" (← texts (← p.answer 0 args) "not_followed") [note]
      -- What the way starts with is not used by it.
      for args in [["ask", "lonePal", "--to", "plain"], ["ask", "plain", "--to", "made"]] do
        let r ← p.run args; r.code? 0; r.silent "Lean takes it by itself"
      p.write "mitos.toml" "use = [\"lean\"]\n[[rule]]\nfrom = \"plain\"\nnever = [\"lonePal\"]\nsays = \"apart\"\n"
      (← p.run ["rules"]).says ["[holds]", note]
      p.write "mitos.toml" "use = [\"lean\"]\n"
    p.case "the line about uses without a trace is only there where it says something" do
      -- What it uses itself, a name that acts nowhere by itself, and an answer that is open anyway.
      for args in [["ask", "lonePal"], ["ask", "plain", "--back"], ["ask", "natMid", "--back"]] do
        let r ← p.run args; r.code? 0; r.silent "Lean takes it by itself"

end CliTest.Suite
