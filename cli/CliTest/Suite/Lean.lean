module

public import CliTest.Suite.Grpc

public section

/-! Which Lean declaration uses which, from the compiled files. Each file without a fresh build opens the answer. -/

namespace CliTest.Suite

private def files : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"),
  ("mitos.toml", "use = [\"lean\"]\n"),
  ("pkg/lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n[[lean_lib]]\nname = \"Toy\"\nsrcDir = \"src\"\nglobs = [\"Toy.+\"]\n"),
  ("pkg/src/Toy/Base.lean", "module\n\npublic section\n\nnamespace Toy\n
@[expose] def two : Nat := 2\n
@[simp] theorem two_eq : two = 2 := rfl\n
@[simp] theorem odd (n : Nat) (h : n = 3) : n ≠ two := by subst h; decide\n
structure Box where\n  size : Nat\n  deriving Repr\n
theorem box_eta (b : Box) : Box.mk b.size = b := by cases b; rfl\n
private def hidden : Nat := 5\n
def shown : Nat := hidden\n
theorem sourced : 3 = 3 := rfl\n
@[expose] def alone : Nat := 7\n
@[expose] def near : Option Nat → Nat\n  | none => 0\n  | some n => n\n\nend Toy\n"),
  ("pkg/src/Toy/Use.lean", "module\n\npublic import Toy.Base\n\npublic section\n\nnamespace Toy\n
theorem by_tactic (n : Nat) (h : n = 3) : n ≠ two := by simp [-two_eq, h]\n
theorem by_rfl : two + 0 = 2 := by simp\n
theorem says (b : Box) : b.size ≤ b.size := Nat.le_refl _\n
theorem unfolds : two < 3 := by\n  simp only [sourced, two]\n  first | done | decide\n
/-- It is large.\nAnd two. -/\ndef big : Nat :=\n  two * 2\n
def sized (b : Box) : Nat := b.size\n
def bigger : Nat := big + 1\n\n/-- Its text does not name it. -/\ntheorem quiet : True :=\n  (fun _ => trivial) unfolds\n\ndef pick : Option Box → Nat\n  | some b => b.size\n  | none => 0\n
def chosen (o : Option Box) : Nat := match o with\n  | some b => b.size + 1\n  | none => 1\n
def picks : Nat := pick none\n\nstructure Crate where\n  box : Box\n
def opened (c : Crate) : Nat := match c with\n  | ⟨⟨k⟩⟩ => k\n
def openedToo (c : Crate) : Nat := match c with\n  | ⟨⟨k⟩⟩ => k + 1\n
theorem parts (x : Option Nat) : near x = x.getD 0 := by unfold near; split <;> rfl\n
def builds : List String → Bool\n  | \"lake\" :: \"build\" :: _ => true\n  | _ => false\n
def flags : List String → Nat\n  | \"exe\" :: _ => 0\n  | \"--dir\" :: _ :: ws => flags ws\n  | _ :: ws => flags ws\n  | [] => 1\ntermination_by ws => ws.length\n
theorem flags_exe (ws : List String) : flags (\"exe\" :: ws) = 0 := by unfold flags; split <;> simp_all\n\ndef wide (a : Nat) : Nat := " ++ String.join (List.replicate 40 "a + ") ++ "two\n\ndef wider (b : Nat) : Nat :=\n  " ++ String.join (List.replicate 40 "b + ") ++ "two +\n  two\n\nend Toy\n")]

/-- The relations of the links between two names. -/
private def ways (j : Lean.Json) (a b : String) : IO (List String) := do
  let hops ← (← items j "hops").filterM fun h => return (← text (← key h "from") "name") == a && (← text (← key h "to") "name") == b
  return (← hops.mapM (text · "rel")).mergeSort

def lean : Suite where
  name := "Lean"
  run c := do
    let p ← c.project "toy" (("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")) :: files)
    discard <| must (p.dir / "pkg") "lake" #["build"]
    p.case "a use by a tactic that the source does not name" do
      let j ← p.answer 0 ["ask", "Toy.odd", "--back"]
      reaches j "declaration:Toy.by_tactic"
      expectEq "by its proof" (← ways j "Toy.odd" "Toy.by_tactic") ["proves"]
      (← p.run ["ask", "Toy.odd", "--back"]).says ["missing: none", "basis: what Lean compiled", "Toy.by_tactic  pkg/src/Toy/Use.lean:9"]
    p.case "a use by a tactic that leaves no trace" do
      let j ← p.answer 3 ["ask", "Toy.two_eq", "--back"]
      noReach j "Toy.by_rfl"
      let why := "Toy.two_eq is a simp theorem that holds by rfl, and simp leaves no trace of it"
      openFor j why; openFor (← p.answer 3 ["ask", "Toy.by_rfl"]) why
      -- A definition has no proof that could use it.
      discard <| p.answer 0 ["ask", "Toy.big"]
    p.case "type, value, proof and source are told apart" do
      let j ← p.answer 3 ["ask", "Toy.two", "--back"]
      expectEq "what a theorem says" (← ways j "Toy.two" "Toy.two_eq") ["proves", "states"]
      expectEq "a value" (← ways j "Toy.two" "Toy.big") ["computes"]
      expectEq "only the source" (← ways (← p.answer 0 ["ask", "Toy.sourced", "--back"]) "Toy.sourced" "Toy.unfolds") ["names"]
    p.case "what Lean makes for a type is a part of it" do
      let j ← p.answer 0 ["ask", "Toy.Box", "--back"]
      reaches j "declaration:Toy.box_eta"; reaches j "declaration:Toy.instReprBox"
      for made in ["Toy.Box.casesOn", "Toy.Box.rec", "Toy.instReprBox.repr"] do noReach j made
    p.case "the code of an answer" do
      let r ← p.run ["ask", "Toy.big", "--back"]
      r.says ["declaration Toy.big (pkg/src/Toy/Use.lean:21), what reaches it: 1",
        "  Toy.bigger  pkg/src/Toy/Use.lean:26   def bigger : Nat := big + 1"]
      r.silent "It is large"
      (← p.run ["ask", "Toy.two", "--back"]).says ["  Toy.big  pkg/src/Toy/Use.lean:22   two * 2", "Through them:", "  Toy.bigger  pkg/src/Toy/Use.lean:26\n"]
      -- Lean keeps no place for a use that is not written. Then it is the head, and not the comment above it.
      (← p.run ["ask", "Toy.two", "--back"]).says ["  Toy.quiet  pkg/src/Toy/Use.lean:29   theorem quiet : True :="]
      let r ← p.run ["uses", "Toy.two"]; r.says ["  Toy.quiet  pkg/src/Toy/Use.lean:29   only in the compiled code, no line of it has the word two"]
      expectEq "and who writes it has its line" ((r.out.splitOn "\n").filter fun l => has l "Toy.big " && has l "only in the compiled").length 0
      expectEq "a long line has the part with the name, and the next line is there too" ((r.out.splitOn "\n").filterMap fun l => if has l "  Toy.wide" then some (l.endsWith "a + two", has l "(and ", l.endsWith "b + two +") else none) [(true, false, false), (false, true, true)]
      -- Only what a theorem says.
      let r ← p.run ["ask", "Toy.unfolds"]
      r.says ["    theorem unfolds : two < 3 := by\n  written\n"]
      let r ← p.run ["ask", "Toy.Box", "--back"]
      r.says ["    structure Box where\n      size : Nat", "  Toy.sized  "]; r.silent "Toy.Box.size"; r.silent "Toy.Box.mk"
    p.case "a match that two declarations share" do
      let r ← p.run ["ask", "Toy.pick", "--back"]
      r.says ["what reaches it: 1", "  Toy.picks  "]; r.silent "Toy.chosen"
      (← p.run ["ask", "Toy.Box", "--back"]).says ["  Toy.chosen  "]
      -- Only the shared part looks into the box.
      let j ← p.answer 0 ["ask", "Toy.openedToo"]
      expect "the inner type" ((← ways j "Toy.openedToo" "Toy.Box") != [])
      (← p.run ["ask", "Toy.opened", "--back"]).says ["what reaches it: nothing"]
    p.case "what Lean proves about a case split that two declarations share" do
      (← p.run ["ask", "Toy.builds", "--back"]).says ["what reaches it: nothing"]
    p.case "a file that was deleted and is still in the index of Git" do
      p.write "pkg/src/Toy/Gone.lean" "import Toy.Base\n#guard Toy.alone == 7\n"
      discard <| p.git #["add", "-A"]
      openFor (← p.answer 3 ["ask", "Toy.alone", "--back"]) "pkg/src/Toy/Gone.lean is not built"
      p.remove "pkg/src/Toy/Gone.lean"
      discard <| p.answer 0 ["ask", "Toy.alone", "--back"]
    p.case "a file whose path is the end of the path of a built one" do
      p.write "pkg/Toy/Base.lean" "import Toy.Use\n#guard Toy.big == 4\n"
      let r ← p.run ["ask", "Toy.alone"]; r.code? 0; r.silent "2 things"
      openFor (← p.answer 3 ["ask", "Toy.big", "--back"]) "pkg/Toy/Base.lean is not built"
    p.case "with the wiring of another language beside it" do
      discard <| p.answer 0 ["ask", "Toy.big", "--use", "grpc"]
    p.case "a private name" do
      let j ← p.answer 0 ["ask", "Toy.hidden", "--back"]
      reaches j "declaration:Toy.shown"
      (← p.run ["ask", "Toy.hidden", "--back"]).says ["what reaches it: 1 declaration\n"]
    p.case "two programs that both have a main" do
      for (d, n) in [("one", "1"), ("two", "2")] do
        p.write s!"{d}/lakefile.toml" s!"name = \"{d}\"\ndefaultTargets = [\"{d}\"]\n[[lean_exe]]\nname = \"{d}\"\nroot = \"Main\"\n"
        p.write s!"{d}/Main.lean" s!"def only_{d} : Nat := {n}\n\nprivate def help : Nat := only_{d}\n\ndef main : IO Unit := IO.println help\n\nprivate def mine_{d} : Nat := 0\n"
        discard <| must (p.dir / d) "lake" #["build"]
      for (d, other) in [("one", "two"), ("two", "one")] do
        let j ← p.answer 0 ["ask", s!"only_{d}", "--back"]
        reaches j s!"declaration:{d}/Main.lean/main"; reaches j s!"declaration:{d}/Main.lean/help"
        noReach j s!"declaration:{other}/Main.lean/main"
        (← p.run ["ask", s!"only_{d}", "--back"]).says [s!"{d}/Main.lean/main  {d}/Main.lean:5"]
        (← p.run ["ask", s!"mine_{d}"]).says [s!"declaration mine_{d}", "what does it reach: nothing\n"]
      let r ← p.run ["ask", "main"]
      r.code? 0; r.says ["2 things are named main. Here is each.", "one/Main.lean/main", "two/Main.lean/main"]
      -- Test data with modules of the same name. Its package cannot import the ones above, if a manifest says so.
      let needs (dirs : List String) := "{\"packages\":[" ++ ",".intercalate (dirs.map fun d => s!"\{\"type\":\"path\",\"dir\":\"{d}\"}") ++ "]}"
      p.write "data/lakefile.toml" "name = \"data\"\n"
      p.write "data/Main.lean" "def other := 1\n"
      p.write "data/Exe.lean" "import Main\n#guard only_one == 1\n"
      openFor (← p.answer 3 ["ask", "only_one", "--back"]) "data/Exe.lean is not built"
      p.write "data/lake-manifest.json" (needs [])
      discard <| p.answer 0 ["ask", "only_one", "--back"]
      p.write "data/.lake/package-overrides.json" "{}"
      openFor (← p.answer 3 ["ask", "only_one", "--back"]) "data/Exe.lean is not built"
      p.remove "data/.lake/package-overrides.json"
      p.write "data/lake-manifest.json" (needs ["../two"])
      discard <| p.answer 0 ["ask", "only_one", "--back"]
      p.write "data/lake-manifest.json" (needs ["../two", ".././one"])
      openFor (← p.answer 3 ["ask", "only_one", "--back"]) "data/Exe.lean is not built"
      p.write "data/lake-manifest.json" (needs [])
      p.write "data/Exe.lean" "import Toy.Base\n#guard Toy.alone == 7\n"
      openFor (← p.answer 3 ["ask", "Toy.alone", "--back"]) "data/Exe.lean is not built"
      for f in ["lakefile.toml", "Main.lean", "Exe.lean", "lake-manifest.json"] do p.remove s!"data/{f}"
      -- A module that Lake finds, and that the manifest does not show.
      let none_ := "{\"packages\":[]}"
      let require (path : String) := s!"name = \"data\"\n[[require]]\nname = \"one\"\npath = \"{path}\"\n"
      -- `data/old/Main.lean` has the right end, and no library has it.
      let try_ (what lakefile manifest : String) (more : List (String × String) := []) : CheckM Unit := do
        for (f, t) in [("data/lakefile.toml", lakefile), ("data/lake-manifest.json", manifest), ("data/old/Main.lean", "def other := 1\n"), ("data/Exe.lean", "import Main\n#guard only_one == 1\n")] ++ more do p.write f t
        let j ← p.answer 3 ["ask", "only_one", "--back"]
        expect what ((← texts j "open_because").contains "data/Exe.lean is not built")
        for f in ["data/lakefile.toml", "data/lake-manifest.json", "data/old/Main.lean", "data/Exe.lean"] ++ more.map (·.1) do p.remove f
      try_ "a path from the root of the disk" "name = \"data\"\n" s!"\{\"packages\":[\{\"type\":\"path\",\"dir\":\"{p.dir}/one\"}]}"
      try_ "an override" "name = \"data\"\n" none_ [("data/.lake/package-overrides.json", "{}")]
      try_ "a manifest that is out of date" (require "../one") none_
      try_ "one that is out of date through another package" (require "../via") "{\"packages\":[{\"type\":\"path\",\"dir\":\"../via\"}]}"
        [("via/lakefile.toml", require "../one"), ("via/lake-manifest.json", none_)]
      let lib (srcDir : String) := s!"name = \"data\"\n[[lean_lib]]\nname = \"Main\"\nsrcDir = \"{srcDir}\"\n"
      try_ "a path in parts" "" none_ [("data/lakefile.lean", "import Lake\nopen Lake DSL\npackage data\nlean_lib Main where srcDir := \"..\" / \"one\"\n")]
      let lean (dir : String) := [("data/lakefile.lean", s!"import Lake\nopen Lake DSL\ndef up := \"..\"\npackage data\nlean_lib Main where srcDir := {dir}\n"), ("lakefile.toml", "name = \"root\"\n"), ("lake-manifest.json", none_)]
      try_ "a path in a text with code" "" none_ (lean "s!\"{up}/one\"")
      try_ "a path that is joined" "" none_ (lean "System.FilePath.join \"..\" \"one\"")
      try_ "a sign that is written as a number" (lib "..\\u002fone") none_ [("lakefile.toml", "name = \"root\"\n"), ("lake-manifest.json", none_)]
      discard <| must p.dir "ln" #["-s", "one", "same"]
      try_ "a link in the manifest" "name = \"data\"\n" "{\"packages\":[{\"type\":\"path\",\"dir\":\"../same\"}]}"
      try_ "a link in the lakefile" (lib "../same") none_
      IO.FS.removeFile (p.dir / "same")
      try_ "a folder that is no package" (lib "../shared") none_ [("shared/Main.lean", "import Main\n")]
      try_ "a folder in a clone" "name = \"data\"\n" "{\"packages\":[{\"type\":\"git\",\"url\":\"https://example.com/this\",\"subDir\":\"one\"}]}"
      try_ "a package that needs both" "name = \"data\"\n" none_
        [("both/lakefile.toml", require "../one" ++ "[[require]]\nname = \"data\"\npath = \"../data\"\n"), ("both/lake-manifest.json", none_)]
      -- The folder of a library is a package too, and only the package around it needs `one`.
      try_ "a package in a package" (require "../one" ++ "[[lean_lib]]\nname = \"X\"\nsrcDir = \"core\"\n") none_
      p.write "app/lakefile.toml" (require "../one"); p.write "app/lake-manifest.json" none_
      p.write "app/core/lakefile.toml" "name = \"core\"\n"; p.write "app/core/lake-manifest.json" none_
      p.write "app/core/old/Main.lean" "def other := 1\n"; p.write "app/core/Exe.lean" "import Main\n#guard only_one == 1\n"
      openFor (← p.answer 3 ["ask", "only_one", "--back"]) "app/core/Exe.lean is not built"
      for f in ["app/lakefile.toml", "app/lake-manifest.json", "app/core/lakefile.toml", "app/core/lake-manifest.json", "app/core/old/Main.lean", "app/core/Exe.lean"] do p.remove f
    p.case "an attribute that makes a copy" do
      p.write "pkg/src/Toy/Copy.lean" ("import Lean\nopen Lean\n\n" ++
        "/-- `silent` gives the copy no place. -/\nsyntax (name := copied) \"copied \" (\"silent \")? ident : attr\n\n" ++
        "initialize registerBuiltinAttribute { name := `copied, descr := \"\", add := fun n stx _ => do\n  let to := stx[2].getId\n" ++
        "  let some (.defnInfo v) := (← getEnv).find? n | throwError \"no\"\n  addDecl (.defnDecl { v with name := to })\n" ++
        "  if stx[1].isNone then Elab.addDeclarationRangesFromSyntax to stx[2] }\n")
      p.write "pkg/src/Toy/Twin.lean" ("import Toy.Copy\n\n@[copied twinB] def twinA : Nat := 41\n\ndef twinC : Nat := 42\n\nnamespace Q\n  attribute [copied\n    twinD] twinC\nend Q\n\n" ++
        "structure Pair where\n  left : Nat\n  right : Nat\n\n@[copied Pair.zero] def Pair.one : Nat := 44\n\n@[copied twinG.add] def twinG : Nat := 46\n\ndef helped (n : Nat) : Nat := go n\nwhere go (n : Nat) : Nat := n\n\n" ++
        "macro \"clone \" a:ident b:ident : command => `(attribute [copied $b] $a)\n\ndef twinE : Nat := 45\n\nclone twinE twinF\n")
      p.write "pkg/src/Toy/Mute.lean" "import Toy.Copy\n\n@[copied silent muteB] def muteA : Nat := 43\n"
      p.write "pkg/src/Toy/Uses.lean" ("import Toy.Twin\nimport Toy.Mute\n\ntheorem viaB : twinB = 41 := by unfold twinB; rfl\n\ntheorem viaD : twinD = 42 := by unfold twinD; rfl\n\n\n" ++
        "theorem viaZero : Pair.zero = 44 := by unfold Pair.zero; rfl\n\ntheorem viaF : twinF = 45 := by unfold twinF; rfl\n\ntheorem viaG : twinG.add = 46 := by unfold twinG.add; rfl\n\n" ++
        "theorem viaMute : muteB = 43 := by unfold muteB; rfl\n")
      discard <| must (p.dir / "pkg") "lake" #["build"]
      for (made, user) in [("twinA", "viaB"), ("twinC", "viaD"), ("Pair.one", "viaZero"), ("twinE", "viaF"), ("twinG", "viaG")] do
        let j ← p.answer 0 ["ask", made, "--back"]; reaches j s!"declaration:{user}"
      let j ← p.answer 3 ["ask", "muteA", "--back"]
      expect "the copy with no place" ((← texts j "open_because").any (has · "muteB was made from something in pkg/src/Toy/Mute.lean"))
      -- One field is not made from the next one.
      let j ← p.answer 0 ["ask", "Pair.left", "--back"]; noReach j "declaration:Pair.right"
      let j ← p.answer 0 ["ask", "helped", "--back"]; noReach j "declaration:helped.go"
    p.case "nothing uses it" do
      (← p.run ["ask", "Toy.alone", "--back"]).says ["missing: none", "what reaches it: nothing"]
    p.case "a file that is not built" do
      p.write "cases/Late.lean" "import Toy.Base\nexample : Toy.alone = 7 := rfl\nexample (b : Toy.Box) : Toy.two = 2 := rfl\n"
      p.write "cases/Later.lean" "import cases.Late\n#guard Toy.alone == 7\n"
      p.write "cases/Quiet.lean" "import cases.Late\n-- It does not say `alone`.\ndef hushed := \"alone\"\n"
      p.write "cases/Other.lean" "import Init\ndef x := 1\n"
      let j ← p.answer 3 ["ask", "Toy.alone", "--back"]
      openFor j "cases/Late.lean is not built"; openFor j "cases/Later.lean is not built"
      let r ← p.run ["ask", "Toy.alone", "--back"]
      r.says ["is not built [1 more like this]", "Found as text in files that open the answer:\n  cases/Late.lean:2  example : Toy.alone = 7 := rfl"]
      let r ← p.run ["ask", "Toy.odd", "--back"]
      r.opens "no text does not close an answer"; r.says ["No file that opens the answer has the word `odd`"]
      -- No text here leads to this one.
      discard <| p.answer 0 ["ask", "Toy.near", "--back"]
      let r ← p.run ["ask", "Toy.near.missing"]
      r.code? 1; r.says ["nothing is named Toy.near.missing"]; r.silent "is not built"
      let r ← p.run ["ask", "hushed"]
      r.code? 1; r.says ["it is not known if anything is named hushed", "cases/Quiet.lean is not built"]; r.silent "Late"
      expectEq "both are in the full answer" (((← p.run ["ask", "Toy.alone", "--back", "--all"]).out.splitOn "is not built").length) 3
      expectEq "one that imports nothing of it does not matter" ((← texts j "open_because").filter (has · "Other")) []
      expectEq "one that does not write it does not matter" ((← texts j "open_because").filter (has · "Quiet")) []
      -- A name with a `*` also stands for those of a file that nobody read.
      let r ← p.run ["ask", "Toy.big*", "--to", "Toy.alone"]; r.opens; r.says ["? not known", "4 files of Lean are not built as the source is now: cases/Late.lean, cases/Later.lean"]
      let r ← p.run ["ask", "Toy.big*", "--to", "Toy.pick"]; r.whole; r.says ["? no\n", "basis: what Lean compiled"]; r.silent "This is about calls"
      discard <| p.answer 3 ["ask", "Toy.big*", "--to", "Toy.pick*"]
      discard <| p.answer 0 ["ask", "Toy.big", "--to", "Toy.pick*"]
      let toml ← p.read "mitos.toml"
      let rule (start never : String) := p.write "mitos.toml" (toml ++ s!"[[rule]]\nsays = \"apart\"\nfrom = \"{start}\"\nnever = [\"{never}\"]\n")
      for (start, never, code) in [("Toy.big*", "Toy.alone", 3), ("Toy.big*", "Toy.pick", 0), ("Toy.big*", "Toy.pick*", 3), ("Toy.big", "Toy.pick*", 0)] do
        rule start never
        (← p.run ["rules"]).code? code s!"{start} never leads to {never}"
      rule "Toy.big*" "Toy.alone"
      (← p.run ["rules"]).says ["[not known] apart", "not known if there are more of Toy.big*: cases/Late.lean is not built"]
      -- `Toy.big*` could also be a machine, and nobody read which there are.
      p.write "mitos.toml" (toml ++ "[[wire]]\nfollow = \"hosts\"\nfrom = \"machine\"\nto = \"declaration\"\n")
      let r ← p.run ["ask", "Toy.big*", "--to", "Toy.pick"]; r.opens; r.says ["nobody read `hosts`"]
      p.write "mitos.toml" toml
      -- It can use an instance, a field or a `simp` theorem without writing it, for what `cases/Late.lean` writes.
      for n in ["Toy.instReprBox", "Toy.Box.size", "Toy.odd"] do openFor (← p.answer 3 ["ask", n, "--back"]) "cases/Quiet.lean is not built"
      p.remove "cases/Quiet.lean"
      -- What a built declaration uses does not depend on files that were not built.
      discard <| p.answer 0 ["ask", "Toy.big"]
      -- Lean puts a part of this name into the build of `Toy.Use`. It is still a name of `Toy.Base`.
      p.write "cases/Near.lean" "import Toy.Base\n#guard Toy.near none == 0\n"
      openFor (← p.answer 3 ["ask", "Toy.near", "--back"]) "cases/Near.lean is not built"
      p.remove "cases/Near.lean"
      -- `cases/Late.lean` imports `Toy.Base` and not `Toy.Use`, where this name is.
      discard <| p.answer 0 ["ask", "Toy.big", "--back"]
    p.case "a file that is not built and reaches the name through others" do
      p.write "cases/Far.lean" "import cases.Middle\n#guard Toy.big == 4\n#guard Toy.alone == 7\n"
      p.write "cases/Middle.lean" "import Toy.Use\n"
      openFor (← p.answer 3 ["ask", "Toy.big", "--back"]) "cases/Far.lean is not built"
      openFor (← p.answer 3 ["ask", "Toy.alone", "--back"]) "cases/Far.lean is not built"
      p.remove "cases/Far.lean"; p.remove "cases/Middle.lean"
    p.case "a file whose imports are wrong" do
      p.write "cases/Broken.lean" "import Toy.Use\nimport\n"
      expect "Lean does not compile it" ((← exec (p.dir / "pkg") "lake" #["env", "lean", "../cases/Broken.lean"]).code != 0)
      discard <| p.answer 0 ["ask", "Toy.big", "--back"]
    p.case "a file with a byte that is no text" do
      for (f, m) in [("Use", "Toy.Use"), ("Base", "Toy.Base")] do
        IO.FS.writeBinFile (p.dir / s!"{f}Byte.lean") (s!"import {m}\n-- ".toUTF8 ++ ⟨#[255, 10]⟩)
      expectEq "Lean compiles it" (← exec (p.dir / "pkg") "lake" #["env", "lean", "--root=..", "../UseByte.lean"]).code 0
      let j ← p.answer 3 ["ask", "Toy.big", "--back"]
      openFor j "UseByte.lean is not built"
      expectEq "the other one cannot use it" ((← texts j "open_because").filter (has · "BaseByte")) []
    p.case "a new name in a file that changed" do
      let text ← p.read "pkg/src/Toy/Use.lean"
      p.append "pkg/src/Toy/Use.lean" "\ndef Toy.big_new : Nat := Toy.alone\n"
      let r ← p.run ["ask", "Toy.big*", "--to", "Toy.alone"]; r.opens; r.says ["pkg/src/Toy/Use.lean changed since it was built"]
      discard <| p.answer 3 ["ask", "Toy.alone", "--to", "Toy.big*", "--back"]
      p.write "pkg/src/Toy/Use.lean" text
      let r ← p.run ["ask", "Toy.big*", "--to", "Toy.alone"]; r.whole; r.says ["? no\n", "basis: what Lean compiled"]
    p.case "a file that changed" do
      p.append "pkg/src/Toy/Base.lean" "\n-- later\n"
      openFor (← p.answer 3 ["ask", "Toy.alone", "--back"]) "pkg/src/Toy/Base.lean changed since it was built"
      -- The compiled places are not those of the new text, so only the search in the text shows a line.
      let r ← p.run ["ask", "Toy.alone", "--back"]
      r.silent "    @[expose] def alone"; r.says ["Found as text in files that open the answer:\n  pkg/src/Toy/Base.lean:25  @[expose] def alone : Nat := 7"]
      openFor (← p.answer 3 ["ask", "Toy.big"]) "pkg/src/Toy/Use.lean was built before pkg/src/Toy/Base.lean changed"
    p.case "an example can use a name that it does not write" do
      p.write "pkg/src/Toy/Side.lean" "import Lean\nopen Lean Elab Command\n
def aside : Nat := 1\n
private def twin : Nat := 1\n
def written : Nat := 2\n
def spied : Nat := 3\n
def luck : Nat := 7\n
/-- `luck` is what this writes. -/\nnotation \"lucky\" => luck\n
def told : Nat := 8\n
macro \"tell\" : term => `(s!\"{told}\")\n
elab \"#peek \" \"!\" x:ident \"⟩\" : command => do\n  logInfo m!\"{← liftCoreM (realizeGlobalConstNoOverload x)}\"\n
structure Tag where\n  id : Nat\n  mark : Nat\n
def tagNat (t : Tag) : Nat := t.id\n
instance : Coe Tag Nat := ⟨tagNat⟩\n
def fallback : Tag := ⟨1, 2⟩\n
instance someTag : Inhabited Tag := ⟨fallback⟩\n
def quoted : Nat := 4\n
def unquoted : Nat := 5\n
def finds : Lean.Name × Nat := (``quoted, unquoted)\n
def small (n : Nat) : Prop := n < 9\n
theorem small_two : small 2 := by unfold small; decide\n
attribute [simp] small_two\n
/-- No example is here, but this file can be imported by one. -/\ntheorem lone : small 3 := by unfold small; decide\n"
      p.write "pkg/src/Toy/Forget.lean" "import Toy.Side\n
private def twin : Nat := 2\n
example : Nat := written\n
#peek !spied⟩\n
example : lucky = 7 := rfl\n
example : String := tell\n
example (t : Tag) : Nat := t\n
example : Tag := default\n
example (t : Tag) : Tag := { t with id := 1 }\n
example : small 2 := by simp\n"
      p.write "pkg/src/Toy/Titled.lean" "import Toy.Side\n\n/-!\n# A title\n\n## A part\n-/\n
def page : String := \"\n# In a text\n#guard nothing\nexample of a text\n\"\n"
      discard <| must (p.dir / "pkg") "lake" #["build"]
      let by_ := "pkg/src/Toy/Forget.lean has an example or a command, and it can use this without a name"
      for n in ["luck", "told", "tagNat", "fallback", "Tag.mark", "small_two"] do
        openFor (← p.answer 3 ["ask", n, "--back"]) by_
      openFor (← p.answer 3 ["ask", "spied", "--back"]) "pkg/src/Toy/Forget.lean has the word spied in an example or a command"
      expectEq "a heading and a text are no command" ((← texts (← p.answer 3 ["ask", "fallback", "--back"]) "open_because").filter (has · "Titled")) []
      for (what, text) in [("with a sign behind it", "example: Tag := default\n"), ("between brackets", "def q := (1)example : Tag := default\n"),
          ("behind a comment", "def q := 1/- c -/#guard (default : Tag).id == 1\n"), ("behind a name with signs", "def «/-\"» := 1\n #guard (default : Tag).id == 1\n"),
          ("in a namespace, by another word", "namespace Q\n  run_cmd let _ : Tag := default\nend Q\n"), ("in a variable", "variable (h : (default : Tag).id = 1)\n"),
          ("in a namespace, not at the margin", "namespace Q\n  example : Tag := default\nend Q\n"), ("after a modifier", "noncomputable example : Tag := default\n"),
          ("in the line of another one", "def q := 1 #guard (default : Tag).id == 1\n"),
          ("in a macro of the project", "macro \"two!\" n:ident c:command : command => do\n  let d ← `(def $n := 1)\n  return ⟨Lean.mkNullNode #[d, c]⟩\ntwo! zz\n#guard (default : Tag).id == 1\n")] do
        p.write "pkg/src/Toy/Titled.lean" ("import Toy.Side\nopen Lean\n\n" ++ text)
        discard <| must (p.dir / "pkg") "lake" #["build"]
        let j ← p.answer 3 ["ask", "fallback", "--back"]
        expect s!"a command {what}" ((← texts j "open_because").any (has · "Toy/Titled.lean has an example or a command"))
      -- What it can only use by its name is known: it writes one of these and not the others.
      reaches (← p.answer 0 ["ask", "written", "--back"]) "declaration:pkg/src/Toy/Forget.lean"
      for n in ["aside", "lone"] do (← p.run ["ask", n, "--back"]).says ["missing: none", "what reaches it: nothing"]
      (← p.run ["ask", "unquoted", "--back"]).says ["missing: none", "  finds  "]
      -- A quoted name is a use only for who gets to the quotation, and the links show who that is.
      reaches (← p.answer 0 ["ask", "quoted", "--back"]) "declaration:finds"
      -- Two private names that look alike keep what tells them apart.
      let r ← p.run ["ask", "twin"]
      r.code? 0; r.says ["2 things are named twin. Here is each.", "Toy.Forget/twin", "Toy.Side/twin"]
      -- The file itself is a user, and it leads to what is not known.
      openFor (← p.answer 3 ["ask", "pkg/src/Toy/Forget.lean"]) by_
      -- It cannot import this one.
      p.append "pkg/src/Toy/Use.lean" "\ninstance crates : Inhabited Toy.Crate := ⟨⟨⟨1⟩⟩⟩\n"
      discard <| must (p.dir / "pkg") "lake" #["build"]
      discard <| p.answer 0 ["ask", "crates", "--back"]
    discard <| must (p.dir / "pkg") "lake" #["build"]
    p.case "with the index and without the compiled files" do
      let built := p.dir / "pkg/.lake/build/lib/lean/Toy"
      for e in ← built.readDir do
        if has e.fileName ".olean" then IO.FS.removeFile e.path
      let r ← p.run ["ask", "Toy.two", "--back"]
      r.code? 1; r.says ["it is not known if anything is named Toy.two", "pkg/src/Toy/Base.lean is not built"]

end CliTest.Suite
