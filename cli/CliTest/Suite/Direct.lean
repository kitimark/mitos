module

public import CliTest.Suite.TypeScript

public section

/-! `mitos uses X --in folder`: each direct use from one part of the code. A use that is missing in an answer that says "missing: none" is the worst
fault, so what can hide one there opens the answer, and what can hide one only elsewhere does not. -/

namespace CliTest.Suite

/-- The users that an answer has, by name. -/
private def users (j : Lean.Json) : IO (List String) := do
  return (← (← items j "uses").mapM (text · "name")).eraseDups.mergeSort

private def toy : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"),
  ("mitos.toml", "use = [\"lean\"]\n"),
  ("lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n[[lean_lib]]\nname = \"Toy\"\nglobs = [\"Toy.+\"]\n"),
  ("Toy/Base.lean", "def two : Nat := 2\n\ntheorem two_pos : 0 < two := by decide\n\nstructure Box where\n  size : Nat\n"),
  ("Toy/In/Near.lean", "import Toy.Base\n\ndef near : Nat := two + 1\n\ntheorem by_tactic (n : Nat) (h : n = 3) : n ≠ two := by\n  subst h\n  decide\n
def part : Nat → Nat\n  | 0 => two\n  | n + 1 => part n + two\n\ntheorem unfolds : part 0 = 2 := by simp only [part]; rfl\n\ndef sized (b : Box) : Nat := b.size\n"),
  ("Toy/In/Deep/Far.lean", "import Toy.In.Near\n\ndef deep : Nat := two * near\n"),
  ("Toy/Inner/Other.lean", "import Toy.Base\n\ndef other : Nat := two\n\ndef indirect : Nat := other\n")]

private def leanCases (c : Context) : CheckM Unit := do
  let p ← c.project "toy" (("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")) :: toy)
  discard <| must p.dir "lake" #["build"]
  let inside := ["by_tactic", "deep", "near", "part", "unfolds"]
  p.case "one folder" do
    let j ← p.answer 0 ["uses", "two", "--in", "Toy/In"]
    expectEq "the users" (← users j) inside
    expectEq "the folder" (← text j "in") "Toy/In"
    let r ← p.run ["uses", "two", "--in", "Toy/In"]
    r.says ["two (Toy/Base.lean:1), who uses it in Toy/In: 5 users\nmissing: none\n  written\n", "    near  Toy/In/Near.lean:3   def near : Nat := two + 1\n"]
    r.silent "other"
  p.case "the whole project, a file, and the longer way to ask" do
    expectEq "all" (← users (← p.answer 0 ["uses", "two"])) (inside ++ ["other", "two_pos"]).mergeSort
    expectEq "a file" (← users (← p.answer 0 ["uses", "two", "--in", "Toy/In/Near.lean"])) ["by_tactic", "near", "part", "unfolds"]
    expectEq "ask" (← users (← p.answer 0 ["ask", "two", "--back", "--direct", "--in", "Toy/In/"])) inside
    let r ← p.run ["uses", "two", "--in", "."] "Toy/In"
    r.code? 0; r.says ["who uses it in Toy/In: "]
    (← p.run ["uses", "two"]).says ["who uses it: 7 users\nmissing: none\n"]
    let r ← p.run ["uses", "other", "--in", "Toy/In"]; r.code? 0; r.says ["other (Toy/Inner/Other.lean:3), who uses it in Toy/In: nobody\nmissing: none\n"]; r.silent "wrong:"
  p.case "several folders and files" do
    -- Each pair has what one of them has, and no more.
    let parts := ["Toy/In", "Toy/Inner", "Toy/Base.lean", "Toy/In/Deep"]
    let one ← parts.mapM fun f => return (f, ← users (← p.answer 0 ["uses", "two", "--in", f]))
    for (f, us) in one do for (g, vs) in one do
      expectEq s!"{f} and {g}" (← users (← p.answer 0 ["uses", "two", "--in", f, "--in", g])) (us ++ vs).eraseDups.mergeSort
    let args := ["uses", "two", "--in", "Toy/In", "--in", "Toy/Base.lean"]
    (← p.run args).says ["who uses it in Toy/In and Toy/Base.lean: 6 users", "missing: none"]
    expectEq "the folders" (← texts (← p.answer 0 args) "in") ["Toy/In", "Toy/Base.lean"]
    expectEq "one of them twice is one" (← p.run ["uses", "two", "--in", "Toy/In", "--in", "Toy/In/"]).out (← p.run ["uses", "two", "--in", "Toy/In"]).out
    expectEq "with the root it is everything" (← users (← p.answer 0 ["uses", "two", "--in", "Toy/In", "--in", "."])) (inside ++ ["other", "two_pos"]).mergeSort
    let j ← p.answer 0 ["ask", "two", "--back", "--in", "Toy/Inner", "--in", "Toy/Base.lean"]
    expectEq "ask" (← reached j).mergeSort ["declaration:indirect", "declaration:other", "declaration:two_pos"]
    for args in [["--in", "Toy/In", "--in", "Toy/Gone"], ["--in", "Toy/Gone", "--in", "Toy/In"]] do
      let r ← p.run (["uses", "two"] ++ args); r.code? 1; r.says ["no file of this repository is in Toy/Gone"]
    -- A place where one can be missing counts if it is in any of them.
    p.write "cases/Late.lean" "import Toy.Base\nexample : two = 2 := rfl\n"
    openFor (← p.answer 3 ["uses", "two", "--in", "Toy/In", "--in", "cases"]) "cases/Late.lean is not built"
    openFor (← p.answer 3 ["uses", "two", "--in", "cases", "--in", "Toy/In"]) "cases/Late.lean is not built"
  p.case "a helper that Lean makes counts as what it is made for, and a field as its structure" do
    let r ← p.run ["uses", "part"]; r.says ["  unfolds  Toy/In/Near.lean:13"]; r.silent "eq_"; r.silent "match_"
    expectEq "a field" (← users (← p.answer 0 ["uses", "Box"])) ["sized"]
  p.case "the other direction, and only the folder" do
    let j ← p.answer 0 ["ask", "deep", "--direct"]; expectEq "one step" (← users j) ["near", "two"]
    let j ← p.answer 0 ["ask", "deep", "--direct", "--in", "Toy/In"]; expectEq "in the folder" (← users j) ["near"]
    -- Without --direct, the way can leave the folder.
    let j ← p.answer 0 ["ask", "two", "--back", "--in", "Toy/Inner"]
    expectEq "each step" (← reached j) ["declaration:other", "declaration:indirect"]
    (← p.run ["ask", "two", "--back", "--in", "Toy/Inner"]).says ["what reaches it in Toy/Inner: 2 declarations\n"]
  p.case "a hole elsewhere, and one that concerns the folder" do
    p.write "cases/Late.lean" "import Toy.Base\nexample : two = 2 := rfl\n"
    p.append "Toy/Inner/Other.lean" "\ndef more : Nat := two\n"
    discard <| p.answer 0 ["uses", "two", "--in", "Toy/In"]
    openFor (← p.answer 3 ["uses", "two"]) "cases/Late.lean is not built"
    openFor (← p.answer 3 ["uses", "two", "--in", "cases"]) "cases/Late.lean is not built"
    openFor (← p.answer 3 ["uses", "two", "--in", "Toy/Inner"]) "Toy/Inner/Other.lean changed since it was built"
    -- A whole walk can come back into the folder.
    discard <| p.answer 3 ["ask", "two", "--back", "--in", "Toy/In"]
    p.write "Toy/In/New.lean" "import Toy.Base\ndef fresh : Nat := two\n"
    let r ← p.run ["uses", "two", "--in", "Toy/In"]
    r.opens; r.says ["who uses it in Toy/In: ", "next: build the project, then ask again", "Toy/In/New.lean is not built", "Toy/In/New.lean:2  def fresh : Nat := two"]
    openFor (← p.answer 3 ["uses", "two", "--in", "Toy/In/New.lean"]) "Toy/In/New.lean is not built"
  p.case "a use that is not in the text, in a file that is old" do
    p.append "Toy/Base.lean" "\n-- later\n"
    openFor (← p.answer 3 ["uses", "two", "--in", "Toy/In"]) "Toy/In/Near.lean was built before Toy/Base.lean changed"
  p.case "more uses than have a line of code" do
    p.append "Toy/Inner/Other.lean" ("\n".intercalate ("" :: (List.range 40).map fun i => s!"def use{i} : Nat := two + {i}") ++ "\n")
    discard <| must p.dir "lake" #["build"]
    for (args, all) in [(["uses", "two"], "47 users"), (["ask", "two", "--back"], "48 declarations")] do
      let r ← p.run args
      let rows (r : Ran) := ((r.out.splitOn "\n").filter fun l => l.startsWith "    " && has l ".lean:" && !has l "… and").length
      expectEq "at most 25 rows" (rows r) 25; r.says [all, "… and 2"]
      expect "it stays small" (r.out.utf8ByteSize < 2500) s!"{r.out.utf8ByteSize} bytes\n{r.show}"
      let r ← p.run (args ++ ["--all"])
      r.says ((List.range 40).map fun i => s!"use{i} "); r.silent "… and"
  p.case "a function after `where` is used by the one around it" do
    p.append "Toy/In/Deep/Far.lean" "\ndef total (xs : List Nat) : Nat := go xs 0\nwhere\n  go : List Nat → Nat → Nat\n    | [], n => n\n    | x :: xs, n => go xs (n + x)\n\ndef sum (xs : List Nat) : Nat := total xs\n"
    discard <| must p.dir "lake" #["build"]
    expectEq "its own call is no use" (← users (← p.answer 0 ["uses", "total.go"])) ["total"]
    (← p.run ["ask", "total.go", "--back"]).says ["what reaches it: 2 declarations\n", "  total  Toy/In/Deep/Far.lean:5"]
    expectEq "the one around it has only the others" (← users (← p.answer 0 ["uses", "total"])) ["sum"]
    (← p.run ["ask", "total", "--back"]).says ["what reaches it: 1 declaration\n"]
    expectEq "a field" (← users (← p.answer 0 ["uses", "Box.size"])) ["sized"]
  p.case "who imports a file is not followed" do
    p.append "Toy/Inner/Other.lean" "\n#guard two == 2\n"
    discard <| must p.dir "lake" #["build"]
    let file := "Toy/Inner/Other.lean"
    for args in [["uses", file], ["ask", file, "--back"], ["ask", "near", "--to", file], ["ask", file, "--to", "near", "--back"]] do
      let r ← p.run args; r.code? 1; r.says [s!"{file} is a file, and who imports it is not followed here"]; r.silent "Nothing uses"
    let r ← p.run ["ask", file]; r.says [s!"declaration {file}", "what does it reach: 1 declaration\n"]
  p.case "what cannot be asked" do
    let r ← p.run ["uses", "two", "--in", "Toy/Gone"]; r.code? 1; r.says ["no file of this repository is in Toy/Gone"]
    let r ← p.run ["uses", "two", "--in", "../"]; r.code? 1; r.says ["is not in"]
    let r ← p.run ["uses", "two", "--in"]; r.code? 1; r.says ["--in needs a value"]
    let r ← p.run ["ask", "two", "--to", "near", "--direct"]; r.code? 1; r.says ["--direct and --in do not go with it"]
    let r ← p.run ["uses", "gone", "--in", "Toy"]; r.code? 1; r.says ["nothing is named gone"]

/-- The module has the name of one of its folders at the end, so `store.X` can be in two places. -/
private def goFiles : List (String × String) := [
  ("mitos.toml", "use = [\"grpc\"]\n"),
  ("go.mod", "module example.test/store\n\ngo 1.25\n"),
  ("root.go", "package store\n\nimport \"example.test/store/disk\"\n\nfunc Top(d *disk.Disk) error { return d.Save(\"\") }\n"),
  ("store/store.go", "package store\n\nfunc Side() {}\n"),
  ("disk/disk.go", "package disk\n\ntype Disk struct{}\n\nfunc (d *Disk) Save(name string) error { return nil }\n\nfunc (d *Disk) Error() string { return \"\" }\n\nfunc small() {}\n\nfunc Calls(d *Disk) { small(); _ = d.Save(\"\") }\n"),
  ("api/api.go", "package api\n\ntype Saver interface{ Save(name string) error }\n\nfunc Handle(s Saver) error {\n\tif err := s.Save(\"a\"); err != nil {\n\t\treturn err\n\t}\n\treturn s.Save(\"b\")\n}\n\nfunc Text(e error) string { return e.Error() }\n"),
  ("mem/mem.go", "package mem\n\ntype Mem struct{}\n\nfunc (m Mem) Save(name string) error { return nil }\n\nfunc Fill() { _ = Mem{}.Save(\"\") }\n"),
  ("hook/hook.go", "package hook\n\nvar flush func(string)\n\nfunc one(string) {}\nfunc two(string) {}\n\nfunc Set(b bool) {\n\tif b {\n\t\tflush = one\n\t} else {\n\t\tflush = two\n\t}\n}\n\nfunc Run() { flush(\"\") }\n")]

private def goCases (c : Context) : CheckM Unit := do
  let p ← c.project "store" goFiles
  p.case "all that has to change with the signature of a method" do
    let j ← p.answer 0 ["uses", "Disk.Save", "--signature"]
    expectEq "the question" (← text j "question") "what must I edit with a new signature"
    expectEq "the same signature" (← (← items j "same_signature").mapM (text · "name")) ["api.Saver.Save", "mem.Mem.Save"]
    expectEq "who calls one of them" (← users j) ["api.Handle", "disk.Calls", "mem.Fill", "store.Top"]
    let r ← p.run ["uses", "Disk.Save", "--signature"]
    r.says ["With the same signature, so they have to change too:\n  api.Saver.Save  api/api.go:3\n  mem.Mem.Save  mem/mem.go:5\n", "disk.Disk.Save (disk/disk.go:5), what must I edit with a new signature: 4 users\n",
      "wrong: can be for 2 of 4 names", "  fits\n    api.Handle  api/api.go:6 (and 9)   if err := s.Save(\"a\"); err != nil {"]
  p.case "who uses a method" do
    let j ← p.answer 0 ["uses", "Disk.Save"]
    expectEq "the question" (← text j "question") "who uses it"
    -- `mem.Fill` calls the method of another type, which `Disk.Save` can never be.
    expectEq "who calls it, also through the interface" (← users j) ["api.Handle", "disk.Calls", "store.Top"]
    expectEq "who else needs the signature" (← (← items j "only_same_signature").mapM (text · "name")) ["mem.Fill"]
    expectEq "the same signature" (← (← items j "same_signature").mapM (text · "name")) ["api.Saver.Save", "mem.Mem.Save"]
    let r ← p.run ["uses", "Disk.Save"]
    r.says ["disk.Disk.Save (disk/disk.go:5), who uses it: 3 users\nmissing: none\nwrong: can be for 1 of 3 names", "  written\n    disk.Calls  disk/disk.go:11 ", "  fits\n    api.Handle  api/api.go:6 (and 9) ", "1 more uses something else with the same signature. They matter only if you change the signature (--signature)."]
    r.says ["The same signature: api.Saver.Save  api/api.go:3, mem.Mem.Save  mem/mem.go:5"]
    expectEq "each line" (← (← (← items j "uses").filterM fun u => return (← text u "name") == "api.Handle").mapM (text · "at")) ["api/api.go:6", "api/api.go:9"]
    expectEq "of the interface" (← users (← p.answer 0 ["uses", "Saver.Save"])) ["api.Handle", "disk.Calls", "mem.Fill", "store.Top"]
    let r ← p.run ["ask", "Disk.Save", "--signature"]; r.code? 1; r.says ["--signature belongs to `mitos uses`, or to --direct"]
  -- The call in `run` has no name of a function. The answer says where the value is, and the longer question has the call.
  let l ← c.project "list" [("go.mod", "module a\n\ngo 1.25\n"), ("mitos.toml", "use = [\"grpc\"]\n"), ("a.go", "package a\n\nfunc one(int) bool { return true }\nfunc list() []func(int) bool { return []func(int) bool{one} }\nfunc run() {\n\tfor _, f := range list() {\n\t\tf(1)\n\t}\n}\nfunc plain() { one(3) }\n")]
  l.case "a function that is called out of a list" do
    expectEq "who names it" (← users (← l.answer 0 ["uses", "a.one"])) ["a.list", "a.plain"]
    (← l.run ["uses", "a.one"]).says ["It is a value in a.list(result). Who calls it out of there does not write its name, and is not in this list: `mitos uses a.one --signature` has them"]
    expectEq "for programs" (← texts (← l.answer 0 ["uses", "a.one"]) "value_in") ["a.list(result)"]
    expectEq "with a new signature" (← users (← l.answer 0 ["uses", "a.one", "--signature"])) ["a.list", "a.plain", "a.run"]
    (← l.run ["uses", "a.one", "--signature"]).silent "It is a value in"
  l.case "each call of a value has its own line" do
    l.append "a.go" "\nfunc say(int) {}\nfunc both() {\n\tp := map[string]func(int){\"a\": say}\n\tfor _, f := range list() {\n\t\tf(1)\n\t}\n\tp[\"a\"](2)\n}\n"
    let j ← l.answer 0 ["ask", "a.both"]
    step j "a.one" "a.go:16"; step j "a.say" "a.go:18"
  p.case "a name that is not there" do
    for (asked, near) in [("Disk.Sav", "disk.Disk.Save  disk/disk.go:5"), ("disk.save", "disk.Disk.Save  disk/disk.go:5"), ("Dsk.Save", "disk.Disk.Save  disk/disk.go:5"), ("handel", "api.Handle  api/api.go:5")] do
      let r ← p.run ["uses", asked]; r.code? 1
      let lines := (((r.err.splitOn "Named alike:\n").getD 1 "").splitOn "\n").filter (· != "")
      expect s!"{asked}: at most five" (0 < lines.length && (lines.filter (·.startsWith "  ")).length ≤ 5) r.show
      expectEq s!"{asked}: the nearest" ((lines.headD "").trimAscii.copy) near
    let r ← p.run ["uses", "Unrelated"]; r.code? 1; r.says ["nothing is named Unrelated"]; r.silent "Named alike"
    -- Only `mitos uses` knows a type of Go.
    expectEq "a type" (← users (← p.answer 0 ["uses", "mem.Mem"])) ["mem.Fill", "mem.Mem.Save"]
    let r ← p.run ["ask", "mem.Mem", "--back"]; r.code? 1; r.silent "Named alike"
    r.says ["nothing is named mem.Mem\nIt has ", "  mem.Mem.Save  mem/mem.go:", "Who uses Mem itself: `mitos uses mem.Mem` for a type of Go, else git grep -nw Mem"]
  p.case "several names in one call" do
    let r ← p.run ["uses", "Disk.Save", "hook.one"]; r.code? 0
    r.says ["disk.Disk.Save (disk/disk.go:5), who uses it: 3 users\n", "\n\nhook.one (hook/hook.go:5), who uses it: 2 users\n"]
    -- One that is not there takes nothing away from the others.
    let r ← p.run ["uses", "Disk.Sav", "hook.one"]; r.code? 1; r.says ["nothing is named Disk.Sav", "hook.one (hook/hook.go:5), who uses it: 2 users\n"]
    let r ← p.run ["uses", "Disk.Sav", "hook.one", "--json"]; r.code? 1
    let all ← IO.ofExcept (← IO.ofExcept (Lean.Json.parse r.out)).getArr?
    expectEq "each has its name" (← all.toList.mapM (text · "asked")) ["Disk.Sav", "hook.one"]
    expect "one has an error" (has (← text all[0]! "error") "nothing is named Disk.Sav") r.show
    expectEq "and one its users" (← users all[1]!) ["hook.Run", "hook.Set"]
    let r ← p.run ["ask", "hook.Set", "hook.Run", "--to", "hook.one"]; r.code? 0
    r.says ["Does code hook.Set lead to code hook.one? no, unless", "Does code hook.Run lead to code hook.one? yes"]
  p.case "how sure a name is" do
    let grade (j : Lean.Json) (list name : String) : IO String := do
      let some x := (← (← items j list).filterM fun u => return (← text u "name") == name).head? | return "not there"
      text x "grade"
    let kinds := (List.range 11).map fun i => s!"type K{i} struct\{}\n\nfunc (K{i}) Run() \{ target() }\n"
    p.write "sure/sure.go" ("package sure\n\nimport \"fmt\"\n\ntype Runner interface{ Run() }\n\ntype Few interface{ Go() }\n\ntype One struct{}\n\nfunc (One) Go() { target() }\n\nfunc (One) String() string { return \"\" }\n
func target() {}\n\nfunc Crowd(r Runner) { r.Run() }\n\nfunc Fits(f Few) { f.Go() }\n\nfunc Prints() { fmt.Println(One{}) }\n\nfunc Says() string { return One{}.String() }\n
func Both(f Few) { f.Go(); a() }\n\nfunc a() { b() }\n\nfunc b() { target() }\n\n" ++ "\n".intercalate kinds)
    let j ← p.answer 0 ["ask", "sure.target", "--back"]
    expectEq "the code writes it" (← grade j "reached" "sure.a") "written"
    expectEq "through an interface" (← grade j "reached" "sure.Fits") "fits"
    expectEq "through an interface that 11 types fit" (← grade j "reached" "sure.Crowd") "wide"
    expectEq "a way that is written counts, also next to one that fits" (← grade j "reached" "sure.Both") "written"
    let wrong ← key j "wrong"
    -- `Fits` and `Crowd`. The interfaces themselves call nothing.
    expectEq "they are counted" (← ["fits", "wide"].mapM fun k => return (← key wrong k).compress) ["1", "1"]
    let r ← p.run ["ask", "sure.target", "--back"]
    r.says ["wrong: can be for 1 of ", "; likely for 1 of "]
    let j ← p.answer 0 ["uses", "One.String"]
    expectEq "a call" (← grade j "uses" "sure.Says") "written"
    expectEq "a library gets the value, and the line does not have the name" (← grade j "uses" "sure.Prints") "fits"
    expectEq "a call through an interface" (← grade (← p.answer 0 ["uses", "One.Go"]) "uses" "sure.Fits") "fits"
    expectEq "one of 11" (← grade (← p.answer 0 ["uses", "K1.Run"]) "uses" "sure.Crowd") "wide"
    -- The way over the interface is as long, and the one of written calls is shown.
    let j ← p.answer 0 ["ask", "sure.Both", "--to", "sure.target"]
    expectEq "the surest way" (← (← items j "way").mapM fun s => return (← text (← key s "to") "name", ← text s "grade")) [("sure.a", "written"), ("sure.b", "written"), ("sure.target", "written")]
    let r ← p.run ["ask", "sure.Fits", "--to", "sure.target"]
    r.says ["? yes, in 2 steps\nwrong: can be for 1 of 2 steps", "~ sure.One.Go  sure/sure.go:", "  sure.target  sure/sure.go:11"]
    let r ← p.run ["ask", "sure.Crowd", "--to", "sure.target"]; r.says ["wrong: likely for 1 of 2 steps", "≈ sure.K"]
  p.case "in one folder" do
    for (f, want) in [("api", ["api.Handle"]), ("mem", []), ("disk/disk.go", ["disk.Calls"]), ("root.go", ["store.Top"]), ("store", [])] do
      expectEq f (← users (← p.answer 0 ["uses", "Disk.Save", "--in", f])) want
    expectEq "for the signature" (← users (← p.answer 0 ["uses", "Disk.Save", "--signature", "--in", "mem"])) ["mem.Fill"]
  p.case "two of them in one line" do
    p.append "hook/hook.go" "\nfunc Both() { one(\"\"); two(\"\") }\n"
    for f in ["one", "two"] do
      let j ← p.answer 0 ["uses", s!"hook.{f}"]
      let rows ← (← items j "uses").mapM fun u => return (← text u "name", ← text u "of")
      expectEq s!"it is a use of {f}" (rows.filter (·.1 == "hook.Both")) [("hook.Both", s!"hook.{f}")]
  p.case "one file of a folder with more" do
    p.write "disk/more.go" "package disk\n\nfunc More(d *Disk) { _ = d.Save(\"\") }\n"
    expectEq "only those of the file" (← users (← p.answer 0 ["uses", "Disk.Save", "--in", "disk/more.go"])) ["disk.More"]
    expectEq "and those of the folder" (← users (← p.answer 0 ["uses", "Disk.Save", "--in", "disk"])) ["disk.Calls", "disk.More"]
  p.case "a link by hand whose place is not in its user" do
    p.append "mitos.toml" "complete = [\"publishes\"]\n[[wire]]\nfrom = \"code\"\nfollow = \"publishes\"\nto = \"topic\"\n[[link]]\nrel = \"publishes\"\nfrom = \"mem.Fill\"\nto = \"paid\"\nat = \"api/api.go:3\"\n"
    expectEq "it is there" (← users (← p.answer 0 ["uses", "paid", "--in", "mem/mem.go"])) ["mem.Fill"]
  p.case "a function and the variable that it is put into" do
    let j ← p.answer 0 ["uses", "hook.one"]
    expectEq "who calls it, and who puts one there" (← users j) ["hook.Run", "hook.Set"]
    expectEq "the same signature" (← (← items j "same_signature").mapM (text · "name")) ["hook.flush", "hook.two"]
    -- Two functions share a variable, and each is a function of its own.
    p.append "hook/hook.go" "\nfunc First() { one(\"\") }\n\nfunc Second() { two(\"\") }\n"
    expectEq "who uses this one" (← users (← p.answer 0 ["uses", "hook.one"])) ["hook.First", "hook.Run", "hook.Set"]
    expectEq "with the other one" (← users (← p.answer 0 ["uses", "hook.one", "--signature"])) ["hook.First", "hook.Run", "hook.Second", "hook.Set"]
    let r ← p.run ["ask", "hook.Second", "--to", "hook.one"]; r.code? 0; r.says ["? no, unless "]
  p.case "code that Git ignores" do
    p.write ".gitignore" "gen/\n"
    p.write "gen/gen.go" "package gen\n\ntype Keeper interface{ Save(name string) error }\n\nfunc Keep(k Keeper) error { return k.Save(\"\") }\n\nfunc Text() string { return \"\" }\n"
    p.write "api/more.go" "package api\n\nimport \"example.test/store/gen\"\n\nfunc More() { _ = gen.Text(); var k gen.Keeper; _ = k.Save(\"\") }\n"
    expectEq "its interface is one of the repository" ((← users (← p.answer 0 ["uses", "Disk.Save"])).filter fun n => has n "gen" || has n "More") ["api.More", "gen.Keep"]
  p.case "an interface of a library cannot change" do
    let j ← p.answer 0 ["uses", "Disk.Error"]
    expectEq "its uses are not listed" (← users j) []
    let r ← p.run ["uses", "Disk.Error"]; r.says ["Also behind this, and not of this repository, so its uses are not listed: error.Error (1 use)"]
    expect "and can be asked" ((← users (← p.answer 0 ["uses", "error.Error"])).contains "api.Text")
  p.case "a test that nobody read, because it is for another system" do
    p.write "disk/disk_test.go" "//go:build plan9\n\npackage disk\n\nimport \"testing\"\n\nfunc TestIt(t *testing.T) {\n\tsmall()\n\tif (&Disk{}).Save(\"\") != nil {\n\t\tt.Fail()\n\t}\n}\n"
    p.write "api/api_test.go" "//go:build plan9\n\npackage api\n\nfunc small() {}\n\n// Save it.\n"
    let why := "disk/disk_test.go has the word Save, and no reader says anything of it. Go builds it only with `plan9`"
    expectEq "what to do" (← texts (← p.answer 3 ["uses", "Disk.Save"]) "next") ["read the lines of these files that are listed here as text"]
    openFor (← p.answer 3 ["uses", "Disk.Save"]) why; openFor (← p.answer 3 ["uses", "Disk.Save", "--in", "disk"]) why
    -- The word of another one with this signature counts too.
    openFor (← p.answer 3 ["uses", "Mem.Save", "--in", "disk"]) why
    (← p.run ["uses", "Disk.Save", "--in", "disk"]).says ["Found as text in files that open the answer:\n  disk/disk_test.go:9  if (&Disk{}).Save(\"\") != nil {"]
    -- A comment is no use, and another folder cannot use a name with a small letter.
    discard <| p.answer 0 ["uses", "Disk.Save", "--in", "api"]
    discard <| p.answer 0 ["uses", "disk.small", "--in", "api"]
    openFor (← p.answer 3 ["uses", "disk.small"]) "disk/disk_test.go has the word small"
  p.case "a test with a mark before the name" do
    p.write "disk/disk_test.go" "//go:build plan9\n\npackage disk\n\nimport \"testing\"\n\nfunc TestIt(t *testing.T) {\n\tif !ready() {\n\t\tt.Fail()\n\t}\n}\n"
    p.append "disk/disk.go" "\nfunc ready() bool { return true }\n"
    openFor (← p.answer 3 ["uses", "disk.ready"]) "disk/disk_test.go has the word ready"
  p.case "code for another system" do
    p.write "disk/disk_plan9.go" "package disk\n\nfunc init() { _ = (&Disk{}).Save(\"\") }\n"
    openFor (← p.answer 3 ["uses", "Disk.Save", "--in", "disk"]) "disk/disk_plan9.go has the word Save"
  p.case "a package that does not compile" do
    p.append "mem/mem.go" "\nfunc bad() { Disk.Save( }\n"
    -- What does not compile is a place of each answer, also of a name that its text does not have.
    openFor (← p.answer 3 ["uses", "disk.small", "--in", "disk"]) "does not compile"
    openFor (← p.answer 3 ["uses", "Disk.Save", "--in", "mem"]) "does not compile"

/-- The names of a package at the root start with the end of the module path, and that can have a dot itself. -/
private def rootCases (c : Context) : CheckM Unit := do
  let p ← c.project "nats" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module example.test/nats\n\ngo 1.25\n"),
    ("a.go", "package nats\n\ntype Conn struct{}\n\nfunc (Conn) Close() {}\n\ntype Closer interface{ Close() }\n\nfunc Stop(c Closer) { c.Close() }\n\nfunc Run() { Stop(Conn{}) }\n")]
  for (line, top) in [("module example.test/nats", "nats"), ("module example.test/nats.go", "nats.go"), ("module\texample.test/nats", "nats"), ("module \"example.test/nats.go\" // it", "nats.go")] do
    p.case s!"a caller through an interface, with {repr line}" do
      p.write "go.mod" s!"{line}\n\ngo 1.25\n"
      let j ← p.answer 0 ["uses", "Conn.Close"]
      expectEq "who calls it" (← users j) [s!"{top}.Stop"]
      expectEq "the same signature" (← (← items j "same_signature").mapM (text · "name")) [s!"{top}.Closer.Close"]

/-- Go and TypeScript in one repository. What is not known of one language is no doubt about the other one. -/
private def twoLanguages (c : Context) : CheckM Unit := do
  let p ← c.project "languages" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.25\n"),
    ("shop/s.go", "package shop\n\nfunc check() {}\n\nfunc Run() { check() }\n"), ("web/tsconfig.json", "{}\n"),
    ("web/c.ts", "export interface Svc { rules: () => void }\nexport function mk(svc: Svc): Svc { return { ...svc, rules: () => {} } }\nexport const all = (x: any, k: string) => { x[k](); x.check(); }\n"),
    ("web/useRules.ts", "export function useRules() {}\nexport const run = () => useRules();\n")]
  let word (args : List String) : CheckM String := do text (← key (← p.answer 0 args) "missing") "word"
  p.case "a place of TypeScript, and a function of Go" do
    expectEq "uses" (← word ["uses", "shop.check"]) "none"
    expectEq "ask" (← word ["ask", "shop.check", "--back"]) "unless"
    openFor (← p.answer 3 ["uses", "Svc.rules"]) "web/c.ts:3 gets to parts of an object without their names"
  p.case "TypeScript that does not compile, and a function of Go" do
    p.write "web/bad.ts" "x(\n"; p.write "web/tsconfig.json" "{ \"extends\": \"./gone.json\" }\n"
    expectEq "uses" (← word ["uses", "shop.check"]) "none"
    openFor (← p.answer 3 ["uses", "c.mk"]) "its settings are not understood"
  p.case "Go that does not compile, and a function of TypeScript" do
    p.write "shop/y.go" "package shop\n\nfunc y() { gone() }\n"
    let j ← p.answer 3 ["uses", "c.mk"]
    expect "no place in Go" (!has j.compress "x/shop") j.compress
    openFor (← p.answer 3 ["uses", "shop.check"]) "x/shop does not compile"
    p.write "shop/z_plan9.go" "package shop\n\nfunc z() { mk() }\n"
    expect "no word in Go" (!has (← key (← p.answer 3 ["uses", "c.mk"]) "missing").compress "z_plan9") "it is in `missing`"
  p.case "a function with the name of its file" do
    for n in ["useRules", "web/useRules.ts:useRules", "web/useRules.useRules"] do
      expectEq n (← users (← p.answer 3 ["uses", n])) ["web/useRules.run"]
    expectEq "the file" (← text (← key (← p.answer 3 ["uses", "web/useRules"]) "start") "name") "web/useRules"

/-- No code of the program has a link, so no link says which of its files were read. -/
private def testOnly (c : Context) : CheckM Unit := do
  let p ← c.project "only" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module only\n\ngo 1.25\n"), ("f.go", "package only\n\nfunc F() int { return 1 }\n"),
    ("f_test.go", "package only\n\nimport \"testing\"\n\nfunc TestF(t *testing.T) { F() }\n")]
  p.case "a test is the only user" do
    expectEq "uses" (← users (← p.answer 0 ["uses", "F"])) ["only.TestF"]
    (← p.run ["uses", "F"]).says ["only.F (f.go:3), who uses it: nobody but 1 test\n", "  in tests\n    only.TestF  f_test.go:5   func TestF(t *testing.T) { F() }"]
    p.write "f_test.go" "//go:build plan9\n\npackage only\n\nfunc f() { F() }\n"
    openFor (← p.answer 3 ["uses", "F"]) "f_test.go has the word F, and no reader says anything of it"

/-- A file that was read opens nothing, and neither does a word that cannot be a use. -/
private def needless (c : Context) : CheckM Unit := do
  let p ← c.project "needless" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.25\n"), ("a.go", "package x\n\nfunc F() {}\n\nfunc G() { F() }\n"),
    ("only.go", "package x\n\n/* F is\nF */\ntype I interface{ F() }\n")]
  p.case "a file with only an interface" do
    expectEq "uses" (← users (← p.answer 0 ["uses", "x.F"])) ["x.G"]
    p.write "lone/lone.go" "package lone\n\nfunc F() {}\n"
    expectEq "and one with only a function" (← users (← p.answer 0 ["uses", "x.F"])) ["x.G"]
  p.case "a comment in a file that nobody read" do
    p.write "a_plan9.go" "package x\n\n/* F is\nF */\nvar s = \"/*\"\n"
    discard <| p.answer 0 ["uses", "x.F"]
    p.append "a_plan9.go" "\nvar t = \"*/\"\n\nfunc b() { F() }\n"
    openFor (← p.answer 3 ["uses", "x.F"]) "a_plan9.go has the word F"
    (← p.run ["uses", "x.F"]).says ["  a_plan9.go:9  func b() { F() }"]
  p.case "a file that is not UTF-8" do
    IO.FS.writeBinFile s!"{p.dir}/a_plan9.go" ("package x\n\n// caf".toUTF8.push 0xe9 ++ "\nfunc b() { F() }\n".toUTF8)
    openFor (← p.answer 3 ["uses", "x.F"]) "a_plan9.go has the word F"
    p.append "a.go" "\nfunc É() {}\n"
    openFor (← p.answer 3 ["uses", "x.É"]) "a_plan9.go is not UTF-8 and can have the word É"
    p.write "a_plan9.go" "package x\n"
    discard <| p.answer 0 ["uses", "x.É"]
  p.case "other data than what TypeScript imports" do
    p.write "tsconfig.json" "{\"compilerOptions\":{\"module\":\"esnext\",\"moduleResolution\":\"bundler\",\"resolveJsonModule\":true}}\n"
    p.write "m.ts" "import u from \"./used.json\";\nexport const z = u.a;\n"
    p.write "used.json" "{\"a\": 1}\n"
    p.write "other.json" "{\"text\": \"the word F\"}\n"
    discard <| p.answer 0 ["uses", "x.F"]

/-- Where a function can be any one that is kept, the reader says of each function whether it is. That is no place. -/
private def marked (c : Context) : CheckM Unit := do
  let p ← c.project "marked" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module k\n\ngo 1.25\n"), ("a/a.go", "package a\n\nfunc F() {}\n\nfunc x() {}\n\nfunc E() { x() }\n"),
    ("b/b.go", "package b\n\nimport (\n\t\"k/a\"\n\t\"reflect\"\n)\n\nfunc G() { a.F() }\n\nfunc H(v reflect.Value) { v.Call(nil) }\n")]
  p.case "a user in the folder, next to a call through reflection" do
    for args in [["--in", "b"], ["--in", "b/b.go"], []] do expectEq "uses" (← users (← p.answer 0 (["uses", "a.F"] ++ args))) ["b.G"]
    expectEq "and not elsewhere" (← users (← p.answer 0 ["uses", "a.F", "--in", "a"])) []

/-- Go compiles a package once more for its tests, and each one between it and them. -/
private def tested : List (String × String) := [
  ("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module example.test/shop\n\ngo 1.25\n"),
  ("main.go", "package main\n\nimport \"example.test/shop/pay\"\n\nfunc main() { pay.Run(pay.Card{}) }\n"),
  ("pay/pay.go", "package pay\n\ntype Payer interface{ Pay(n int) error }\n\ntype Card struct{}\n\nfunc (Card) Pay(n int) error { return nil }\n
func Run(p Payer) { _ = p.Pay(price()) }\n\nvar log = quiet\n\nfunc quiet(string) {}\n\nfunc Log() { log(\"\") }\n\nfunc price() int { return 1 }\n\ntype Box struct{ on func(int) }\n
func (b *Box) Call() {\n\tget := func() func(int) { return b.on }\n\tget()(1)\n}\n\nfunc Only() {}\n"),
  ("cart/cart.go", "package cart\n\nimport \"example.test/shop/pay\"\n\nfunc Checkout(p pay.Payer) { pay.Run(p) }\n"),
  ("paytest/fake.go", "package paytest\n\nimport \"example.test/shop/pay\"\n\nfunc Try(p pay.Payer) error { return p.Pay(3) }\n"),
  ("pay/in_test.go", "package pay\n\nimport (\n\t\"os\"\n\t\"testing\"\n)\n\ntype mock struct{}\n\nfunc (mock) Pay(n int) error { return nil }\n\nfunc loud(string) {}\n
func TestMain(m *testing.M) {\n\tlog = loud\n\tos.Exit(m.Run())\n}\n\nfunc TestPrice(t *testing.T) {\n\tif price() != 1 {\n\t\tt.Fail()\n\t}\n\tt.Run(\"again\", func(t *testing.T) { price() })\n\tRun(mock{})\n}\n
func set(int) {}\n\nfunc TestBox(t *testing.T) { (&Box{on: set}).Call() }\n\nfunc quietly() { quiet(\"\") }\n"),
  ("pay/out_test.go", "package pay_test\n\nimport (\n\t\"testing\"\n\n\t\"example.test/shop/cart\"\n\t\"example.test/shop/pay\"\n\t\"example.test/shop/paytest\"\n)\n
type other struct{}\n\nfunc (other) Pay(n int) error { return nil }\n\nfunc TestOut(t *testing.T) {\n\tcart.Checkout(other{})\n\t_ = paytest.Try(pay.Card{})\n\t_ = pay.Card{}.Pay(4)\n\tpay.Only()\n}\n
func quiet() {}\n\nfunc TestQuiet(t *testing.T) { quiet() }\n")]

private def testCases (c : Context) : CheckM Unit := do
  let p ← c.project "tested" tested
  -- The users in the program, and those in tests.
  let both (name : String) (more : List String := []) (code : UInt32 := 0) : CheckM (List String × List String) := do
    let us ← items (← p.answer code (["uses", name] ++ more)) "uses"
    let of (t : Bool) : IO (List String) := return (← (us.filter fun u => (u.getObjValAs? Bool "test").toOption == some t).mapM (text · "name")).eraseDups.mergeSort
    return (← of false, ← of true)
  p.case "a test in the package, and a function without a name in it" do
    expectEq "price" (← both "pay.price") (["pay.Run"], ["pay.TestPrice"])
    let r ← p.run ["uses", "pay.price"]
    r.code? 0; r.says ["who uses it: 1 user, and 1 in tests\nmissing: none\n", "  in tests\n    pay.TestPrice  pay/in_test.go:20 (and 23) "]
    expectEq "in the file of the test" (← both "pay.price" ["--in", "pay/in_test.go"]).2 ["pay.TestPrice"]
    expectEq "in another folder" (← both "pay.price" ["--in", "cart"]) ([], [])
  p.case "a test next to the package, and a package that only tests have" do
    let j ← p.answer 0 ["uses", "Card.Pay"]
    expectEq "each mock has the same signature" (← (← items j "same_signature").mapM (text · "name")) ["pay.Payer.Pay", "pay.mock.Pay", "pay_test.other.Pay"].mergeSort
    expectEq "who calls one" (← both "Card.Pay") (["pay.Run"], ["pay_test.TestOut", "paytest.Try"])
    expectEq "in the folder" (← both "Card.Pay" ["--in", "pay"]) (["pay.Run"], ["pay_test.TestOut"])
    let r ← p.run ["uses", "pay.Only"]; r.code? 0; r.says ["nobody but 1 test\n"]
  p.case "TestMain, and a function that a test puts into a variable or a field" do
    expectEq "loud" (← both "pay.loud") (["pay.Log"], ["pay.TestMain"])
    expectEq "and with the signature" (← both "pay.loud" ["--signature"]) (["pay.Log", "pay.log"], ["pay.TestMain", "pay.quietly"])
    expectEq "set" (← both "pay.set") (["pay.Box.Call"], ["pay.TestBox"])
  p.case "a function that calls itself, also in one without a name" do
    p.write "pay/again.go" "package pay\n\nfunc Again(n int) {\n\tif n > 0 {\n\t\tAgain(n - 1)\n\t}\n\tfunc() { Again(0) }()\n}\n"
    let j ← p.answer 0 ["uses", "pay.Again"]
    expectEq "it is no user of its own" (← users j) []
    expectEq "and its lines are there" (← (← items j "itself").mapM (text · "at")) ["pay/again.go:5", "pay/again.go:7"]
    (← p.run ["uses", "pay.Again"]).says ["pay.Again (pay/again.go:3), who uses it: nobody\n", "It also uses itself: pay/again.go: 5, 7"]
  p.case "a name that a test has too" do
    expectEq "it is the one of the program" (← both "quiet") (["pay.Log", "pay.log"], ["pay.TestMain", "pay.quietly"])
    expectEq "and the other one can be asked" (← both "pay_test.quiet") ([], ["pay_test.TestQuiet"])
  p.case "what a test uses" do
    expectEq "the other way" (← users (← p.answer 0 ["ask", "pay_test.TestQuiet", "--direct"])) ["pay_test.quiet", "testing.T"]
    expectEq "and code of the program does not use a mock" (← users (← p.answer 0 ["ask", "pay.Run", "--direct"])) ["pay.Payer", "pay.Payer.Pay", "pay.price"]
  p.case "a walk from the program does not come to a test" do
    let j ← p.answer 0 ["ask", "shop.main"]
    expect "no mock" (!(← reached j).any fun n => has n "mock" || has n "other" || has n "loud") j.compress
    let r ← p.run ["ask", "pay.mock.Pay"]; r.code? 0; r.says ["code pay.mock.Pay (pay/in_test.go:10)", "with tests)"]
  p.case "a module that has only tests" do
    p.write "suite/go.mod" "module suite\n\ngo 1.24\n"
    p.write "suite/a_test.go" "package suite\n\nimport \"testing\"\n\nfunc TestA(t *testing.T) {}\n"
    (← p.run ["ask", "pay.price"]).says ["missing: none"]
    let r ← p.run ["ask", "pay.price", "--back"]; r.code? 0; r.silent "TestPrice"; r.says ["without tests"]
  p.case "a test that does not compile" do
    p.write "cart/cart_test.go" "package cart\n\nimport \"example.test/shop/pay\"\n\nfunc bad() { pay.Only(1, }\n"
    openFor (← p.answer 3 ["uses", "pay.Only"]) "does not compile"
    expectEq "a question that it has nothing to do with" (← both "pay.price" (code := 3)) (["pay.Run"], ["pay.TestPrice"])
  p.case "a test that needs a package that is not there" do
    p.write "cart/cart_test.go" "package cart\n\nimport \"example.test/gone\"\n\nfunc bad() { gone.X() }\n"
    openFor (← p.answer 3 ["uses", "pay.price"]) "cart/cart_test.go:3 example.test/shop/cart does not compile: could not import example.test/gone"
    openFor (← p.answer 3 ["uses", "pay.Run", "--in", "main.go"]) "could not import example.test/gone"
    expectEq "the rest is as without tests" (← both "pay.Run" ["--in", "main.go"] 3) (["shop.main"], [])

/-- Tests that only run with a tag, such as those against a real server. -/
private def tagged (c : Context) : CheckM Unit := do
  let p ← c.project "tagged" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.25\n"), ("a.go", "package x\n\nfunc F() {}\n\nfunc G() { F() }\n"),
    ("e2e_test.go", "//go:build e2e\n\npackage x\n\nimport \"testing\"\n\nfunc TestReal(t *testing.T) { F() }\n")]
  p.case "a test behind a build tag" do
    openFor (← p.answer 3 ["uses", "x.F"]) "e2e_test.go has the word F, and no reader says anything of it. Go builds it only with `e2e`"
    (← p.run ["uses", "x.F"]).says ["Found as text in files that open the answer:\n  e2e_test.go:7  func TestReal"]
    -- The tags of the user are those of the reader, and the answer from before does not stay.
    let r ← exec p.dir "env" #["GOFLAGS=-tags=e2e", p.mitos.toString, "uses", "x.F"]
    r.says ["1 user, and 1 in tests\nmissing: none\n", "x.TestReal  e2e_test.go:7"]

/-- Types of Go and their fields. -/
private def goTypes (c : Context) : CheckM Unit := do
  let p ← c.project "types" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.25\n"),
    ("box/box.go", "package box\n\ntype Box struct {\n\tSize int\n\tDone func()\n\tnext *Box\n}\n\nfunc (b *Box) Grow() { b.Size++ }\n\nfunc New() *Box { return &Box{Size: 1} }\n\n" ++
      "type Saver interface {\n\tSave()\n}\n\nfunc all(s Saver) { s.Save() }\n"),
    ("a.go", "package x\n\nimport \"x/box\"\n\nconst n = 1\n\nvar kept box.Box\n\nfunc size() int { return box.New().Size }\n\nfunc grow() { box.New().Grow() }\n\n" ++
      "func done() { box.New().Done = clean }\n\nfunc clean() {}\n\nfunc cleans() { clean() }\n\ntype disk struct{}\n\nfunc (disk) Save() {}\n\nfunc saves() { disk{}.Save() }\n")]
  p.case "a type of Go" do
    let j ← p.answer 0 ["uses", "box.Box"]
    -- `grow` only calls a method, and `cleans` only calls what is put into a field.
    expectEq "who uses it" (← users j) ["box.Box.Grow", "box.New", "x.done", "x.kept", "x.size"]
    expectEq "and it uses itself" (← (← items j "itself").mapM (text · "at")) ["box/box.go:6"]
    expectEq "a field" (← users (← p.answer 0 ["uses", "Box.Size"])) ["box.Box.Grow", "box.New", "x.size"]
    (← p.run ["uses", "Box.Size"]).says ["box.Box.Size (box/box.go:4), who uses it: 3 users\nmissing: none\n"]
    expectEq "an interface does not lead on to its methods" (← users (← p.answer 0 ["uses", "box.Saver"])) ["box.all"]
  p.case "a walk does not know it" do
    let r ← p.run ["ask", "box.Box", "--back"]; r.code? 1; r.says ["nothing is named box.Box"]
  p.case "a type of Go, and a package that does not compile" do
    p.write "bad/bad.go" "package bad\n\nimport \"x/box\"\n\nfunc f() { missing(); _ = []box.Box{} }\n"
    openFor (← p.answer 3 ["uses", "box.Box"]) "does not compile"
    expectEq "a type that it does not name" (← users (← p.answer 3 ["uses", "x.disk"])) ["x.disk.Save", "x.saves"]

/-- A name whose file nobody knows is in each folder. -/
private def handCases (c : Context) : CheckM Unit := do
  let link (a b : String) := s!"\n[[link]]\nrel = \"starts\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"ci/{a}.yml:3\"\n"
  let p ← c.project "hand" [("ci/nightly.yml", "x\n"), ("docs/a.md", "x\n"),
    ("mitos.toml", "[[wire]]\nfrom = \"job\"\nfollow = \"starts\"\nto = \"job\"\n" ++ link "nightly" "backup" ++ link "weekly" "backup")]
  p.case "a name without a file" do
    for f in ["ci", "docs"] do
      expectEq f (← users (← p.answer 0 ["uses", "backup", "--in", f])) ["nightly", "weekly"]
    (← p.run ["uses", "backup", "--in", "docs"]).says ["backup, who uses it in docs: nobody\n", "In no file, so they count for each folder:\n  job nightly  ci/nightly.yml:3"]
    (← p.run ["uses", "backup"]).says ["backup, who uses it: 2 users\n"]

private def tsCases (c : Context) : CheckM Unit := do
  let p ← c.typescript
  p.case "TypeScript: an interface, and a folder" do
    p.write "web/src/a/shape.ts" "export interface Shape { area(n: number): number }\nexport class Square implements Shape { area(n: number) { return n; } }\n"
    p.write "web/src/b/use.ts" "import type { Shape } from \"../a/shape\";\nexport function total(s: Shape) { return s.area(1); }\n"
    p.write "web/src/c/circle.ts" "import type { Shape } from \"../a/shape\";\nexport class Circle implements Shape { area(n: number) { return n * 3; } }\nexport const big = () => new Circle().area(2);\n"
    let j ← p.answer 0 ["uses", "Square.area"]
    -- `big` calls the method of another class, which this one can never be.
    expectEq "who calls it, also through the interface" (← users j) ["web/src/b/use.total"]
    expectEq "who else needs the signature" (← users (← p.answer 0 ["uses", "Square.area", "--signature"])) ["web/src/b/use.total", "web/src/c/circle.big"]
    expectEq "a folder" (← users (← p.answer 0 ["uses", "Square.area", "--in", "web/src/b"])) ["web/src/b/use.total"]
    expectEq "a file" (← users (← p.answer 0 ["uses", "Square.area", "--in", "web/src/c/circle.ts"])) []
    p.append "web/src/c/circle.ts" "export function odd(x: any) { return x.area(1); }\n"
    discard <| p.answer 0 ["uses", "Square.area", "--in", "web/src/b"]
    openFor (← p.answer 3 ["uses", "Square.area", "--in", "web/src/c"]) "web/src/c/circle.ts:4 can mean area, and the compiler does not say so"

/-- Two files that differ only in the ending keep it in their names, and an import of one is a link. -/
private def tsFile (c : Context) : CheckM Unit := do
  let config := "{\"compilerOptions\":{\"module\":\"esnext\",\"moduleResolution\":\"bundler\",\"target\":\"es2022\",\"jsx\":\"preserve\"},\"include\":[\"src\"]}\n"
  let p ← c.project "endings" [("mitos.toml", "use = [\"grpc\"]\n"), ("tsconfig.json", config), ("src/x.ts", "export const a = 1;\n"),
    ("src/x.tsx", "export function b() { return 2; }\n"), ("src/main.ts", "import { b } from \"./x.tsx\";\nimport \"./x.ts\";\nb();\n")]
  p.case "TypeScript: who imports a file is followed" do
    expectEq "uses" (← users (← p.answer 0 ["uses", "src/x.tsx"])) ["src/main"]
    expectEq "ask --to" (← text (← p.answer 0 ["ask", "src/main", "--to", "src/x.tsx"]) "leads") "yes"

def direct : Suite where
  name := "Direct"
  run c := do leanCases c; goCases c; rootCases c; twoLanguages c; testOnly c; testCases c; needless c; tagged c; goTypes c; marked c; handCases c; tsCases c; tsFile c

end CliTest.Suite
