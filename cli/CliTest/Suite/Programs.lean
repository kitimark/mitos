module

public import CliTest.Suite.Grpc

public section

/-! What `mitos ask` leaves out because it is in another program: two of them share a list in a package. -/

namespace CliTest.Suite
private def lib := "package lib\n\ntype H interface{ Run() }\n\nvar all []H\n\nfunc Add(h H) { all = append(all, h) }\n\n" ++
  "func Go() {\n\tfor _, h := range all {\n\t\th.Run()\n\t}\n}\n"

/-- A program with a type of its own, whose method calls `only_<name>`. -/
private def prog (name : String) (imports body : String := "") : String × String := (s!"{name}/main.go",
  "package main\n\nimport (\n\t\"x/lib\"\n" ++ imports ++ s!")\n\ntype T struct\{}\n\nfunc (T) Run() \{ only_{name}() }\n\nfunc only_{name}() \{}\n\nfunc main() \{\n\tlib.Add(T\{})\n\tlib.Go()\n{body}}\n")

private def two := [("go.mod", "module x\n\ngo 1.24\n"), ("lib/lib.go", lib), prog "p", prog "q"]

private def leads (p : Project) (args : List String) (yes : Bool) : CheckM Unit := do
  let r ← p.run ("ask" :: args ++ ["--use", "grpc"])
  r.code? 0; r.says [if yes then "? yes" else "? no"]

def programs : Suite where
  name := "Programs"
  run c := do
    let p ← c.project "programs" two
    p.case "two programs with one list" do
      leads p ["p.main", "--to", "only_q"] false
      leads p ["q.main", "--to", "only_q"] true
      leads p ["only_q", "--to", "p.main", "--back"] false
      leads p ["only_q", "--to", "q.main", "--back"] true
      -- What both programs have can run in each of them.
      leads p ["lib.Go", "--to", "only_q"] true
      leads p ["lib.Go", "--to", "only_p"] true
    p.case "the lists" do
      let j ← p.answer 0 ["ask", "p.main", "--use", "grpc"]
      reaches j "code:p.only_p"; noReach j "only_q"
      let j ← p.answer 0 ["ask", "only_q", "--back", "--use", "grpc"]
      reaches j "code:q.main"; reaches j "code:lib.Go"; noReach j "p.main"
    -- For more than one start nothing is left out, so no `NO` can be wrong.
    p.case "a name with a star" do leads p ["*.main", "--to", "only_q"] true
    let with_ (name : String) (files : List (String × String)) (act : Project → CheckM Unit) : CheckM Unit := do
      let p ← c.project s!"programs-{name}" (two ++ files); p.case name do act p
    with_ "imports" [("far/far.go", "package far\n\nimport \"x/lib\"\n\ntype T struct{}\n\nfunc (T) Run() { only_far() }\n\nfunc only_far() {}\n\nfunc init() { lib.Add(T{}) }\n"),
        ("mid/mid.go", "package mid\n\nimport _ \"x/far\"\n"), prog "r" "\t_ \"x/mid\"\n"] fun p => do
      leads p ["r.main", "--to", "only_far"] true
      leads p ["p.main", "--to", "only_far"] false
      -- `far` is never in one program with `p`, and with `r` it is.
      let j ← p.answer 0 ["ask", "only_far", "--back", "--use", "grpc"]
      reaches j "code:r.main"; noReach j "p.main"
    -- What a plugin has comes in while the program runs. `q` is a program, and nobody loads it.
    with_ "plugin" [prog "r" "\t\"plugin\"\n" "\tplugin.Open(\"s.so\")\n",
        ("s/main.go", "package main\n\nimport \"x/lib\"\n\ntype T struct{}\n\nfunc (T) Run() { only_s() }\n\nfunc only_s() {}\n\nfunc init() { lib.Add(T{}) }\n\nfunc main() {}\n")] fun p => do
      leads p ["r.main", "--to", "only_s"] true
      leads p ["r.main", "--to", "only_q"] false
      leads p ["p.main", "--to", "only_s"] false
      leads p ["only_s", "--to", "r.main", "--back"] true
    -- Nobody knows what an import brings that is not found, so for this program no package is left out but another `main`.
    with_ "a missing import" [("far/far.go", "package far\n\nimport \"x/lib\"\n\ntype T struct{}\n\nfunc (T) Run() { only_far() }\n\nfunc only_far() {}\n"),
        prog "r" "\t_ \"x/nowhere\"\n"] fun p => do
      leads p ["r.main", "--to", "only_far"] true
      -- The import opens each answer of the module.
      let r ← p.run ["ask", "p.main", "--to", "only_far", "--use", "grpc"]; r.opens; r.says ["? not known", "x/nowhere is not found"]
    -- An error of types takes no import away.
    with_ "an error of types" [("r/more.go", "package main\n\nvar x int = \"\"\n"), prog "r"] fun p => do
      let r ← p.run ["ask", "r.main", "--to", "only_q", "--use", "grpc"]; r.silent "? yes"
    -- A person can write a link from one program to another.
    let q ← c.project "programs-hand" (two ++ [("mitos.toml", "use = [\"grpc\"]\n\n[[link]]\nrel = \"uses\"\nfrom = \"p.main\"\nto = \"q.main\"\n")])
    q.case "a link that a person wrote" do leads q ["p.main", "--to", "only_q"] true
    let q ← c.project "programs-wire" (two ++ [("mitos.toml",
      "use = [\"grpc\"]\ncomplete = [\"starts\"]\n\n[[wire]]\nfrom = \"code\"\nfollow = \"starts\"\nto = \"code\"\n\n[[link]]\nrel = \"starts\"\nfrom = \"p.main\"\nto = \"q.main\"\n")])
    q.case "a relation that leaves the program" do
      leads q ["p.main", "--to", "only_q"] true
      leads q ["only_q", "--to", "p.main", "--back"] true
      leads q ["q.main", "--to", "only_p"] false

end CliTest.Suite
