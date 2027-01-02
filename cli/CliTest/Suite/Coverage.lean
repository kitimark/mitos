module

public import CliTest.Kit
public import Coverage.Project
public import Coverage.Forms

public section

/-!
# The cases of `eval/coverage/`

They run against the `mitos` of this checkout, and each result has to be the stored one. A better one fails too, so that `today.tsv` always says what
`mitos` does now.
-/

namespace CliTest.Suite
open Coverage

/-- What is wrong with the results of a run. Nothing is, if each case has exactly its stored result. -/
private def wrong (stored : Stored Results) (ran : List Tried) (mine : String → Bool := fun _ => true) : List String :=
  (ran.filterMap fun r => match r.results with
    | .error why => some s!"{r.name} is bad: {why}"
    | .ok now =>
      let old := stored.rows.lookup r.name
      let words (x : Results) := s!"{x.to.word} and {x.back.word}"
      if change old now == .same then none else some s!"{r.name} is {words now}, and stored is {(old.map words).getD "nothing"}{String.join (r.why.map ("\n  " ++ ·))}") ++
  (stored.rows.filter fun (n, _) => mine n && ran.all (·.name != n)).map fun (n, _) => s!"{n} is stored, and there is no such case"

private def hint := "If this is meant: lake --dir cli exe mitos-coverage run --save <version>"

private def err {α : Type} (e : Except String α) : String := match e with | .ok _ => "" | .error e => e

private def direct := "== a.go\npackage main\n\nfunc start() { target() }\n\nfunc target() { println(\"HIT\") }\n\nfunc main() { start() }\n== case\nform: a plain call\ntrue: yes\n"

/-- The suites that share the cases, each with its languages. `http` has Go and TypeScript, and its pages are in the second one. -/
def coverageParts : List (String × List String) := [("CoverageTs", ["ts", "http"]), ("CoverageGo", ["go"]), ("CoverageC", ["c", "cpp"]), ("CoverageLean", ["lean"])]

/-- The suite that runs a case. A folder of a language that is in none of the parts stays with `Coverage`, so **no case is left out**. -/
def partOf (case : String) : String :=
  let l := baseOf ((case.splitOn "/").headD "")
  ((coverageParts.find? (·.2.contains l)).map (·.1)).getD "Coverage"

/-- Each case of this part has its stored result. Two parts can run side by side, so each takes two cases at a time. -/
private def sameResults (c : Context) (part : String) : CheckM Unit := do
  let some repo := c.cli.parent | throw (.userError "cli/ has no parent")
  let folder : Folder := ⟨repo / "eval" / "coverage"⟩
  let mine := (← folder.names []).filter (partOf · == part)
  let ran ← if mine.isEmpty then pure [] else folder.run (c.cli / ".lake" / "build" / "bin" / "mitos").toString mine (jobs := 2)
  let no := wrong (← folder.today.load) ran (partOf · == part)
  expect "each case has its stored result" no.isEmpty ("\n".intercalate (no ++ [hint]))

def coverageSuites : List Suite := coverageParts.map fun (name, _) => { name, run := (sameResults · name) }

/-- What the program does, and the cases of a language that no part has. -/
def coverage : Suite where
  name := "Coverage"
  run c := do
    let some repo := c.cli.parent | throw (.userError "cli/ has no parent")
    let folder : Folder := ⟨repo / "eval" / "coverage"⟩
    let mitos := (c.cli / ".lake" / "build" / "bin" / "mitos").toString
    sameResults c "Coverage"
    expectEq "the suite of a case" (["ts/a", "ts-uses/a", "http/a", "go/a", "go-grpc/a", "cpp-uses/a", "lean/a", "rust/a"].map partOf)
      ["CoverageTs", "CoverageTs", "CoverageTs", "CoverageGo", "CoverageGo", "CoverageC", "CoverageLean", "Coverage"]
    let cases ← folder.names []
    expectEq "a part without a case" ((coverageParts.map (·.1)).filter fun p => !cases.any (partOf · == p)) []
    group "each attribute that Lean registers has a row in forms/lean.tsv" do
      -- A new Lean that brings one more fails here, until somebody has looked at it. The version of the other compilers is the one of the machine.
      expectEq "missing or wrong" (← folder.checkForms ["lean"]) []
      -- So this fails with a list that lacks one.
      IO.FS.withTempDir fun tmp => do
        discard <| Cli.sh "cp" #["-r", (repo / "eval" / "coverage" / "forms").toString, (repo / "eval" / "coverage" / "cases").toString, tmp.toString]
        let rows := ((← IO.FS.readFile (tmp / "forms" / "lean.tsv")).splitOn "\n").filter (!·.startsWith "attribute simp\t")
        IO.FS.writeFile (tmp / "forms" / "lean.tsv") ("\n".intercalate rows)
        expect "one that nobody has looked at" ((← Folder.checkForms ⟨tmp⟩ ["lean"]).any (has · "attribute simp"))
    group "each cause is one of causes.tsv" do
      let causes := (← folder.causes).map (·.id)
      let named := (← (← folder.names []).filterMapM fun n => return ((← folder.load n).toOption >>= (·.cause)).map (n, ·))
      expectEq "a case names no other" (named.filter (!causes.contains ·.2)) []
      expectEq "each is named by a case" (causes.filter fun id => named.all (·.2 != id)) []
    group "a difference shows" do
      let now (to back : Result) : List Tried := [{ name := "go/a", form := "", results := .ok ⟨to, back⟩ }]
      let was (to back : Result) : Stored Results := ⟨"v", [("go/a", ⟨to, back⟩)]⟩
      expectEq "none" (wrong (was .missed .open_) (now .missed .open_)) []
      expectEq "better" (wrong (was .missed .open_) (now .reached .open_)) ["go/a is reached and open, and stored is missed and open"]
      expectEq "worse" (wrong (was .reached .reached) (now .reached .open_)) ["go/a is reached and open, and stored is reached and reached"]
      expectEq "as bad" (wrong (was .missed .missed) (now .error .missed)) ["go/a is error and missed, and stored is missed and missed"]
      expectEq "a new case" (wrong ⟨"v", []⟩ (now .apart .apart)) ["go/a is apart and apart, and stored is nothing"]
      expectEq "a line without a case" (wrong (was .apart .apart) []) ["go/a is stored, and there is no such case"]
      expectEq "a bad case" (wrong (was .apart .apart) [{ name := "go/a", form := "", results := .error "x" }]) ["go/a is bad: x"]
    group "worse" do
      let to (old now : Result) := change (some ⟨old, .reached⟩) ⟨now, .reached⟩
      expectEq "a loss" [to .reached .open_, to .open_ .tooWide, to .tooWide .missed, to .reached .error] [.worse, .worse, .worse, .worse]
      expectEq "one of the two worst for the other" [to .error .missed, to .missed .error] [.worse, .worse]
      expectEq "no loss" [to .error .open_, to .missed .reached, to .missed .missed, to .apart .reached] [.better, .better, .same, .other]
    group "a case that is refused" do
      for (text, why) in [
          (direct.replace "a.go" "../a.go", "a file is not below the folder of the case: ../a.go"),
          (direct.replace "a.go" "/a.go", "a file is not below"), (direct.replace "a.go" "b/../../a.go", "a file is not below"),
          (direct.replace "a.go" ".git/hooks/a", "a file is not below"),
          (direct.replace "true: yes" "true: yess", "`true: yess` is neither yes nor no"),
          (direct ++ "truth: me\n", "`truth: me` can only be hand"), (direct ++ "truth: change\n", "`truth: change` is only for a case in lean/"),
          (direct ++ "compile: no\n", "`compile: no` can only be yes"), (direct ++ "compile: yes\n", "`compile: yes` is only for a case in ts/"),
          (direct ++ "isue: #1\n", "the row `isue: #1` does not start with one of form, true"),
          (direct ++ "true: no\n", "the row `true` is there twice"), (direct ++ "issue:\n", "nothing stands after `issue:`"),
          (direct.replace "true: yes\n" "", "no row `true`"), (direct.replace "form: a plain call\n" "", "no row `form`"),
          (direct ++ "== a.go\n", "the file a.go is there twice"), ("x\n" ++ direct, "text before the first line"), ("== a.go\n", "no file `case`")] do
        let e := err (readCase "go/a" text)
        expect s!"says {why}" (has e why) e
      expect "a language" (has (err (readCase "py/a" direct)) "no language has the folder py") ""
      expectEq "and the plain one is not" (err (readCase "go/a" direct)) ""
    group "a stored line that is refused" do
      for (line, why) in [("go/a\treachd\tapart", "line 3: reachd is no result"), ("go/a\tapart", "line 3: it does not have these cells"),
          ("go/b\tapart\tapart\ngo/b\topen\topen", "line 4: go/b is there twice")] do
        let e := err (casesFormat.load s!"# v\n#\n{line}\n")
        expect s!"says {why}" (has e why) e
      expect "no version" (has (err (casesFormat.load "go/a\tapart\tapart\n")) "line 1 has to be") ""
    group "what mitos said" do
      let saidTo := saidTo ["a.ts"]
      let saidIn := saidIn ["a.ts"]
      let far (at_ : String) := s!"\{\"leads\": \"unknown\", \"missing\": \{\"word\": \"resolved\", \"unless\": [\{\"reasons\": [\"{at_} takes a member\"]}]}}"
      expectEq "as far as somebody resolves" [saidTo (some 0) (far "a.ts:3"), saidTo (some 0) (far "b.ts:3")] [.resolved true, .resolved false]
      expectEq "to" [saidTo (some 0) "{\"leads\": \"yes\"}", saidTo (some 3) "{\"leads\": \"unknown\"}", saidTo (some 1) "", saidTo none "{\"leads\": \"no\"}",
        saidTo (some 137) "{\"leads\": \"no\"}", saidTo (some 0) "{\"leads\": \"maybe\"}"] [.yes, .unknown, .error, .error, .error, .error]
      let back (names : String) (complete : Bool) := s!"\{\"reached\": [{names}], \"complete\": {complete}}"
      expectEq "a file" (saidIn ["reached"] ["A.lean"] (some 0) (back "{\"name\": \"A.lean\"}" true)) .yes
      expectEq "back" [saidIn ["reached"] ["start"] (some 0) (back "{\"name\": \"a.start\"}" true), saidIn ["reached"] ["start"] (some 0) (back "{\"name\": \"a.start2\"}" true),
        saidIn ["reached"] ["start"] (some 3) (back "" false), saidIn ["reached"] ["start"] (some 1) "", saidIn ["reached"] ["start"] (some 0) "{\"reached\": []}"] [.yes, .no, .unknown, .error, .error]
    group "names" do
      expectEq "an end" (["a.A.target", "b/A.target", "A.target", "a.BA.target", "a.B.target", "A.target.f"].map (endOf "A.target")) [true, true, true, false, false, false]
    -- The program itself, in a folder of its own.
    let own := c.tmp / "cases" / "go"
    IO.FS.createDirAll own
    let program := (c.cli / ".lake" / "build" / "bin" / "mitos-coverage").toString
    let call (args : List String) (env : Array (String × Option String) := #[]) : IO Ran := do
      let args := (args ++ ["--cases", c.tmp.toString]).toArray
      let o ← IO.Process.output { cmd := program, args, env }
      return ⟨" ".intercalate (program :: args.toList), o.exitCode, o.stdout, o.stderr⟩
    let write (name text : String) : IO Unit := IO.FS.writeFile (own / s!"{name}.txt") text
    group "one bad case does not stop the others" do
      write "direct" direct
      write "liar" (direct.replace "true: yes" "true: no")
      write "by-hand" (direct ++ "truth: hand\n")
      write "outside" (direct.replace "a.go" "../../outside.go")
      IO.FS.writeBinFile (own / "latin.txt") ⟨#[0x3d, 0x3d, 0x20, 0xe9]⟩
      let r ← call ["run", "--mitos", mitos, "--save", "v"]; r.code? 1
      r.says ["go/direct                          reached   reached   NEW", "BAD CASE: it is not a text in UTF-8", "BAD CASE: it says `true: no`, but the program shows a way",
        "BAD CASE: it says `truth: hand`, but the program shows the way",
        "BAD CASE: a file is not below", "WORSE, bad or gone: go/by-hand, go/latin, go/liar, go/outside", "Not saved"]
      expect "nothing is saved" (!(← (c.tmp / "today.tsv").pathExists))
      for n in ["liar", "by-hand", "outside", "latin"] do IO.FS.removeFile (own / s!"{n}.txt")
    group "another number for target decides in Lean" do
      let lean := c.tmp / "cases" / "lean"
      IO.FS.createDirAll lean
      -- The csimp theorem leads the program to `target`, and the kernel sees only `slow`. `far` stands next to it and is not used.
      let text (start truth : String) := s!"== A.lean\ndef target : Nat := 7\ndef slow (_ : Nat) : Nat := 7\ndef fast (_ : Nat) : Nat := target
@[csimp] theorem same : @slow = @fast := rfl\ndef start : Nat := {start}\n== A/B.lean\nimport A\ndef far := target\n== case\nform: x\ntrue: {truth}\ntruth: change\n"
      IO.FS.writeFile (lean / "needs.txt") (text "slow 0" "yes")
      IO.FS.writeFile (lean / "says-no.txt") (text "slow 0" "no")
      IO.FS.writeFile (lean / "apart.txt") ("== A/S.lean\ndef target : Nat := 7\n== A.lean\nimport A.S\ndef start : Nat := 7\n== case\nform: x\ntrue: no\ntruth: change\n")
      let r ← call ["run", "lean/", "--mitos", mitos]; r.code? 1
      let line (name why : String) := s!"{name.pushn ' ' (34 - name.length)} {why}"
      r.says [line "lean/apart" "apart     apart", line "lean/says-no" "BAD CASE: it says `true: no`, but the program shows a way"]
      r.silent (line "lean/needs" "BAD CASE")
      IO.FS.removeDirAll lean
    group "a case of mitos uses that shows nothing" do
      let uses := c.tmp / "cases" / "go-uses"
      IO.FS.createDirAll uses
      let text := direct.replace "HIT\") }" "\") } // target"
      for (name, text) in [("good", text), ("no-mark", direct), ("other-line", text.replace "func main() { start() }" "func main() { start() } // target"),
          ("no-start", text.replace "func start()" "func (T) start()"), ("broken", text.replace "start() }" "stat() }"), ("not-so", text.replace "true: yes" "true: no")] do
        IO.FS.writeFile (uses / s!"{name}.txt") text
      let r ← call ["run", "go-uses/", "--mitos", mitos]; r.code? 1
      let line (name why : String) := s!"{name.pushn ' ' (34 - name.length)} {why}"
      r.says [line "go-uses/good" "reached   reached", line "go-uses/no-mark" "BAD CASE: it needs `// target`", line "go-uses/other-line" "BAD CASE: it needs `// target`",
        line "go-uses/no-start" "BAD CASE: start is not declared", line "go-uses/broken" "BAD CASE: it does not compile: exit 1: ", "undefined: stat",
        line "go-uses/not-so" "BAD CASE: it says `true: no`, but the program shows a way"]
      IO.FS.removeDirAll uses
    group "save, and compare" do
      let r ← call ["run", "--mitos", mitos, "--save", "v 1"]; r.code? 0
      let file := c.tmp / "today.tsv"
      expectEq "the file" (← IO.FS.readFile file) "# v 1\n# case\task start --to target\task target --back\ngo/direct\treached\treached\n"
      IO.FS.writeFile file ((← IO.FS.readFile file).replace "reached\treached" "missed\treached")
      group "gaps" do
        let r ← call ["gaps"]; r.code? 0
        r.says ["| go | ask start --to target | 1 | 0 | 1 (100.0%) | 0 | 0 | 0 |", "| go | ask target --back | 1 | 1 (100.0%) | 0 | 0 | 0 | 0 |",
          "| no cause yet | - | 1 | 1 | 0 | 0 | 0 |", "- no cause yet: go/direct"]
        write "direct" (direct ++ "issue: #7\n")
        let r ← call ["gaps"]; r.code? 0; r.says ["| #7 | #7 | 1 | 1 | 0 | 0 | 0 |", "- #7: go/direct"]; r.silent "no cause yet"
        write "direct" (direct ++ "cause: lost\n")
        let r ← call ["gaps"]; r.code? 1; r.says ["go/direct: causes.tsv has no cause lost"]
        IO.FS.writeFile (c.tmp / "causes.tsv") "# x\nlost\t#8\tNobody looks there\n"
        let r ← call ["gaps"]; r.code? 0; r.says ["| lost | #8 | 1 | 1 | 0 | 0 | 0 | 0 | Nobody looks there |", "| **all** |  | 1 | 1 | 0 | 0 | 0 | 0 | 1 groups, and each gap is in one |"]
        write "new" direct
        let r ← call ["gaps"]; r.code? 1; r.says ["go/new has no stored result"]
        IO.FS.removeFile (own / "new.txt")
        write "direct" direct
      let r ← call ["list", "--gaps"]; r.code? 0; r.says ["go/direct                          missed    reached   a plain call"]
      let r ← call ["run", "dir", "--mitos", mitos]; r.code? 0; r.says ["BETTER", "Nothing got worse"]
      let r ← call ["run", "dir", "--save", "v"]; r.code? 1; r.says ["--save needs all cases"]
      let r ← call ["run", "nothing"]; r.code? 1; r.says ["no case has this name"]
      let r ← call ["run", "--mitoss", mitos]; r.code? 1; r.says ["--mitoss is no option"]
      for args in [["--save", "--gaps"], ["--save"], ["--mitos", "--save", "v"]] do
        let r ← call ("run" :: args); r.code? 1; r.says [s!"the value of {args.headD ""} is missing"]
      let good ← IO.FS.readFile file
      IO.FS.writeFile file (good ++ "go/gone\treached\treached\n")
      let r ← call ["run", "dir", "--mitos", mitos]; r.code? 1; r.says ["GONE: it is stored, and there is no such case", "WORSE, bad or gone: go/gone"]
      IO.FS.writeFile file good
      let broken := c.tmp / "broken"
      IO.FS.writeFile broken "#!/bin/sh\n[ \"$1\" = --help ]\n"
      discard <| must c.tmp "chmod" #["+x", broken.toString]
      let r ← call ["run", "--mitos", broken.toString, "--save", "v"]; r.code? 1; r.says ["WORSE", "Not saved, because 1 answer cannot be used"]
      expectEq "a program that does not work changes nothing" (← IO.FS.readFile file) good
    group "a tool that is missing" do
      let bin := c.tmp / "bin"
      IO.FS.createDirAll bin
      for t in ["git", "bash"] do discard <| must c.tmp "ln" #["-s", (← must c.tmp "which" #[t]).trimAscii.copy, (bin / t).toString]
      let r ← call ["run", "--mitos", mitos] #[("PATH", some bin.toString)]; r.code? 1
      r.says ["this needs `go`, and no program with that name was found"]; r.silent "missed"
      let r ← call ["run"] #[("PATH", some bin.toString)]; r.code? 1
      r.says ["this needs `mitos`, and no program with that name was found"]; r.silent "missed"
    group "a time limit" do
      -- The child of the program would write the file a second later.
      let log := c.tmp / "log"
      let code ← Cli.Case.runFor 1 c.tmp log log "bash" #["-c", "(sleep 2; touch late) & echo here; wait"] #[]
      expectEq "stopped" (code, ← Cli.Case.readLog log) (none, "here\n")
      IO.sleep 1500
      expect "with all that it started" (!(← (c.tmp / "late").pathExists))

end CliTest.Suite
