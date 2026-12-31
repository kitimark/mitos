module

public import CliTest.Suite.Grpc

public section

/-! Links that a person writes, with no reader at all. -/

namespace CliTest.Suite

private def toml := "[[wire]]\nfrom = \"job\"\nfollow = \"starts\"\nto = \"job\"\n\n[[link]]\nrel = \"starts\"\nfrom = \"nightly\"\nto = \"backup\"\nat = \"crontab\"\n"

def written : Suite where
  name := "Written"
  run c := do
    let p ← c.project "hand" [("mitos.toml", toml)]
    p.case "a link by hand" do
      let j ← p.answer 0 ["ask", "nightly"]
      expectEq "given" (← texts j "given") ["mitos.toml"]; expectEq "reached" (← reached j) ["job:backup"]; step j "backup" "crontab"
      (← p.run ["ask", "nightly"]).says ["job nightly, what does it reach: 1 job\nmissing: none\nwrong: none, mitos.toml has it\n  written\n    backup  crontab\nbasis: mitos.toml; walk proved"]
    p.case "two ways that have a step in common" do
      let link (a b : String) := s!"\n[[link]]\nrel = \"starts\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"{b} here\"\n"
      let ends (a b : String) := (link a b).replace "starts" "ends"
      p.append "mitos.toml" ("\n[[wire]]\nfrom = \"job\"\nfollow = \"ends\"\nto = \"mail\"\n\n[[point]]\nname = \"mail\"\nshow = true\n" ++
        link "backup" "copy" ++ ends "copy" "ok" ++ ends "copy" "bad")
      (← p.run ["ask", "nightly"]).says ["job nightly, what does it reach: 2 mails, 2 jobs\n", "    backup  crontab\n      copy  copy here\n        mail bad  bad here\n        mail ok  ok here\n"]
      expectEq "the JSON has each step" (← items (← p.answer 0 ["ask", "nightly"]) "hops").length 4
    p.case "what is near comes first, and the rest is counted by the first step to it" do
      let link (a b : String) := s!"\n[[link]]\nrel = \"starts\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"{b} here\"\n"
      let ends (a b : String) := (link a b).replace "starts" "ends"
      let many (job : String) (n : Nat) := String.join ((List.range n).map fun i => ends job s!"{job}{i}")
      p.append "mitos.toml" ("\n[[wire]]\nfrom = \"job\"\nfollow = \"ends\"\nto = \"mail\"\n\n[[point]]\nname = \"mail\"\nshow = true\n" ++
        ends "nightly" "own" ++ link "backup" "deep" ++ many "deep" 30 ++ link "nightly" "side" ++ link "side" "low" ++ many "low" 3)
      let r ← p.run ["ask", "nightly"]
      let at_ := ((r.out.splitOn "\n").findIdx? (has · "mail own")).getD 99
      expect "the nearest is in the first six lines" (at_ < 6) r.out
      r.says ["job nightly, what does it reach: 34 mails, 4 jobs\n", "  written\n    mail own", "Further away, not shown (--all): "]
      -- What is shown and what is counted are all of it.
      let shown := ((r.out.splitOn "\n").filter fun l => has l "mail " && has l " here").length
      let counted := (r.out.splitOn "\n").filterMap fun l => match (l.splitOn " through ") with
        | [n, _] => n.trimAscii.toNat?
        | _ => none
      expect "some are counted" (counted.sum > 0) r.out
      expectEq "none is lost" (shown + counted.sum) 34
      let all ← p.run ["ask", "nightly", "--all"]
      expectEq "--all shows each" ((all.out.splitOn "\n").filter fun l => has l "mail " && has l " here").length 34
      all.silent "Further away"
      expectEq "the JSON has each" (((← reached (← p.answer 0 ["ask", "nightly"])).filter (has · "mail:")).length) 34
    p.case "whether one thing leads to another" do
      let link (a b : String) := s!"\n[[link]]\nrel = \"starts\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"{b} here\"\n"
      p.append "mitos.toml" (link "backup" "far1" ++ link "nightly" "side" ++ link "side" "far2" ++ link "far2" "far3" ++ link "alone" "nightly")
      let r ← p.run ["ask", "nightly", "--to", "far3"]; r.code? 0
      r.says ["Does job nightly lead to job far3? yes, in 3 steps\nwrong: none, mitos.toml has each of the 3 steps. Whether its conditions hold is not checked\n  job nightly\n  side  side here\n  far2  far2 here\n  far3  far3 here\n"]
      let r ← p.run ["ask", "far3", "--to", "alone"]; r.code? 0; r.says ["Does job far3 lead to job alone? no\nbasis: mitos.toml; walk proved"]
      let r ← p.run ["ask", "nightly", "--to", "far3", "--back"]; r.code? 0; r.says ["Does job nightly come from job far3? no\n"]
      let r ← p.run ["ask", "far3", "--to", "alone", "--back"]; r.code? 0; r.says ["Does job far3 come from job alone? yes, in 4 steps, backwards\n"]
      let r ← p.run ["ask", "a*", "--to", "far*"]; r.code? 0; r.says ["Does a* lead to far*? yes, in 3 steps\n", "  job alone\n"]
      let r ← p.run ["ask", "side", "--to", "side"]; r.code? 1; r.says ["the same thing"]
      -- A pattern stands for the others, and one name cannot be at both ends of a question about many.
      let r ← p.run ["ask", "far*", "--to", "far3"]; r.code? 0; r.says ["Does far* lead to job far3? yes, in 1 step\n", "  job far2\n"]
      let r ← p.run ["ask", "far2", "--to", "far*"]; r.code? 0; r.says ["Does job far2 lead to far*? yes, in 1 step\n"]
      let r ← p.run ["ask", "far3", "--to", "far*"]; r.code? 0; r.says ["Does job far3 lead to far*? no\n"]
      let r ← p.run ["ask", "far*", "--to", "f*"]; r.code? 1; r.says ["far* and f* both have far"]
      let r ← p.run ["ask", "side", "--to", "gone"]; r.code? 1; r.says ["nothing is named gone"]
      let j ← p.answer 0 ["ask", "nightly", "--to", "far3"]
      expectEq "leads" (← text j "leads") "yes"; expectEq "steps" (← items j "way").length 3
      expectEq "leads not" (← text (← p.answer 0 ["ask", "far3", "--to", "alone"]) "leads") "no"
    p.case "a wrong key" do
      p.edit "mitos.toml" "\nat = " "\natt = "
      let r ← p.run ["ask", "nightly"]; r.code? 1; r.says ["unknown key att in a link"]
    p.case "a language that nobody follows here" do
      p.write "go.mod" "module a\n\ngo 1.24\n"
      let r ← p.run ["ask", "Serve"]; r.code? 1; r.says ["nothing is named Serve\n", "Go is here, and mitos.toml does not follow it. Add --use grpc"]
    p.case "options" do
      let r ← p.run ["ask", "nightly", "--jsn"]; r.code? 1; r.says ["unknown option --jsn"]
      let r ← p.run ["ask"]; r.code? 1 "no name"; r.says ["ask takes a name"]

end CliTest.Suite
