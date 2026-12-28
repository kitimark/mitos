module

public import CliTest.Suite.Grpc

public section

/-! Links that a person writes, with no reader at all. -/

set_option autoImplicit false

namespace CliTest.Suite

private def toml := "[[wire]]\nfrom = \"job\"\nfollow = \"starts\"\nto = \"job\"\n\n[[link]]\nrel = \"starts\"\nfrom = \"nightly\"\nto = \"backup\"\nat = \"crontab\"\n"

def written : Suite where
  name := "Written"
  run c := do
    let p ← c.project "hand" [("mitos.toml", toml)]
    p.case "a link by hand" do
      let j ← p.answer 0 ["ask", "nightly"]
      expectEq "given" (← texts j "given") ["mitos.toml"]; expectEq "reached" (← reached j) ["job:backup"]; step j "backup" "crontab"
      (← p.run ["ask", "nightly"]).says ["COMPLETE, given mitos.toml", "job nightly reaches 1 job.\n  backup  crontab"]
    p.case "two ways that have a step in common" do
      let link (a b : String) := s!"\n[[link]]\nrel = \"starts\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"{b} here\"\n"
      let ends (a b : String) := (link a b).replace "starts" "ends"
      p.append "mitos.toml" ("\n[[wire]]\nfrom = \"job\"\nfollow = \"ends\"\nto = \"mail\"\n\n[[point]]\nname = \"mail\"\nshow = true\n" ++
        link "backup" "copy" ++ ends "copy" "ok" ++ ends "copy" "bad")
      (← p.run ["ask", "nightly"]).says ["job nightly reaches 2 mail, 2 job.\n  backup  crontab\n    copy  copy here\n      mail ok  ok here\n      mail bad  bad here\n"]
      expectEq "the JSON has each step" (← items (← p.answer 0 ["ask", "nightly"]) "hops").length 4
    p.case "what is near comes first, and the rest is counted by the first step to it" do
      let link (a b : String) := s!"\n[[link]]\nrel = \"starts\"\nfrom = \"{a}\"\nto = \"{b}\"\nat = \"{b} here\"\n"
      let ends (a b : String) := (link a b).replace "starts" "ends"
      let many (job : String) (n : Nat) := String.join ((List.range n).map fun i => ends job s!"{job}{i}")
      p.append "mitos.toml" ("\n[[wire]]\nfrom = \"job\"\nfollow = \"ends\"\nto = \"mail\"\n\n[[point]]\nname = \"mail\"\nshow = true\n" ++
        ends "nightly" "own" ++ link "backup" "deep" ++ many "deep" 30 ++ link "nightly" "side" ++ link "side" "low" ++ many "low" 3)
      let r ← p.run ["ask", "nightly"]
      let at_ := ((r.out.splitOn "\n").findIdx? (has · "mail own")).getD 99
      expect "the nearest is in the first five lines" (at_ < 5) r.out
      r.says ["job nightly reaches 34 mail, 4 job.\n  mail own", "Further away, not shown (--all): "]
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
    p.case "a wrong key" do
      p.edit "mitos.toml" "\nat = " "\natt = "
      let r ← p.run ["ask", "nightly"]; r.code? 1; r.says ["unknown key att in a link"]
    p.case "options" do
      let r ← p.run ["ask", "nightly", "--jsn"]; r.code? 1; r.says ["unknown option --jsn"]
      let r ← p.run ["ask"]; r.code? 1 "no name"; r.says ["ask takes one name"]

end CliTest.Suite
