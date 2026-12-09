module

public import Lean.CoreM
public import Lean.Util.CollectAxioms
public import MitosGate.AuditView
public import MitosGate.LandCloses
import all MitosGate.Base.Text

@[expose] public section

namespace MitosGate.LandCloses

namespace Fixture

def repo : List Char := "kitimark/mitos".toList

def namedIn (body : String) : List Nat := named repo body.toList

theorem theRepositorysOwnForms :
    [namedIn "Closes #509\n\nWhy.", namedIn "Closes #485.\n\nWhy.",
      namedIn "Closes #539. Part of #521.", namedIn "Closes #68. Closes #75: its three items",
      namedIn "Part of #179. Closes #217: its one blocking item is fixed here.",
      namedIn "Make every PR fail when the readers disagree. Closes #361."] =
      [[509], [485], [539], [68, 75], [217], [361]] := by decide +kernel
theorem aMarkerCommentAboveIsRead :
    [namedIn "<!-- CURSOR_AGENT_PR_BODY_BEGIN -->\nCloses #485.\n\nThe nightly canary fails.",
      namedIn "<!-- claude-projects-attribution: {\"github_login\":\"kitimark\"} -->\n\n## What\n\n- `mitos-gate watch unanswered --owner <login>` lists the owner's words.\n\nCloses #562"] =
      [[485], [562]] := by decide +kernel
theorem partOfClosesNothing :
    namedIn "Part of #520\nPart of #509\n\n## Goal" = [] := by decide +kernel
theorem everyKeywordInAnyCase :
    namedIn "close #1\nCloses #2\nCLOSED #3\nfix #4\nFixes #5\nfixED #6\nresolve #7\nResolves #8\nRESOLVED #9" =
      [1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide +kernel
theorem otherWordsCloseNothing :
    namedIn "Refs #5\nSee #6\nCloses: #7\nCloses#8\nClosing #9\nUnfixes #10\nAuto-fixes #11\nCloses  #12\nFixes\t#13" =
      [] := by decide +kernel
theorem aKeywordInProseCloses : namedIn "So this does not close #147." = [147] := by decide +kernel
theorem eachReferenceNeedsItsKeyword :
    [namedIn "Closes #5, fixes #6", namedIn "Closes #5, #6", namedIn "Closes #5 and closes #6"] =
      [[5, 6], [5], [5, 6]] := by decide +kernel
theorem whatMayFollowTheNumber :
    [namedIn "Closes #5.", namedIn "Closes #5 (the bug)", namedIn "Closes #5.x", namedIn "Closes #5)",
      namedIn "Closes #5a", namedIn "Closes #5_", namedIn "Closes #5/6", namedIn "Closes #5:\tx",
      namedIn "Closes #5#", namedIn "Closes #5#6"] =
      [[5], [5], [], [], [], [], [], [5], [], []] := by decide +kernel
theorem numbersOfOneToSevenDigits :
    [namedIn "Closes #0", namedIn "Closes #05", namedIn "Closes #9999999", namedIn "Closes #10000000",
      namedIn "Closes #"] = [[], [], [9999999], [], []] := by decide +kernel
theorem fullNamesOfThisRepositoryOnly :
    [namedIn "Closes kitimark/mitos#5", namedIn "Fixes KitiMark/Mitos#6",
      namedIn "Closes other/mitos#7", namedIn "Closes kitimark/mitos-x#8",
      namedIn "Closes kitimark#9", namedIn "Closes a/b/c#10"] = [[5], [6], [], [], [], []] := by
  decide +kernel
theorem anEmptySegmentIsNoName :
    [repoName "kitimark//mitos".toList, repoName "kitimark/mitos/".toList,
      repoName "/kitimark/mitos".toList, repoName "kitimark/mitos".toList] =
      [false, false, false, true] := by decide +kernel
theorem aListItemIsRead :
    [namedIn "- Closes #5", namedIn "* Closes #5", namedIn "+ Closes #5", namedIn "1. Closes #5",
      namedIn "10) Closes #5", namedIn "123456789. Closes #5"] =
      [[5], [5], [5], [5], [5], [5]] := by decide +kernel
theorem onlyALetterFirstText :
    [namedIn " Closes #5", namedIn "    Closes #5", namedIn "> Closes #5", namedIn "# Closes #5",
      namedIn "**Closes #5**", namedIn "(Closes #5)", namedIn "| Closes #5 |", namedIn "-Closes #5",
      namedIn "-  Closes #5", namedIn "- - Closes #5", namedIn "1234567890. Closes #5",
      namedIn "1.Closes #5", namedIn "- [x] Closes #5"] =
      [[], [], [], [], [], [], [], [], [], [], [], [], []] := by decide +kernel
theorem aTextLineInsideABlockIsRead :
    [namedIn "> a\nCloses #5", namedIn "Closes #5\n===", namedIn "a | b\n--|--\nCloses #5 | x"] =
      [[5], [5], [5]] := by decide +kernel
theorem crlfLines : namedIn "Closes #5\r\nFixes #6\r\n" = [5, 6] := by decide +kernel
theorem aLoneCarriageReturnStopsReading :
    [namedIn "a\r\r    Closes #5", namedIn "a\r\r\tCloses #5", namedIn "- a\r\r      Closes #5",
      namedIn "Closes #5 \rx", namedIn "Closes #4\na\rb\nCloses #6",
      namedIn "Closes #4\r\n\r\r\nCloses #6"] =
      [[], [], [], [], [4], [4]] := by decide +kernel
theorem eachNumberOnce : namedIn "Closes #5\nFixes #6\nresolves #5" = [5, 6] := by decide +kernel
theorem tenAreNamedElevenAreNot :
    [namedIn "Closes #1, closes #2, closes #3, closes #4, closes #5\nCloses #6, closes #7, closes #8, closes #9, closes #10",
      namedIn "Closes #1, closes #2, closes #3, closes #4, closes #5\nCloses #6, closes #7, closes #8, closes #9, closes #10\nCloses #11"] =
      [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10], []] := by decide +kernel
theorem anotherRepositoryDoesNotCount :
    namedIn "Closes a/b#1, closes a/b#2, closes a/b#3, closes a/b#4, closes a/b#5, closes a/b#6\nCloses #7" =
      [7] := by decide +kernel
theorem codeInTheLineClosesNothing :
    [namedIn "`Closes #5`", namedIn "Step 2b (#246, `Closes #190`), is open.",
      namedIn "Use `x` here. Closes #5", namedIn "Closes #5 with `x`", namedIn "Closes #5`x`"] =
      [[], [], [], [5], []] := by decide +kernel
theorem aCodeSpanLeftOpenTaintsItsParagraph :
    [namedIn "Use `x`\nCloses #5", namedIn "Use `x\nCloses #5\n`", namedIn "Use ``x`\nCloses #5",
      namedIn "Use `x\n\nCloses #5", namedIn "Use `x\n<!-- y -->\nCloses #5",
      namedIn "Use \\`x\nCloses #5", namedIn "Use `x\\`\nCloses #5",
      namedIn "See https://a/` `x\nCloses #5", namedIn "See WWW.a/` `x\nCloses #5"] =
      [[5], [], [], [5], [5], [5], [5], [], []] := by decide +kernel
theorem aLinkStrikeOrMathTaintsItsParagraph :
    [namedIn "$x\nCloses #5", namedIn "[a\nCloses #5](u)", namedIn "~~a\nCloses #5~~",
      namedIn "[a](u)\n\nCloses #5", namedIn "`[`, `~`\nCloses #5", namedIn "A \\\nCloses #5",
      namedIn "A & B closes #5"] = [[], [], [], [5], [5], [5], []] := by decide +kernel
theorem aBlankLineOfSpacesEndsAParagraph : namedIn "Use `x\n \t\nCloses #5" = [5] := by
  decide +kernel
theorem aFenceHidesItsLines :
    [namedIn "```\nCloses #5\n```\nCloses #6", namedIn "```lean\nCloses #5\n```\n\nCloses #6",
      namedIn "~~~ `x`\nCloses #5\n~~~\nCloses #6", namedIn "````\n```\nCloses #5\n````\nCloses #6",
      namedIn "~~~\n```\nCloses #5\n~~~\nCloses #6", namedIn "```\nx\n   ```\nCloses #6",
      namedIn "```\nx\n```\t\nCloses #6", namedIn "Use `x\n```\ny\n```\nCloses #6",
      namedIn "Closes #4\n\n```\nx\n```\n\nCloses #5"] =
      [[6], [6], [6], [6], [6], [6], [6], [6], [4, 5]] := by decide +kernel
theorem anOpenFenceHidesTheRest :
    [namedIn "```\nCloses #5", namedIn "```\nx\n    ```\nCloses #5",
      namedIn "```\nx\n``` y\nCloses #5", namedIn "````\nx\n```\nCloses #5",
      namedIn "```\nx\n~~~\nCloses #5"] = [[], [], [], [], []] := by decide +kernel
theorem aFenceElsewhereStops :
    [namedIn "``` `x`\nCloses #5\n```\nCloses #6", namedIn "  ```\nx\n  ```\nCloses #6",
      namedIn "- a\n  ```\n  x\n  ```\nCloses #6", namedIn "Use ``` here.\n\nCloses #6",
      namedIn "$$\n\nCloses #5\n\n$$\nCloses #6"] = [[], [], [], [], []] := by decide +kernel
theorem htmlClosesNothingAfterIt :
    [namedIn "<!--\nCloses #5\n-->", namedIn "<pre>\n\nCloses #5\n</pre>", namedIn "a <b\n\nCloses #5",
      namedIn "<!-- a --> b -->\n\nCloses #5", namedIn "<!-- a --!> <pre> -->\n\nCloses #5",
      namedIn "<!-->\nCloses #5", namedIn " <!-- x -->\nCloses #5",
      namedIn "Closes #4 <!-- x -->\nCloses #5", namedIn "Use \\`<b>`\n\nCloses #5",
      namedIn "Use ``<b>`\n\nCloses #5", namedIn "Use `a <b\n\nCloses #5"] =
      [[], [], [], [], [], [], [], [4], [], [], []] := by decide +kernel
theorem aLessThanInCodeDoesNotStop :
    [namedIn "Run `x <n>` here.\n\nCloses #5", namedIn "Run `x <n>` here.\nCloses #5",
      namedIn "- `a <b>` and ``c `<d>` e``\n\nCloses #5", namedIn "Run `\\<n>`.\n\nCloses #5"] =
      [[5], [5], [5], [5]] := by decide +kernel
theorem aLessThanBesideAPipeDollarLinkOrTaintStops :
    [namedIn "| `<n>` | x |\n\nCloses #5", namedIn "Run `<n>` for $5.\n\nCloses #5",
      namedIn "See https://a/`<pre>`\n\nCloses #5", namedIn "See www.a/`<pre>`\n\nCloses #5",
      namedIn "Use `x\nRun `<n>`\n\nCloses #5", namedIn "[a](u)\nRun `<n>`\n\nCloses #5"] =
      [[], [], [], [], [], []] := by decide +kernel

def here (n : Nat) (state : String) (pull : Bool := false) : Issue :=
  ⟨n, apiRepos ++ repo, pull, state.toList⟩

def closesIn (body : String) (reads : List (Nat × Issue)) : List Nat :=
  closes repo body.toList (reads.lookup ·)

theorem anOpenIssueCloses : closesIn "Closes #5" [(5, here 5 "open")] = [5] := by decide +kernel
theorem aPullRequestNeverCloses :
    closesIn "Closes #5" [(5, here 5 "open" (pull := true))] = [] := by decide +kernel
theorem aClosedIssueStaysAsItIs : closesIn "Closes #5" [(5, here 5 "closed")] = [] := by
  decide +kernel
theorem anUnreadIssueNeverCloses : closesIn "Closes #5, fixes #6" [(6, here 6 "open")] = [6] := by
  decide +kernel
theorem aReadOfAnotherIssueOrRepositoryNeverCloses :
    [closesIn "Closes #5" [(5, here 6 "open")],
      closesIn "Closes #5" [(5, ⟨5, apiRepos ++ "other/mitos".toList, false, "open".toList⟩)]] =
      [[], []] := by decide +kernel

end Fixture

open Lean in
def Fixtures.audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let fixtures := (← getEnv).constants.fold (fun acc n c =>
    if (`MitosGate.LandCloses.Fixture).isPrefixOf n && c.isTheorem then acc.push n else acc) #[]
  if fixtures.isEmpty then throwError "no fixture theorem found"
  for n in [``closedIsANamedOpenIssueHere, ``namedIsAReadReference,
      ``aReadLineHoldsNoLineEnding, ``anItemIsAKeywordASpaceAndAReference, ``aReferenceIsANumberOfThisRepository,
      ``aStopIsABlockOrALessThan, ``aTaintLastsToItsParagraphsEnd, ``nothingAfterAStop,
      ``nothingInAnOpenFence, ``atMostTenEachOnce, ``closingAgainClosesNothing] ++
      fixtures.toList do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} depends on the axiom {a}"

end MitosGate.LandCloses
