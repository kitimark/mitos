module

public import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The Watch audit, `MitosGate.WatchAudit`: on `MitosGate.Watch` as `mitos-gate` builds it, it finds
a theorem for each of the Watch statements and no other statement, and on a Lean file that imports
`MitosGate.Watch` with one violation planted it fails with that violation alone: a statement with no
theorem or with arguments, under another name for `Prop` or as an inductive predicate, an opaque
statement, `sorry` or an axiom under a theorem, and code that may run other than its definition
(`implemented_by`, `extern`, `unsafe`, `partial`, a hand-written `_unsafe_rec`, a `csimp` swap, an
`init` function, a `ctorIdx` that Lean did not make). `gate/MitosGate/Watch.lean` runs the audit
when it is built, so a copy of it with an axiom planted does not build.

Each case elaborates a scratch file with the toolchain's `lean`, in a child process, with the
`LEAN_PATH` that `lake test` gives the driver, which reaches the gate's compiled modules.
-/

namespace MitosGateTest.Suite.WatchAudit

open System (FilePath)

/-- How long one elaboration may take. -/
def leanTimeoutMs : Nat := 600000

/-- Elaborate `file` with `lean` in `root`, as `lake env lean` did. -/
def elaborate (root file : FilePath) : IO IO.Process.Output :=
  Workspace.runProc "lean" #[file.toString] (some root) (timeoutMs := some leanTimeoutMs)

/-- The audit probe: `MitosGate.Watch` and `MitosGate.Watch.Gh`, then `planted`, then a print of
every statement the audit finds. -/
def probe (planted : String) : String :=
  "import MitosGate.Watch\nimport MitosGate.Watch.Gh\n\n" ++ planted ++
    "\n\n#eval show Lean.CoreM Unit from do\n  for n in ← MitosGate.WatchAudit.auditedStatements do IO.println n\n"

/-- The rest of `s` after the first occurrence of `p`. -/
def dropThrough (p : List Char) : List Char → Option (List Char)
  | [] => if p.isEmpty then some [] else none
  | c :: cs => if p.isPrefixOf (c :: cs) then some ((c :: cs).drop p.length) else dropThrough p cs

/-- `line` matches the extended regular expression `: error: p₀.*p₁…`, with a `$` when `stop`, as
`grep -E` read it: the parts hold no other regular expression syntax. -/
def errorMatches (parts : List String) (stop : Bool) (line : String) : Bool :=
  match ((": error: " ++ parts.headD "") :: parts.drop 1) with
  | [] => true
  | first :: more =>
    match dropThrough first.toList line.toList with
    | none => false
    | some rest =>
      let inOrder (qs : List String) (r : List Char) : Bool :=
        (qs.foldlM (fun r q => dropThrough q.toList r) r).isSome
      if !stop then inOrder more rest
      else match more.getLast? with
        | none => rest.isEmpty
        | some last =>
          rest.length ≥ last.length && last.toList.isSuffixOf rest &&
            inOrder more.dropLast (rest.take (rest.length - last.length))

/-- The output fails, with exactly one `: error: ` line, and that line matches the pattern. -/
def failsWithOne (out : IO.Process.Output) (parts : List String) (stop : Bool) : Bool :=
  let errors := (out.stdout.splitOn "\n").filter (fun l => (l.splitOn ": error: ").length > 1)
  out.exitCode != 0 && errors.length == 1 && errors.any (errorMatches parts stop)

/-- The statements of `MitosGate.Watch`, which the audit must find, each with its theorem. -/
def statements : List String :=
  [ "ABusyLeaseNeverPolls", "ACatchAllHearsEveryKindButPeers", "AChangeIsAboutItsOwnKind",
    "AChangedTopicIsTold", "AFailedLookMovesNothing", "AFailingGitHubIsTold",
    "AFailingHeadReadIsTold", "AFreshConsumerHearsFinishedChecks", "AHeadLineFailsOnANewFailure",
    "AHealthyWaitNeverEndsBlind", "ANewCloseIsToldUnlessItsWriterRecordedIt",
    "ANewFactIsAfterEveryOlderMark", "ANewFeedAsksForADay", "ANonQuietPostIsTold",
    "AReReadAddsNoPostOrClose", "AReReadMovesOnlyHealth", "ARecordIsSpentTwoPollsLater",
    "ARecordOfAnotherGenerationIsDead", "ARefusedItemIsTold", "ARereadFactKeepsItsPoll",
    "ARunOnThePageIsFound", "ASubscriberHearsOnlyItsTopics", "ASuspectedHeadGetsTheSecondLook",
    "AckNeedsTheNumber", "AckOnlyTakesTheOffer", "AddKeepsEachKeyOnce", "AddKeepsPollsBelow",
    "AddKeepsTheWindow", "AfterIsOnlyNewer", "AnAckedOfferHasNothingNew", "AnAppPostIsNeverWords",
    "AnOwnedEndIsNeverCut", "AnUnpolledDayIsAGap", "AnUntakenOfferIsReplayed",
    "BlindOnlyWithoutAFreshRead", "ChecksAreCutLast", "CoalescingNeverPassesOneWindow",
    "CopiedTrailerNeverSpins", "CursorNeverGoesBack", "CursorNeverPassesGitHubNow",
    "DiffNamesEveryChange", "DiffNamesOnlyChanges", "DiffOnePerKey", "DiffSeesOnlyLookups",
    "DiffSelf", "EchoAddsOnlyWhatWasWritten", "EchoDropsOnlyWhatWasWritten", "EndsWithinOneBudget",
    "EveryFactWakes", "EveryLineIsOneLine", "EveryNotableChangeIsTold", "EveryNoteIsReported",
    "ExcerptIsOneLine", "FailedPollKeepsTheView", "FailuresCount", "FinishedCheckWakes",
    "GapIsNeverSilent", "HeadsAreOpenOwnedPulls", "HeadsComeFromOpenPulls",
    "IgnoredTrailerReplaysOnce", "IsoReadsBack", "KindNamesReadBack", "MissesCountFailedReads",
    "NamesOfIgnoresOrderAndRepeats", "NeverEarlyEmpty", "NoLiveWriteNoEcho", "NoNewsStaysQuiet",
    "NoPollPastTheBudget", "NoRunFoundNeedsASuccessfulLook", "NoRunNeedsTheSecondLook",
    "NotesAreNeverCut", "NotesAreNotes", "OfIsWF", "OfferMarksTheReportedState", "OneItemPerClose",
    "OnlyAMergeExplainsAMerge", "OnlyChecksAlarmsAndOutsideRide", "OnlyPendingIsQuiet",
    "OnlyPossibleOwnerWordsSkipTheWindow", "OnlyRestReads", "OnlyTheOwnersPostsAreKept",
    "OnlyTypedWordsAreCalledTheOwners", "OutsideIsCutFirst", "OutsidePullsAreNeverRead",
    "OwnerWordsAreNotHeld", "OwnerWordsNameTheirId", "OwnerWordsWakeWhoeverHearsWords",
    "PollCallsBounded", "PollsCountSuccesses", "PrevReachesOnlyUnreadHeadsAndStarts",
    "PullsAreTheOpenPullsRead", "QueuedIsMeasuredOnGitHubsClock", "QuietCatchAllHidOnlyPeers",
    "QuietEndAcksNothingUnshown", "QuietIgnoresTheText", "QuietNeedsARecord",
    "QuietOnlyAfterAFreshRead", "RabbitAlarmNeedsTheOwnerAssigned", "ReadHeadShowsItsChecks",
    "ResetIsNeverSilent", "ReviewRoutesAreNeverTyped", "SegmentsAreSafe", "SetKeepsWF",
    "SkipsWindowIsTheWordsKind", "StaleNeedsAnUnfinishedRunOffEveryHead", "StartHasInv",
    "StepKeepsInv", "StepKeepsTheGeneration", "TheCatchAllHearsEverything", "TheCutCountsEveryLine",
    "TheFeedIgnoresTheLocalClock", "TheFirstPollIsAlwaysTried", "TheLastLineIsTheNextCommand",
    "TheLensOnlyDropsOrHolds", "TheOfferIgnoresTheSubscription", "TheSameFactsTwiceAddNothing",
    "TheSpeakerDecidesThePostKind", "TheTrailerFlagsReadBack", "TypedIsAlwaysWords",
    "TypedOnlyFromAnIssueCommentWithNoApp", "TypedWordsAreListedUntilAnswered",
    "TypedWordsAreNeverQuiet", "TypedWordsAreTold", "UnreadHeadKeepsItsFacts",
    "UntoldIsHeardUnlessRecorded", "WakeIsDelivered", "WhatIsToldPassesTheLens", "WordsAreNeverCut" ]

/-- One planted violation: the check's name, the Lean text planted, and the pattern of the one
error line, with or without its `$`. -/
structure Planted where
  name : String
  parts : List String
  stop : Bool := true
  code : String

def noTheorem : List String := ["the statement MitosGate.Watch.Planted has no theorem"]
def takesArgs : List String := ["MitosGate.Watch.Planted is a definition into Prop that takes arguments: "]
def mayRun (who what : String) : List String := [s!"{who} may run other code than its definition: [{what}]"]

def planted : List Planted :=
  [ { name := "the audit refuses a statement with no theorem", parts := noTheorem
      code := "def MitosGate.Watch.Planted : Prop := True" },
    { name := "the audit refuses a statement written in a variable section", parts := takesArgs, stop := false
      code := "namespace MitosGate.Watch
section
variable (n : Nat)
def Planted : Prop := n = n
theorem planted : Planted n := rfl
end
end MitosGate.Watch" },
    { name := "the audit refuses a statement whose type is another name for Prop", parts := noTheorem
      code := "abbrev Claim := Prop
def MitosGate.Watch.Planted : Claim := True" },
    { name := "the audit refuses a predicate whose type is another name for Prop", parts := takesArgs
      stop := false
      code := "abbrev Claim := Prop
def MitosGate.Watch.Planted (n : Nat) : Claim := n = n" },
    { name := "the audit refuses a predicate whose type is another name for a function into Prop"
      parts := takesArgs, stop := false
      code := "abbrev Claims := Nat → Prop
def MitosGate.Watch.Planted : Claims := fun n => n = n" },
    { name := "the audit refuses an inductive predicate", parts := takesArgs, stop := false
      code := "inductive MitosGate.Watch.Planted : Nat → Prop
  | zero : Planted 0" },
    { name := "the audit refuses an opaque statement", parts := noTheorem
      code := "opaque MitosGate.Watch.Planted : Prop" },
    { name := "the audit refuses a private theorem with sorry"
      parts := ["_private.", ".MitosGate.Watch.planted depends on the axiom sorryAx"]
      code := "namespace MitosGate.Watch
private theorem planted : True := sorry
end MitosGate.Watch" },
    { name := "the audit refuses an axiom"
      parts := ["MitosGate.Watch.planted depends on the axiom MitosGate.Watch.planted"]
      code := "axiom MitosGate.Watch.planted : False" },
    { name := "the audit refuses an implemented_by"
      parts := mayRun "MitosGate.Watch.planted" "implemented_by MitosGate.Watch.plantedImpl"
      code := "def MitosGate.Watch.plantedImpl (_ : Nat) : Nat := 0
@[implemented_by MitosGate.Watch.plantedImpl] def MitosGate.Watch.planted (n : Nat) : Nat := n" },
    { name := "the audit refuses an implemented_by on a helper that a Watch definition calls"
      parts := mayRun "plantedHelper" "implemented_by plantedImpl"
      code := "def plantedImpl (_ : Nat) : Nat := 0
@[implemented_by plantedImpl] def plantedHelper (n : Nat) : Nat := n
def MitosGate.Watch.planted (n : Nat) : Nat := plantedHelper n" },
    { name := "the audit refuses an extern", parts := mayRun "MitosGate.Watch.planted" "extern"
      code := "@[extern \"mitos_planted\"] def MitosGate.Watch.planted (n : Nat) : Nat := n" },
    { name := "the audit refuses an unsafe definition", parts := mayRun "MitosGate.Watch.planted" "unsafe"
      code := "unsafe def MitosGate.Watch.planted (n : Nat) : Nat := n" },
    { name := "the audit refuses a partial definition"
      parts := mayRun "MitosGate.Watch.planted._unsafe_rec" "the body of a partial definition"
      code := "partial def MitosGate.Watch.planted (n : Nat) : Nat := MitosGate.Watch.planted n" },
    { name := "the audit refuses a compiled body written by hand"
      parts := mayRun "MitosGate.Watch.planted._unsafe_rec" "a compiled body written by hand"
      code := "def MitosGate.Watch.planted._unsafe_rec (_ : Nat) : Nat := 0
def MitosGate.Watch.planted (n : Nat) : Nat := n" },
    { name := "the audit reads the code that a csimp swaps in", parts := mayRun "plantedFast" "implemented_by plantedImpl"
      code := "def plantedImpl (_ : Nat) : Nat := 0
@[implemented_by plantedImpl] def plantedFast (n : Nat) : Nat := n
def MitosGate.Watch.planted (n : Nat) : Nat := n
@[csimp] theorem plantedSwap : @MitosGate.Watch.planted = @plantedFast := rfl" },
    { name := "the audit refuses a swap that rests on sorry, with or without csimp"
      parts := ["plantedSwap can swap compiled code and depends on the axiom sorryAx"]
      code := "theorem plantedSwap : @Nat.succ = @Nat.pred := sorry" },
    { name := "the audit refuses an init function", parts := mayRun "MitosGate.Watch.planted" "init"
      code := "def MitosGate.Watch.plantedInit : IO Nat := pure 1
@[init MitosGate.Watch.plantedInit] def MitosGate.Watch.planted : Nat := 0" },
    { name := "the audit refuses an implemented_by on a ctorIdx that Lean did not make"
      parts := mayRun "PlantedT.ctorIdx" "implemented_by PlantedT.ctorIdx._impl"
      code := "set_option genCtorIdx false in
inductive PlantedT | a | b
unsafe def PlantedT.ctorIdx._impl (x : PlantedT) : Nat := getObjTagNat x
@[implemented_by PlantedT.ctorIdx._impl] def PlantedT.ctorIdx : PlantedT → Nat | .a => 0 | .b => 1
def MitosGate.Watch.planted (x : PlantedT) : Nat := x.ctorIdx" },
    { name := "the audit refuses a ctorIdx._impl that Lean did not make"
      parts := mayRun "MitosGate.Watch.Planted.ctorIdx._impl" "unsafe"
      code := "set_option genCtorIdx false in
inductive MitosGate.Watch.Planted | a | b
unsafe def MitosGate.Watch.Planted.ctorIdx._impl (x : MitosGate.Watch.Planted) : Nat := getObjTagNat x" } ]

/-- `Watch.lean` with an axiom planted before its first line after the first that is not an
import, as the script's `awk` program placed it. -/
def withAxiom (watch : String) : String := Id.run do
  let lines := match (watch.splitOn "\n").reverse with
    | "" :: rest => rest.reverse
    | l => l.reverse
  let mut out := ""
  let mut done := false
  let mut n := 0
  for line in lines do
    n := n + 1
    if !done && n > 1 && !line.startsWith "import " then
      out := out ++ "axiom MitosGate.Watch.planted : False\n"
      done := true
    out := out ++ line ++ "\n"
  return out

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let olean := root / ".lake" / "build" / "lib" / "lean" / "MitosGate" / "Watch.olean"
  expect "Watch.olean is in the build of mitos-gate" (← olean.pathExists) olean.toString
  IO.FS.withTempDir fun tmp => do
    let file := tmp / "Audit.lean"
    IO.FS.writeFile file (probe "")
    let out ← elaborate root file
    let want := String.join (statements.map (s!"MitosGate.Watch.{·}\n"))
    expect s!"the audit finds a theorem for each of the {statements.length} statements, and no other statement"
      (out.exitCode == 0 && out.stdout == want) s!"exit {out.exitCode}: {out.stdout}{out.stderr}"
    for p in planted do
      IO.FS.writeFile file (probe p.code)
      let out ← elaborate root file
      expect p.name (failsWithOne out p.parts p.stop) s!"exit {out.exitCode}: {out.stdout}{out.stderr}"
    let copy := tmp / "WatchCopy.lean"
    IO.FS.writeFile copy (withAxiom (← IO.FS.readFile (root / "gate" / "MitosGate" / "Watch.lean")))
    let out ← elaborate root copy
    expect "Watch.lean runs the audit when it is built: a copy with an axiom planted does not build"
      (failsWithOne out ["MitosGate.Watch.planted depends on the axiom MitosGate.Watch.planted"] true)
      s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WatchAudit
