import Lean.CoreM
import Lean.Util.CollectAxioms
import MitosGate.Base.Text

/-!
# The issues a land merge closes

When `land`'s app merges a pull request, GitHub closes none of the issues that its body closes
(#509), so `report` closes them, and `closes` decides which. It names only issues that GitHub's
rule closes on a merge by hand, and it may leave out some that the rule closes:

- A reference is a keyword, one of GitHub's nine in any ASCII case, at the start of a line's text
  or after a space or tab; one space; `#<n>` or `<owner>/<name>#<n>`; then the line's end, a space
  or tab, or one of `.,;:!?` before the end, a space or a tab. `<n>` has 1 to 7 digits and no
  leading zero.
- It names this repository's `<n>` when it is `#<n>`, or when its `<owner>/<name>` is this
  repository's in ASCII case.
- A line's text follows a list marker (`-`, `*`, `+`, or 1 to 9 digits and `.` or `)`, then one
  space), or is the whole line. It is read only when it starts with an ASCII letter, so never in
  indented code, a quote, a heading or a table, and only before its first `` ` ``, `[`, `$`, `~`,
  `<`, `\` or `&`.
- A fence starts at a line that begins with three or more backticks or tildes, and a backtick
  fence's line holds no other backtick. Its lines are not read up to the line that closes it: up
  to three spaces, at least as many of the same character, then only spaces or tabs.
- Outside a fence, reading stops for good at a line that holds three backticks, three tildes,
  `$$`, or a `<` that may be raw HTML, unless the line is one whole HTML comment. A `<` may be raw
  HTML unless it lies in a code span that its line opens and closes, the line's paragraph is not
  tainted, and the line holds no `$`, `|`, `://` or `www.`.
- A paragraph is tainted from a line that could carry a span into the lines below it: one that
  leaves a code span open, holds `[` or `~` outside code, holds `$`, or holds a backtick and `://`
  or `www.`. Its later lines are not read. A paragraph ends at a blank line, at a line that is one
  whole HTML comment, and at a fence.
- More than ten numbers name none.
- A named number is closed only when its read is an open issue of this repository.
-/

namespace MitosGate.LandCloses

open Base.Text (split lines hasSub parseNat)

def keywords : List (List Char) :=
  ["close", "closes", "closed", "fix", "fixes", "fixed", "resolve", "resolves", "resolved"].map
    String.toList

def maxNamed : Nat := 10

def isSpace (c : Char) : Bool := c == ' ' || c == '\t'

def lower (cs : List Char) : List Char := cs.map Char.toLower

def trimEnd (cs : List Char) : List Char := (cs.reverse.dropWhile isSpace).reverse

def special (c : Char) : Bool := "`[$~<\\&".toList.contains c

def ends : List Char → Bool
  | [] => true
  | c :: rest => isSpace c || (".,;:!?".toList.contains c && rest.head?.all isSpace)

def number : List Char → Option Nat
  | [] => none
  | c :: cs => if c != '0' && cs.length < 7 then parseNat (c :: cs) else none

def numberAt (cs : List Char) : Option Nat :=
  if ends (cs.dropWhile Char.isDigit) then number (cs.takeWhile Char.isDigit) else none

def nameChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == '.'

def nameOrSlash (c : Char) : Bool := nameChar c || c == '/'

def repoName (name : List Char) : Bool :=
  match split '/' name with
  | [o, r] => !o.isEmpty && !r.isEmpty && o.all nameChar && r.all nameChar
  | _ => false

inductive Target
  | here (n : Nat)
  | full (name : List Char) (n : Nat)
  deriving DecidableEq

def refAt : List Char → Option Target
  | '#' :: ds => (numberAt ds).map .here
  | cs =>
    match cs.dropWhile nameOrSlash with
    | '#' :: ds =>
      if repoName (cs.takeWhile nameOrSlash) then (numberAt ds).map (.full (cs.takeWhile nameOrSlash))
      else none
    | _ => none

def itemAt (cs : List Char) : Option Target :=
  match cs.dropWhile Char.isAlpha with
  | ' ' :: r => if keywords.contains (lower (cs.takeWhile Char.isAlpha)) then refAt r else none
  | _ => none

def scan : Bool → List Char → List Target
  | _, [] => []
  | prev, c :: cs =>
    if special c then [] else (if prev then (itemAt (c :: cs)).toList else []) ++ scan (isSpace c) cs

def afterMarker (l : List Char) : List Char :=
  match l with
  | '-' :: ' ' :: r | '*' :: ' ' :: r | '+' :: ' ' :: r => r
  | _ =>
    let ds := l.takeWhile Char.isDigit
    match l.dropWhile Char.isDigit with
    | c :: ' ' :: r => if (c == '.' || c == ')') && 1 ≤ ds.length && ds.length ≤ 9 then r else l
    | _ => l

def refs (l : List Char) : List Target :=
  let x := afterMarker l
  if x.head?.any Char.isAlpha then scan true x else []

def blank (cs : List Char) : Bool := cs.all isSpace

def comment (cs : List Char) : Bool :=
  let t := trimEnd cs
  "<!--".toList.isPrefixOf t && "-->".toList.isSuffixOf t && 7 ≤ t.length &&
    !((t.drop 4).take (t.length - 7)).any fun c => c == '<' || c == '>'

def resets (cs : List Char) : Bool := blank cs || comment cs

inductive Code
  | out
  | escaped
  | opener (k : Nat)
  | span (k r : Nat) (lt : Bool)
  | html

def outside (loose : Bool) (c : Char) : Code × Bool :=
  if c == '\\' then (.escaped, loose)
  else if c == '<' then (.html, loose)
  else if c == '`' then (.opener 1, loose)
  else (.out, loose || c == '[' || c == '~')

def codeStep : Code × Bool → Char → Code × Bool
  | (.out, s), c => outside s c
  | (.escaped, s), _ => (.out, s)
  | (.opener k, s), c => if c == '`' then (.opener (k + 1), s) else (.span k 0 (c == '<'), s)
  | (.span k r lt, s), c =>
    if c == '`' then (.span k (r + 1) lt, s)
    else if r == k then outside s c
    else (.span k 0 (lt || c == '<'), s)
  | (.html, s), _ => (.html, s)

def codeScan (l : List Char) : Code × Bool := l.foldl codeStep (.out, false)

def rawHtml (l : List Char) : Bool :=
  match (codeScan l).1 with
  | .html => true
  | .span k r lt => r != k && lt
  | _ => false

def leavesOpen (l : List Char) : Bool :=
  match (codeScan l).1 with
  | .opener _ => true
  | .span k r _ => r != k
  | _ => false

def autolinks (l : List Char) : Bool := hasSub "://".toList l || hasSub "www.".toList (lower l)

def mayBeHtml (l : List Char) : Bool :=
  l.contains '$' || l.contains '|' || autolinks l || rawHtml l

def taints (l : List Char) : Bool :=
  l.contains '$' || (l.contains '`' && autolinks l) || leavesOpen l || (codeScan l).2

def blocks (l : List Char) : Bool :=
  hasSub "```".toList l || hasSub "~~~".toList l || hasSub "$$".toList l

def stops (tainted : Bool) (l : List Char) : Bool :=
  (blocks l || (l.contains '<' && (tainted || mayBeHtml l))) && !comment l

def step (tainted : Bool) (l : List Char) : Bool := (tainted || taints l) && !resets l

def runOf (c : Char) (l : List Char) : Nat := (l.takeWhile (· == c)).length

def opensFence (l : List Char) : Option (Char × Nat) :=
  match l with
  | '`' :: _ =>
    if 3 ≤ runOf '`' l && !(l.drop (runOf '`' l)).contains '`' then some ('`', runOf '`' l)
    else none
  | '~' :: _ => if 3 ≤ runOf '~' l then some ('~', runOf '~' l) else none
  | _ => none

def closesFence (c : Char) (k : Nat) (l : List Char) : Bool :=
  let r := l.dropWhile (· == ' ')
  l.length - r.length ≤ 3 && k ≤ runOf c r && (r.dropWhile (· == c)).all isSpace

inductive Mode
  | text (tainted : Bool)
  | fence (c : Char) (k : Nat)
  deriving DecidableEq

def advance : Mode → List Char → Option Mode
  | .fence c k, l => some (if closesFence c k l then .text false else .fence c k)
  | .text t, l =>
    match opensFence l with
    | some (c, k) => some (.fence c k)
    | none => if stops t l then none else some (.text (step t l))

def modeAfter : Mode → List (List Char) → Option Mode
  | m, [] => some m
  | m, l :: ls =>
    match advance m l with
    | some m' => modeAfter m' ls
    | none => none

def counted : Mode → List (List Char) → List (List Char)
  | _, [] => []
  | m, l :: ls =>
    (if m = .text false then [l] else []) ++
      match advance m l with
      | some m' => counted m' ls
      | none => []

def dropCR (cs : List Char) : List Char := if cs.getLast? = some '\r' then cs.dropLast else cs

def bodyLines (body : List Char) : List (List Char) := (lines body).map dropCR

def Target.ours (repo : List Char) : Target → Option Nat
  | .here n => some n
  | .full name n => if lower name = lower repo then some n else none

def mentioned (repo body : List Char) : List Nat :=
  ((counted (.text false) (bodyLines body)).flatMap refs).filterMap (Target.ours repo)

def named (repo body : List Char) : List Nat :=
  let ns := (mentioned repo body).eraseDups
  if ns.length ≤ maxNamed then ns else []

structure Issue where
  number : Nat
  repositoryUrl : List Char
  pull : Bool
  state : List Char
  deriving DecidableEq

def apiRepos : List Char := "https://api.github.com/repos/".toList

def openState : List Char := "open".toList

def Issue.closable (repo : List Char) (n : Nat) (i : Issue) : Bool :=
  i.number == n && i.repositoryUrl == apiRepos ++ repo && !i.pull && i.state == openState

def closes (repo body : List Char) (reads : Nat → Option Issue) : List Nat :=
  (named repo body).filter fun n => (reads n).any (·.closable repo n)

/-! ## Statements -/

def ClosedIsANamedOpenIssueHere : Prop :=
  ∀ repo body reads n, n ∈ closes repo body reads →
    n ∈ named repo body ∧ ∃ i, reads n = some i ∧ i.number = n ∧
      i.repositoryUrl = apiRepos ++ repo ∧ i.pull = false ∧ i.state = openState

def NamedIsAReadReference : Prop :=
  ∀ repo body n, n ∈ named repo body →
    ∃ pre l post, bodyLines body = pre ++ l :: post ∧
      modeAfter (.text false) pre = some (.text false) ∧ (afterMarker l).head?.any Char.isAlpha ∧
      ∃ u v t, afterMarker l = u ++ v ∧ u.all (!special ·) ∧ u.getLast?.all isSpace ∧
        itemAt v = some t ∧ t.ours repo = some n

def AnItemIsAKeywordASpaceAndAReference : Prop :=
  ∀ v t, itemAt v = some t → ∃ w r, v = w ++ ' ' :: r ∧ lower w ∈ keywords ∧ refAt r = some t

def AReferenceIsANumberOfThisRepository : Prop :=
  ∀ repo r t n, refAt r = some t → t.ours repo = some n →
    ∃ name ds rest, r = name ++ '#' :: ds ++ rest ∧ (name = [] ∨ lower name = lower repo) ∧
      number ds = some n ∧ ends rest

def AStopIsABlockOrALessThan : Prop :=
  ∀ t l, advance (.text t) l = none →
    (blocks l = true ∨ l.contains '<' = true) ∧ comment l = false

def ATaintLastsToItsParagraphsEnd : Prop :=
  ∀ l, advance (.text true) l = some (.text false) → resets l = true

def NothingAfterAStop : Prop :=
  ∀ repo a b, modeAfter (.text false) (bodyLines a) = none →
    named repo (a ++ '\n' :: b) = named repo a

def NothingInAnOpenFence : Prop :=
  ∀ repo a b c k, modeAfter (.text false) (bodyLines a) = some (.fence c k) →
    (∀ l ∈ bodyLines b, closesFence c k l = false) → named repo (a ++ '\n' :: b) = named repo a

def AtMostTenEachOnce : Prop :=
  ∀ repo body reads,
    (closes repo body reads).length ≤ maxNamed ∧ (closes repo body reads).Nodup

def ClosingAgainClosesNothing : Prop :=
  ∀ repo body reads reads',
    (∀ n ∈ closes repo body reads, ∀ i, reads' n = some i → i.state ≠ openState) →
    (∀ n, n ∉ closes repo body reads → reads' n = reads n) →
    closes repo body reads' = []

/-! ## Proofs -/

theorem mem_named {repo body : List Char} {n : Nat} (h : n ∈ named repo body) :
    n ∈ mentioned repo body := by
  simp only [named] at h
  split at h
  · exact List.mem_eraseDups.mp h
  · simp at h

theorem closedIsANamedOpenIssueHere : ClosedIsANamedOpenIssueHere := by
  intro repo body reads n h
  simp only [closes, List.mem_filter] at h
  obtain ⟨hn, hc⟩ := h
  refine ⟨hn, ?_⟩
  cases hr : reads n with
  | none => simp [hr] at hc
  | some i =>
    simp only [hr, Option.any_some, Issue.closable, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    exact ⟨i, rfl, h1, h2, h3, h4⟩

theorem mem_counted {m : Mode} {ls : List (List Char)} {l : List Char} (h : l ∈ counted m ls) :
    ∃ pre post, ls = pre ++ l :: post ∧ modeAfter m pre = some (.text false) := by
  induction ls generalizing m with
  | nil => simp [counted] at h
  | cons x xs ih =>
    simp only [counted] at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · next hm =>
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨[], xs, by simp, by simp [modeAfter, hm]⟩
      · simp at h
    · split at h
      · next m' hm' =>
        obtain ⟨pre, post, hs, hp⟩ := ih h
        exact ⟨x :: pre, post, by simp [hs], by simp [modeAfter, hm', hp]⟩
      · simp at h

theorem mem_scan {prev : Bool} {cs : List Char} {t : Target} (h : t ∈ scan prev cs) :
    ∃ u v, cs = u ++ v ∧ u.all (!special ·) ∧
      ((u = [] ∧ prev = true) ∨ (u ≠ [] ∧ u.getLast?.all isSpace)) ∧ itemAt v = some t := by
  induction cs generalizing prev with
  | nil => simp [scan] at h
  | cons c cs ih =>
    simp only [scan] at h
    split at h
    · simp at h
    · rename_i hc
      rcases List.mem_append.mp h with h | h
      · cases prev with
        | false => simp at h
        | true =>
          simp only [↓reduceIte, Option.mem_toList] at h
          exact ⟨[], c :: cs, rfl, rfl, .inl ⟨rfl, rfl⟩, h⟩
      · obtain ⟨u, v, hs, hu, hl, hi⟩ := ih h
        refine ⟨c :: u, v, by simp [hs], by simp [hu, hc], .inr ⟨by simp, ?_⟩, hi⟩
        cases u with
        | nil =>
          rcases hl with ⟨_, hp⟩ | ⟨hne, _⟩
          · simpa using hp
          · exact absurd rfl hne
        | cons y ys =>
          rcases hl with ⟨h0, _⟩ | ⟨_, hl⟩
          · simp at h0
          · simpa using hl

theorem namedIsAReadReference : NamedIsAReadReference := by
  intro repo body n h
  have hm := mem_named h
  simp only [mentioned, List.mem_filterMap, List.mem_flatMap] at hm
  obtain ⟨t, ⟨l, hl, ht⟩, ho⟩ := hm
  obtain ⟨pre, post, hs, hpre⟩ := mem_counted hl
  simp only [refs] at ht
  split at ht
  · rename_i ha
    obtain ⟨u, v, hl', hu, hsp, hi⟩ := mem_scan ht
    refine ⟨pre, l, post, hs, hpre, ha, u, v, t, hl', hu, ?_, hi, ho⟩
    rcases hsp with ⟨rfl, _⟩ | ⟨_, hsp⟩
    · rfl
    · exact hsp
  · simp at ht

theorem anItemIsAKeywordASpaceAndAReference : AnItemIsAKeywordASpaceAndAReference := by
  intro v t h
  simp only [itemAt] at h
  split at h
  · rename_i r hr
    split at h
    · rename_i hk
      refine ⟨v.takeWhile Char.isAlpha, r, ?_, by simpa using hk, h⟩
      rw [← hr, List.takeWhile_append_dropWhile]
    · simp at h
  · simp at h

theorem numberAt_shape {cs : List Char} {n : Nat} (h : numberAt cs = some n) :
    ∃ ds rest, cs = ds ++ rest ∧ number ds = some n ∧ ends rest := by
  simp only [numberAt] at h
  split at h
  · rename_i he
    exact ⟨_, _, List.takeWhile_append_dropWhile.symm, h, he⟩
  · simp at h

theorem aReferenceIsANumberOfThisRepository : AReferenceIsANumberOfThisRepository := by
  intro repo r t n h ho
  unfold refAt at h
  split at h
  · rename_i ds
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    simp only [Target.ours, Option.some.injEq] at ho
    subst ho
    obtain ⟨ds', rest, hds, hn, he⟩ := numberAt_shape hm
    exact ⟨[], ds', rest, by simp [hds], .inl rfl, hn, he⟩
  · split at h
    · rename_i ds hd
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨m, hm, rfl⟩ := h
        simp only [Target.ours] at ho
        split at ho
        · rename_i hl
          simp only [Option.some.injEq] at ho
          subst ho
          obtain ⟨ds', rest, hds, hn, he⟩ := numberAt_shape hm
          refine ⟨r.takeWhile nameOrSlash, ds', rest, ?_, .inr hl, hn, he⟩
          conv => lhs; rw [← List.takeWhile_append_dropWhile (p := nameOrSlash) (l := r)]
          rw [hd, hds]
          simp
        · simp at ho
      · simp at h
    · simp at h

theorem aStopIsABlockOrALessThan : AStopIsABlockOrALessThan := by
  intro t l h
  simp only [advance] at h
  split at h
  · simp at h
  · split at h
    · next hs =>
      simp only [stops, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
      obtain ⟨hb, hc⟩ := hs
      refine ⟨?_, hc⟩
      rcases hb with hb | ⟨hl, _⟩
      · exact .inl hb
      · exact .inr hl
    · simp at h

theorem aTaintLastsToItsParagraphsEnd : ATaintLastsToItsParagraphsEnd := by
  intro l h
  simp only [advance] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [Option.some.injEq, Mode.text.injEq, step, Bool.true_or, Bool.true_and,
        Bool.not_eq_false'] at h
      exact h

theorem split_go_append (sep : Char) (a b acc : List Char) :
    split.go sep (a ++ sep :: b) acc = split.go sep a acc ++ split.go sep b [] := by
  induction a generalizing acc with
  | nil => simp [split.go]
  | cons c a ih =>
    by_cases h : c = sep
    · simp [split.go, h, ih]
    · simp [split.go, h, ih]

theorem bodyLines_append (a b : List Char) :
    bodyLines (a ++ '\n' :: b) = bodyLines a ++ bodyLines b := by
  simp [bodyLines, lines, split, split_go_append]

theorem counted_append (m : Mode) (xs ys : List (List Char)) :
    counted m (xs ++ ys) = counted m xs ++
      match modeAfter m xs with
      | some m' => counted m' ys
      | none => [] := by
  induction xs generalizing m with
  | nil => simp [counted, modeAfter]
  | cons x xs ih =>
    simp only [List.cons_append, counted, modeAfter]
    cases advance m x with
    | none => simp
    | some m' => simp [ih, List.append_assoc]

theorem counted_fence {c : Char} {k : Nat} {ls : List (List Char)}
    (h : ∀ l ∈ ls, closesFence c k l = false) : counted (.fence c k) ls = [] := by
  induction ls with
  | nil => simp [counted]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih fun l hl => h l (by simp [hl])
    simp [counted, advance, hx, hxs]

theorem nothingAfterAStop : NothingAfterAStop := by
  intro repo a b h
  simp only [named, mentioned, bodyLines_append, counted_append, h, List.append_nil]
  rfl

theorem nothingInAnOpenFence : NothingInAnOpenFence := by
  intro repo a b c k h hb
  simp only [named, mentioned, bodyLines_append, counted_append, h, counted_fence hb,
    List.append_nil]
  rfl

theorem nodup_eraseDups : ∀ l : List Nat, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    have : (as.filter fun b => !b == a).length < (a :: as).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups _⟩
    simp
termination_by l => l.length

theorem atMostTenEachOnce : AtMostTenEachOnce := by
  intro repo body reads
  have hn : (named repo body).length ≤ maxNamed ∧ (named repo body).Nodup := by
    simp only [named]
    split
    · exact ⟨by assumption, nodup_eraseDups _⟩
    · simp
  exact ⟨Nat.le_trans (List.length_filter_le _ _) hn.1, hn.2.filter _⟩

theorem closingAgainClosesNothing : ClosingAgainClosesNothing := by
  intro repo body reads reads' hclosed hsame
  apply List.filter_eq_nil_iff.mpr
  intro n hn
  by_cases hc : n ∈ closes repo body reads
  · cases hr : reads' n with
    | none => simp
    | some i =>
      have := hclosed n hc i hr
      simp [Issue.closable, this]
  · rw [hsame n hc]
    simpa [closes, List.mem_filter, hn] using hc

/-! ## Fixtures -/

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
      namedIn "Closes #5a", namedIn "Closes #5_", namedIn "Closes #5/6", namedIn "Closes #5:\tx"] =
      [[5], [5], [], [], [], [], [], [5]] := by decide +kernel
theorem numbersOfOneToSevenDigits :
    [namedIn "Closes #0", namedIn "Closes #05", namedIn "Closes #9999999", namedIn "Closes #10000000",
      namedIn "Closes #"] = [[], [], [9999999], [], []] := by decide +kernel
theorem fullNamesOfThisRepositoryOnly :
    [namedIn "Closes kitimark/mitos#5", namedIn "Fixes KitiMark/Mitos#6",
      namedIn "Closes other/mitos#7", namedIn "Closes kitimark/mitos-x#8",
      namedIn "Closes kitimark#9", namedIn "Closes a/b/c#10"] = [[5], [6], [], [], [], []] := by
  decide +kernel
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
theorem crlfLines : namedIn "Closes #5\r\nFixes #6\r\n" = [5, 6] := by decide +kernel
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
#eval show CoreM Unit from do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let fixtures := (← getEnv).constants.fold (fun acc n c =>
    if (`MitosGate.LandCloses.Fixture).isPrefixOf n && c.isTheorem then acc.push n else acc) #[]
  if fixtures.isEmpty then throwError "no fixture theorem found"
  for n in [``closedIsANamedOpenIssueHere, ``namedIsAReadReference,
      ``anItemIsAKeywordASpaceAndAReference, ``aReferenceIsANumberOfThisRepository,
      ``aStopIsABlockOrALessThan, ``aTaintLastsToItsParagraphsEnd, ``nothingAfterAStop,
      ``nothingInAnOpenFence, ``atMostTenEachOnce, ``closingAgainClosesNothing] ++
      fixtures.toList do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} depends on the axiom {a}"

end MitosGate.LandCloses
