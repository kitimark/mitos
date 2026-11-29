import MitosGate.Base.Text

namespace MitosGate.LandCloses

open Base.Text (split lines hasSub parseNat sep_not_mem_split)

def keywords : List (List Char) :=
  ["close", "closes", "closed", "fix", "fixes", "fixed", "resolve", "resolves", "resolved"].map
    String.toList

def maxNamed : Nat := 10

def isSpace (c : Char) : Bool := c == ' ' || c == '\t'

def lower (cs : List Char) : List Char := cs.map Char.toLower

def trimEnd (cs : List Char) : List Char := (cs.reverse.dropWhile isSpace).reverse

def hidesRestOfLine (c : Char) : Bool := "`[$~<\\&".toList.contains c

def mayFollowTheNumber : List Char → Bool
  | [] => true
  | c :: rest => isSpace c || (".,;:!?".toList.contains c && rest.head?.all isSpace)

def number : List Char → Option Nat
  | [] => none
  | c :: cs => if c != '0' && cs.length < 7 then parseNat (c :: cs) else none

def numberAt (cs : List Char) : Option Nat :=
  if mayFollowTheNumber (cs.dropWhile Char.isDigit) then number (cs.takeWhile Char.isDigit)
  else none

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
    if hidesRestOfLine c then []
    else (if prev then (itemAt (c :: cs)).toList else []) ++ scan (isSpace c) cs

def afterMarker (l : List Char) : List Char :=
  match l with
  | '-' :: ' ' :: r | '*' :: ' ' :: r | '+' :: ' ' :: r => r
  | _ =>
    let ds := l.takeWhile Char.isDigit
    match l.dropWhile Char.isDigit with
    | c :: ' ' :: r => if (c == '.' || c == ')') && 1 ≤ ds.length && ds.length ≤ 9 then r else l
    | _ => l

def startsWithALetter (text : List Char) : Bool := text.head?.any Char.isAlpha

def refs (l : List Char) : List Target :=
  let x := afterMarker l
  if startsWithALetter x then scan true x else []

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

def lessThanMayBeHtml (l : List Char) : Bool :=
  l.contains '$' || l.contains '|' || autolinks l || rawHtml l

def mayCarryASpanBelow (l : List Char) : Bool :=
  l.contains '$' || (l.contains '`' && autolinks l) || leavesOpen l || (codeScan l).2

def blocks (l : List Char) : Bool :=
  hasSub "```".toList l || hasSub "~~~".toList l || hasSub "$$".toList l

def endsReading (tainted : Bool) (l : List Char) : Bool :=
  (blocks l || (l.contains '<' && (tainted || lessThanMayBeHtml l))) && !comment l

def taintedAfter (tainted : Bool) (l : List Char) : Bool :=
  (tainted || mayCarryASpanBelow l) && !resets l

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
    | none => if endsReading t l then none else some (.text (taintedAfter t l))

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

def bodyLines (body : List Char) : List (List Char) :=
  ((lines body).map dropCR).takeWhile fun l => !l.contains '\r'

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

def ClosedIsANamedOpenIssueHere : Prop :=
  ∀ repo body reads n, n ∈ closes repo body reads →
    n ∈ named repo body ∧ ∃ i, reads n = some i ∧ i.number = n ∧
      i.repositoryUrl = apiRepos ++ repo ∧ i.pull = false ∧ i.state = openState

def NamedIsAReadReference : Prop :=
  ∀ repo body n, n ∈ named repo body →
    ∃ pre l post, bodyLines body = pre ++ l :: post ∧
      modeAfter (.text false) pre = some (.text false) ∧ startsWithALetter (afterMarker l) ∧
      ∃ u v t, afterMarker l = u ++ v ∧ u.all (!hidesRestOfLine ·) ∧ u.getLast?.all isSpace ∧
        itemAt v = some t ∧ t.ours repo = some n

def AReadLineHoldsNoLineEnding : Prop :=
  ∀ body l, l ∈ bodyLines body → '\n' ∉ l ∧ '\r' ∉ l

def AnItemIsAKeywordASpaceAndAReference : Prop :=
  ∀ v t, itemAt v = some t → ∃ w r, v = w ++ ' ' :: r ∧ lower w ∈ keywords ∧ refAt r = some t

def AReferenceIsANumberOfThisRepository : Prop :=
  ∀ repo r t n, refAt r = some t → t.ours repo = some n →
    ∃ name ds rest, r = name ++ '#' :: ds ++ rest ∧ (name = [] ∨ lower name = lower repo) ∧
      number ds = some n ∧ mayFollowTheNumber rest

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
    ∃ u v, cs = u ++ v ∧ u.all (!hidesRestOfLine ·) ∧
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

theorem aReadLineHoldsNoLineEnding : AReadLineHoldsNoLineEnding := by
  intro body l h
  have hr := List.all_eq_true.mp List.all_takeWhile l h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((List.takeWhile_prefix _).subset h)
  refine ⟨fun hn => sep_not_mem_split '\n' body x hx ?_, by simpa using hr⟩
  unfold dropCR at hn
  split at hn
  · exact List.dropLast_subset _ hn
  · exact hn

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
    ∃ ds rest, cs = ds ++ rest ∧ number ds = some n ∧ mayFollowTheNumber rest := by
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
      simp only [endsReading, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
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
    · simp only [Option.some.injEq, Mode.text.injEq, taintedAfter, Bool.true_or, Bool.true_and,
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
    bodyLines (a ++ '\n' :: b) = bodyLines a ++ bodyLines b ∨
      bodyLines (a ++ '\n' :: b) = bodyLines a := by
  have hs : (lines (a ++ '\n' :: b)).map dropCR = (lines a).map dropCR ++ (lines b).map dropCR := by
    simp [lines, split, split_go_append]
  simp only [bodyLines, hs, List.takeWhile_append]
  split
  · next h => exact .inl (by rw [(List.takeWhile_prefix _).eq_of_length h])
  · exact .inr rfl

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
  rcases bodyLines_append a b with hl | hl
  · simp only [named, mentioned, hl, counted_append, h, List.append_nil]
    rfl
  · simp only [named, mentioned, hl]
    rfl

theorem nothingInAnOpenFence : NothingInAnOpenFence := by
  intro repo a b c k h hb
  rcases bodyLines_append a b with hl | hl
  · simp only [named, mentioned, hl, counted_append, h, counted_fence hb, List.append_nil]
    rfl
  · simp only [named, mentioned, hl]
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

end MitosGate.LandCloses
