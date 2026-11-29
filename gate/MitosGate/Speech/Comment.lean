import MitosGate.Speech.Commit

namespace MitosGate.Speech

open Land (Sha Pr Teammate Word)

structure Comment where
  id : Nat
  login : String
  slug : Option String
  created : Stamp
  updated : Stamp
  body : String

def apps : List (String × String) := [("claude", "claude"), ("cursor", "grok")]

structure Ctx where
  owner : String
  pr : Pr
  known : List Sha
  requiresSpec : Bool
  apps : List (String × String) := Speech.apps

def delegates : List Teammate := [⟨"claude", "orchestrator"⟩]

inductive Why
  | notOwner | unknownApp | noRecord | malformed | notLand | wrongTask | wrongProvider
  | footer | protocolFence | markup | link | quoteContinuation | nested
  | hold | severalWords | badArgument | unknownCommit | ambiguousCommit | noHead
  deriving DecidableEq

inductive Read
  | land (about : Sha) (approves : Bool)
  | hold (why : Why)
  | editHold
  | spoke
  | agent (who : Teammate) (about : Sha)
  | ignored (why : Why)
  deriving DecidableEq

inductive Line
  | land (arg : List Char)
  | hold
  deriving DecidableEq

def word? (l : List Char) : Option Line :=
  match lead l with
  | some ('/' :: r) =>
    if "hold".toList.isPrefixOf r then some .hold
    else
      match r with
      | 'l' :: 'a' :: 'n' :: 'd' :: rest =>
        match rest with
        | [] => some (.land [])
        | c :: _ => if isSp c then some (.land (trim rest)) else none
      | _ => none
  | _ => none

/-- GitHub's Markdown skips one byte-order mark at the start of a comment and no second one
(cmark-gfm's `blocks.c`, "Skip UTF-8 BOM"). -/
def unbom : List Char → List Char
  | '\uFEFF' :: r => r
  | r => r

def ownerLines (b : List Char) : Except Why (List Line) :=
  if footer (unbom b) then .error .footer
  else if (scan (unbom b)).protocol.isEmpty then .ok ((scan (unbom b)).top.filterMap word?)
  else .error .protocolFence

def target (x : Ctx) (pushes : List Carry.Push) (t : Stamp) (arg : List Char) : Option Sha :=
  if arg = [] then headAt pushes t
  else if 7 ≤ arg.length ∧ arg.length ≤ 40 ∧ arg.all hex = true then resolve x.known arg
  else none

def unresolved (x : Ctx) (arg : List Char) : Why :=
  if arg = [] then .noHead
  else if 7 ≤ arg.length ∧ arg.length ≤ 40 ∧ arg.all hex = true then
    if matching x.known arg = [] then .unknownCommit else .ambiguousCommit
  else .badArgument

def holdLine (l : List Char) : Bool :=
  "/hold".toList.isPrefixOf (l.dropWhile (" \t>-*+.)0123456789".toList.contains ·))

def markup (l : List Char) : Bool := marker l || l.contains '`' || l.contains '<'

def quoted (l : List Char) : Bool :=
  match lead l with
  | some ('>' :: _) => true
  | _ => false

/-- GitHub's Markdown hides a line inside a link reference, a link title or an image's alt text.
Within a quote such markup reaches a later line only as a lazy continuation, which `inQuote`
holds. -/
def link (l : List Char) : Bool := l.contains '[' && !quoted l

/-- Opens a quote at a `>` after any indent and any list marker, even where GitHub draws none, so a
misread can only hold a `/land`. A list marker needs a space or tab after it, so `-> x` and `3 > 2`
open no quote. -/
def opensQuote : Bool → List Char → Bool
  | _, [] => false
  | false, c :: r =>
    if c == '>' then true
    else if isSp c then opensQuote false r
    else if c == '-' || c == '*' || c == '+' then r.head?.any isSp && opensQuote false r
    else digit c && opensQuote true r
  | true, c :: r =>
    if digit c then opensQuote true r
    else (c == '.' || c == ')') && r.head?.any isSp && opensQuote false r

/-- GitHub's Markdown carries a quote on to the lines after it until a blank line. -/
def inQuote : Bool → List (List Char) → Bool
  | _, [] => false
  | q, l :: ls =>
    if opensQuote false l then inQuote true ls
    else if blank l then inQuote false ls else (q && (word? l).isSome) || inQuote q ls

/-- The scanner places fences, quotes and indents only as top-level Markdown has them, while GitHub
also draws them inside list items and HTML blocks, and runs a code span or an HTML comment across
lines. -/
def doubt (b : List Char) : Option Why :=
  if (lines (unbom b)).any holdLine then some .hold
  else if (lines (unbom b)).any markup then some .markup
  else if (lines (unbom b)).any link then some .link
  else if inQuote false (lines (unbom b)) then some .quoteContinuation
  else none

def onlyWords (b : List Char) : Bool :=
  (lines (unbom b)).all fun l => blank l || (word? l).isSome

def holdOrSpoke (b : List Char) : Read :=
  if (lines (unbom b)).any holdLine then .hold .hold else .spoke

def ownerRead (x : Ctx) (pushes : List Carry.Push) (t : Stamp) (b : List Char) : Read :=
  match ownerLines b with
  | .error .footer => .ignored .footer
  | .error _ => holdOrSpoke b
  | .ok [] => holdOrSpoke b
  | .ok [.hold] => .hold .hold
  | .ok [.land arg] =>
    match doubt b with
    | some why => .hold why
    | none =>
      match target x pushes t arg with
      | some s => .land s ((decide (arg ≠ []) || !x.requiresSpec) && onlyWords b)
      | none => .hold (unresolved x arg)
  | .ok _ => .hold .severalWords

def typed (x : Ctx) (c : Comment) : Bool :=
  c.login == x.owner && c.slug.isNone && !footer (unbom c.body.toList)

structure Record where
  task : Nat
  provider : String
  teammate : String
  head : Sha

def recordKeys : List (List Char) := ["v", "kind", "task", "as", "head", "cause"].map String.toList

def fields? (cs : List Char) : Option (List (List Char × Val)) :=
  match object value cs with
  | some (kvs, rest) => if (skipWs rest).isEmpty && distinct (kvs.map (·.1)) then some kvs else none
  | none => none

def teammate? : Option Val → Option (String × String)
  | some (.obj as) =>
    if as.length == 2 && distinct (as.map (·.1)) then
      match get as "provider", get as "teammate" with
      | some (.str p), some (.str t) =>
        if p.isEmpty || t.isEmpty then none else some (String.ofList p, String.ofList t)
      | _, _ => none
    else none
  | _ => none

def sha? : Option Val → Option Sha
  | some (.str s) => if isSha s then some (String.ofList s) else none
  | _ => none

def record? (cs : List Char) : Except Why Record :=
  match fields? cs with
  | none => .error .malformed
  | some kvs =>
    match get kvs "v", get kvs "kind" with
    | some (.num 1), some (.str k) =>
      if k != "land".toList then .error .notLand
      else if !kvs.all (fun kv => recordKeys.contains kv.1) then .error .malformed
      else
        match get kvs "task", teammate? (get kvs "as"), sha? (get kvs "head") with
        | some (.num task), some (p, t), some head => .ok ⟨task, p, t, head⟩
        | _, _, _ => .error .malformed
    | _, _ => .error .malformed

def listItem (l : List Char) : Bool :=
  match lead l with
  | some (c :: r) =>
    ((c == '-' || c == '*' || c == '+') && (match r with | [] => true | d :: _ => isSp d)) ||
      (digit c && match r.dropWhile digit with
        | d :: _ => d == '.' || d == ')'
        | [] => false)
  | _ => false

/-- GitHub's Markdown draws a fence inside an HTML block or a list item, where it is not a
top-level block. -/
def nested (l : List Char) : Bool := l.contains '<' || listItem l

def agentRead (x : Ctx) (provider : String) (b : List Char) : Read :=
  match (scan (unbom b)).protocol with
  | [(true, body)] =>
    if (scan (unbom b)).top.any nested then .ignored .nested
    else
      match record? (joinLines body) with
      | .error why => .ignored why
      | .ok r =>
        if r.task ≠ x.pr then .ignored .wrongTask
        else if r.provider ≠ provider then .ignored .wrongProvider
        else .agent ⟨provider, r.teammate⟩ r.head
  | [] => .ignored .noRecord
  | _ => .ignored .malformed

def read (x : Ctx) (pushes : List Carry.Push) (c : Comment) : Read :=
  if c.login ≠ x.owner then .ignored .notOwner
  else if c.updated ≠ c.created then .editHold
  else
    match c.slug with
    | some s =>
      match x.apps.lookup s with
      | some p => agentRead x p c.body.toList
      | none => .ignored .unknownApp
    | none => ownerRead x pushes c.created c.body.toList

def Read.word : Read → Nat → Option Word
  | .land s a, n => some (.ownerLand ⟨n, s, a⟩)
  | .hold _, n => some (.ownerHold n)
  | .editHold, n => some (.ownerHold n)
  | .spoke, n => some (.ownerSpoke n)
  | .agent t s, n => some (.agentLand t ⟨n, s, false⟩)
  | .ignored _, _ => none

def Read.byOwner : Read → Bool
  | .land _ _ | .hold _ | .editHold | .spoke => true
  | .agent _ _ | .ignored _ => false

def AppNeverOwner : Prop :=
  ∀ (x : Ctx) pushes (c : Comment) n w, c.slug ≠ none → c.updated = c.created →
    (read x pushes c).word n = some w → w.byOwner = false

def FooterIsNeverOwner : Prop :=
  ∀ (x : Ctx) pushes (c : Comment) n w, footer c.body.toList = true → c.updated = c.created →
    (read x pushes c).word n = some w → w.byOwner = false

def AgentNeedsSlugProviderTaskHead : Prop :=
  ∀ (x : Ctx) pushes (c : Comment) who about, read x pushes c = .agent who about →
    c.login = x.owner ∧ c.updated = c.created ∧
    ∃ s, c.slug = some s ∧ x.apps.lookup s = some who.provider ∧
    (scan (unbom c.body.toList)).top.any nested = false ∧
    ∃ body r, (scan (unbom c.body.toList)).protocol = [(true, body)] ∧
      record? (joinLines body) = .ok r ∧
      r.task = x.pr ∧ r.provider = who.provider ∧ r.teammate = who.name ∧ r.head = about ∧
      isSha about.toList = true

def FenceDuplicateKeyMalformed : Prop :=
  ∀ cs kvs rest, object value cs = some (kvs, rest) →
    (distinct (kvs.map (·.1)) = false ∨
      ∃ as, get kvs "as" = some (.obj as) ∧ distinct (as.map (·.1)) = false) →
    ∀ r, record? cs ≠ .ok r

def SeveralWordLinesHold : Prop :=
  ∀ (x : Ctx) pushes (c : Comment) ls, c.login = x.owner → c.updated = c.created →
    c.slug = none → ownerLines c.body.toList = .ok ls → 2 ≤ ls.length →
    read x pushes c = .hold .severalWords

def UnresolvedLandHolds : Prop :=
  ∀ (x : Ctx) pushes (c : Comment) arg, c.login = x.owner → c.updated = c.created →
    c.slug = none → ownerLines c.body.toList = .ok [.land arg] →
    target x pushes c.created arg = none → ∃ why, read x pushes c = .hold why

def HoldLineHolds : Prop :=
  ∀ (x : Ctx) pushes (c : Comment) ls, c.login = x.owner → c.updated = c.created →
    c.slug = none → ownerLines c.body.toList = .ok ls →
    (lines c.body.toList).any holdLine = true → ∃ why, read x pushes c = .hold why

def BomIsSkipped : Prop :=
  ∀ (x : Ctx) pushes (c : Comment) r, c.body.toList = '\uFEFF' :: r → r.head? ≠ some '\uFEFF' →
    read x pushes c = read x pushes { c with body := String.ofList r }

theorem unbom_cases (b : List Char) : (∃ r, b = '\uFEFF' :: r ∧ unbom b = r) ∨ unbom b = b := by
  unfold unbom
  split
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inr rfl

theorem lines_bom (r : List Char) :
    ∃ l ls, lines r = l :: ls ∧ lines ('\uFEFF' :: r) = ('\uFEFF' :: l) :: ls := by
  cases h : lines r with
  | nil =>
    unfold lines at h
    split at h <;> try cases h
    split at h <;> cases h
  | cons l ls => exact ⟨l, ls, rfl, by rw [lines, h] <;> simp⟩

theorem footer_unbom {b : List Char} (h : footer b = true) : footer (unbom b) = true := by
  rcases unbom_cases b with ⟨r, rfl, hr⟩ | hr
  · rw [hr]
    obtain ⟨l, ls, hl, hb⟩ := lines_bom r
    unfold footer at h ⊢
    rw [hb] at h
    rw [hl]
    simp only [lastNonBlank] at h ⊢
    cases hx : lastNonBlank ls with
    | some x => rw [hx] at h; exact h
    | none => rw [hx] at h; simp [blank, isSp, lead] at h
  · rw [hr]; exact h

theorem holdLine_unbom {b : List Char} (h : (lines b).any holdLine = true) :
    (lines (unbom b)).any holdLine = true := by
  rcases unbom_cases b with ⟨r, rfl, hr⟩ | hr
  · rw [hr]
    obtain ⟨l, ls, hl, hb⟩ := lines_bom r
    rw [hb] at h
    rw [hl]
    simp only [List.any_cons, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · simp [holdLine] at h
    · exact .inr h
  · rw [hr]; exact h

theorem ownerRead_unbom {x : Ctx} {pushes : List Carry.Push} {t : Stamp} {b b' : List Char}
    (h : unbom b = unbom b') : ownerRead x pushes t b = ownerRead x pushes t b' := by
  simp only [ownerRead, ownerLines, doubt, holdOrSpoke, onlyWords, h]

theorem agentRead_unbom {x : Ctx} {p : String} {b b' : List Char} (h : unbom b = unbom b') :
    agentRead x p b = agentRead x p b' := by
  simp only [agentRead, h]

theorem bomIsSkipped : BomIsSkipped := by
  intro x pushes c r hb hr
  have h : unbom c.body.toList = unbom (String.ofList r).toList := by
    rw [hb, String.toList_ofList]
    rcases unbom_cases r with ⟨r', rfl, -⟩ | h
    · simp at hr
    · rw [h]; rfl
  simp only [read, ownerRead_unbom h, agentRead_unbom h]

theorem word_said {r : Read} {n : Nat} {w : Word} (h : r.word n = some w) : w.said = n := by
  cases r <;> simp [Read.word] at h <;> subst h <;> rfl

theorem word_byOwner {r : Read} {n : Nat} {w : Word} (h : r.word n = some w) :
    w.byOwner = r.byOwner := by
  cases r <;> simp [Read.word] at h <;> subst h <;> rfl

theorem agentRead_byOwner (x : Ctx) (p : String) (b : List Char) :
    (agentRead x p b).byOwner = false := by
  unfold agentRead
  repeat' split
  all_goals rfl

theorem read_slug {x : Ctx} {pushes : List Carry.Push} {c : Comment} {s : String}
    (hs : c.slug = some s) (hu : c.updated = c.created) : (read x pushes c).byOwner = false := by
  unfold read
  by_cases ho : c.login = x.owner
  · simp only [ho, hu, ne_eq, not_true_eq_false, ite_false, hs]
    split
    · exact agentRead_byOwner _ _ _
    · rfl
  · simp [ho, Read.byOwner]

theorem appNeverOwner : AppNeverOwner := by
  intro x pushes c n w hs hu hw
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hs
  rw [word_byOwner hw, read_slug hs hu]

theorem footerIsNeverOwner : FooterIsNeverOwner := by
  intro x pushes c n w hf hu hw
  rw [word_byOwner hw]
  cases hs : c.slug with
  | some s => exact read_slug hs hu
  | none =>
    unfold read
    by_cases ho : c.login = x.owner
    · simp only [ho, hu, ne_eq, not_true_eq_false, ite_false, hs, ownerRead, ownerLines,
        footer_unbom hf, ite_true]
      rfl
    · simp [ho, Read.byOwner]

theorem read_edited {x : Ctx} {pushes : List Carry.Push} {c : Comment} (ho : c.login = x.owner)
    (hu : c.updated ≠ c.created) : read x pushes c = .editHold := by
  simp [read, ho, hu]

theorem agentRead_agent {x : Ctx} {p : String} {b : List Char} {who : Teammate} {about : Sha}
    (h : agentRead x p b = .agent who about) :
    (scan (unbom b)).top.any nested = false ∧
    ∃ body r, (scan (unbom b)).protocol = [(true, body)] ∧ record? (joinLines body) = .ok r ∧
      r.task = x.pr ∧ r.provider = p ∧ who = ⟨p, r.teammate⟩ ∧ r.head = about := by
  unfold agentRead at h
  split at h
  · next body hs =>
    split at h
    · cases h
    · next hn =>
      split at h
      · cases h
      · next r hr =>
        split at h
        · cases h
        · split at h
          · cases h
          · next h1 h2 =>
            cases h
            exact ⟨by simpa using hn, body, r, hs, hr, by simpa using h1, by simpa using h2, rfl,
              rfl⟩
  · cases h
  · cases h

theorem record_ok {cs : List Char} {r : Record} (h : record? cs = .ok r) :
    ∃ kvs, fields? cs = some kvs ∧ teammate? (get kvs "as") = some (r.provider, r.teammate) ∧
      sha? (get kvs "head") = some r.head := by
  unfold record? at h
  repeat' split at h
  all_goals cases h
  exact ⟨_, ‹_›, ‹_›, ‹_›⟩

theorem sha?_isSha {v : Option Val} {s : Sha} (h : sha? v = some s) : isSha s.toList = true := by
  unfold sha? at h
  split at h
  · split at h
    · cases h; simpa [String.toList_ofList]
    · cases h
  · cases h

theorem agentNeedsSlugProviderTaskHead : AgentNeedsSlugProviderTaskHead := by
  intro x pushes c who about h
  unfold read at h
  by_cases ho : c.login = x.owner
  · by_cases hu : c.updated = c.created
    · simp only [ho, hu, ne_eq, not_true_eq_false, ite_false] at h
      refine ⟨ho, hu, ?_⟩
      cases hs : c.slug with
      | none =>
        rw [hs] at h
        simp only [ownerRead, holdOrSpoke] at h
        repeat' split at h
        all_goals cases h
      | some s =>
        rw [hs] at h
        simp only at h
        split at h
        · next p hp =>
          obtain ⟨hn, body, r, h1, h2, h3, h4, rfl, h6⟩ := agentRead_agent h
          refine ⟨s, rfl, hp, hn, body, r, h1, h2, h3, h4, rfl, h6, ?_⟩
          obtain ⟨_, -, -, hh⟩ := record_ok h2
          rw [← h6]
          exact sha?_isSha hh
        · cases h
    · simp [ho, hu] at h
  · simp [ho] at h

theorem fenceDuplicateKeyMalformed : FenceDuplicateKeyMalformed := by
  intro cs kvs rest ho hd r hr
  obtain ⟨kvs', hf, ht, -⟩ := record_ok hr
  unfold fields? at hf
  rw [ho] at hf
  simp only at hf
  split at hf
  · next hok =>
    cases hf
    simp only [Bool.and_eq_true] at hok
    rcases hd with hd | ⟨as, ha, hd⟩
    · rw [hok.2] at hd; cases hd
    · rw [ha] at ht
      simp [teammate?, hd] at ht
  · cases hf

theorem read_typed {x : Ctx} {pushes : List Carry.Push} {c : Comment} (ho : c.login = x.owner)
    (hu : c.updated = c.created) (hs : c.slug = none) :
    read x pushes c = ownerRead x pushes c.created c.body.toList := by
  simp [read, ho, hu, hs]

theorem severalWordLinesHold : SeveralWordLinesHold := by
  intro x pushes c ls ho hu hs hl h2
  rw [read_typed ho hu hs, ownerRead, hl]
  match ls, h2 with
  | .hold :: _ :: _, _ => rfl
  | .land _ :: _ :: _, _ => rfl

theorem unresolvedLandHolds : UnresolvedLandHolds := by
  intro x pushes c arg ho hu hs hl ht
  rw [read_typed ho hu hs, ownerRead, hl]
  simp only [ht]
  split <;> exact ⟨_, rfl⟩

theorem holdLineHolds : HoldLineHolds := by
  intro x pushes c ls ho hu hs hl hh
  replace hh := holdLine_unbom hh
  rw [read_typed ho hu hs, ownerRead, hl]
  match ls with
  | [] => simp only [holdOrSpoke, hh, ite_true]; exact ⟨_, rfl⟩
  | [.hold] => exact ⟨_, rfl⟩
  | [.land _] => simp only [doubt, hh, ite_true]; exact ⟨_, rfl⟩
  | .hold :: _ :: _ => exact ⟨_, rfl⟩
  | .land _ :: _ :: _ => exact ⟨_, rfl⟩

theorem ownerRead_land {x : Ctx} {pushes : List Carry.Push} {t : Stamp} {b : List Char}
    {s : Sha} {a : Bool} (h : ownerRead x pushes t b = .land s a) :
    ∃ arg, ownerLines b = .ok [.land arg] ∧ target x pushes t arg = some s ∧
      a = ((decide (arg ≠ []) || !x.requiresSpec) && onlyWords b) := by
  unfold ownerRead at h
  split at h
  · cases h
  · simp only [holdOrSpoke] at h; split at h <;> cases h
  · simp only [holdOrSpoke] at h; split at h <;> cases h
  · cases h
  · next arg hl =>
    split at h
    · cases h
    · split at h
      · next ht => cases h; exact ⟨arg, hl, ht, rfl⟩
      · cases h
  · cases h

theorem target_named {x : Ctx} {pushes : List Carry.Push} {t : Stamp} {arg : List Char} {s : Sha}
    (ha : arg ≠ []) (h : target x pushes t arg = some s) : resolve x.known arg = some s := by
  unfold target at h
  simp only [ha, ↓reduceIte] at h
  split at h
  · exact h
  · cases h

theorem target_pinned {x : Ctx} {pushes : List Carry.Push} {t : Stamp} {arg : List Char}
    {s : Sha} (h : target x pushes t arg = some s) :
    (arg = [] ∧ headAt pushes t = some s) ∨ (arg ≠ [] ∧ resolve x.known arg = some s) := by
  by_cases ha : arg = []
  · subst ha
    exact .inl ⟨rfl, by simpa [target] using h⟩
  · exact .inr ⟨ha, target_named ha h⟩

theorem ownerRead_byOwner {x : Ctx} {pushes : List Carry.Push} {t : Stamp} {b : List Char}
    (hf : footer (unbom b) = false) : (ownerRead x pushes t b).byOwner = true := by
  have hl : ownerLines b = .error .protocolFence ∨ ∃ ls, ownerLines b = .ok ls := by
    unfold ownerLines
    rw [hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  unfold ownerRead
  rcases hl with hl | ⟨ls, hl⟩
  · rw [hl]; simp only [holdOrSpoke]; split <;> rfl
  · rw [hl]
    match ls with
    | [] => simp only [holdOrSpoke]; split <;> rfl
    | [.hold] => rfl
    | [.land arg] =>
      simp only
      split
      · rfl
      · split <;> rfl
    | .hold :: _ :: _ => rfl
    | .land _ :: _ :: _ => rfl

theorem byOwner_word {r : Read} (h : r.byOwner = true) (n : Nat) :
    ∃ w, r.word n = some w ∧ w.byOwner = true ∧ w.said = n := by
  cases r <;> simp [Read.byOwner] at h <;> exact ⟨_, rfl, rfl, rfl⟩

theorem ownerLines_footer {b : List Char} {ls : List Line} (h : ownerLines b = .ok ls) :
    footer b = false := by
  unfold ownerLines at h
  split at h
  · cases h
  · next hf =>
    cases hb : footer b
    · rfl
    · exact absurd (footer_unbom hb) hf

end MitosGate.Speech
