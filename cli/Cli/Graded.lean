module

public import Cli.Names
public import Cli.RuleBook
public import Mitos.Missing
import Cli.Proofs.Unique

public section

/-!
# Which rule of the book each link and each hole has

**Readers print no rule.** So it follows from what they do print: the relation of a link, how many targets its source has, the names that only something
general leads to (`apart` in `readers/README.md`), and the words of a reason. A reader can also give the sentence for a reason (`unless` there), and that
comes before the words.
-/

namespace Cli
open Mitos

/-- This relation joins things with one signature: a method with that of an interface, and a function with the field or
the parameter that it is put into. Nothing in the code says that the one is the other at this place. -/
def oneSignature := "can-be"


/-- Whether only a test runs this. -/
def Wired.inTest (w : Wired) (n : Name) : Bool := w.read.findSome? (·.apart[n]?) == some onlyTests

/-- The rule by which each of these links was found. `writes` says if the line of a link has the name. What only something general leads to is wide, but
not in a question about that thing itself. Who has to change (`edit`) can be a test like any other code. It is a table and no function: an answer asks for a link many times, and a function would work it all out each time. -/
def Wired.found (w : Wired) (start : State) (links : List Link) (writes : Link → Bool) (edit : Bool := false) : Std.HashMap Link Book.Rule :=
  let targets (k : String × Name) := (Std.HashSet.ofList ((w.graph.idx.look (k.1, .src, k.2)).map (·.dst))).size
  let crowded := Std.HashSet.ofList ((unique ((links.filter fun l => l.rel == oneSignature || l.rel == middlewareFits || l.rel == meets || l.rel == "runs it" || l.rel == runsLean).map fun l => (l.rel, l.src))).filter fun k => targets k > Book.many)
  let general := w.read.foldl (init := (∅ : Std.HashSet Name)) fun s f => f.apart.fold (fun s n why => if n == start.name || edit && why == onlyTests then s else s.insert n) s
  -- What a library got from two functions, it can run for both. So a way from one of them to what only the other one gave can be there, and no line says it.
  let (gives, runs) := (links.filter (·.rel == "gives"), links.filter fun l => l.rel == "runs it" || l.rel == runsLean)
  let boxes := unique (gives.map (·.dst))
  let shared := Std.HashSet.ofList (boxes.filter fun b => (Std.HashSet.ofList ((w.graph.idx.look ("gives", .dst, b)).map (·.src))).size > 1)
  let keeps := (links.filter (·.rel == "keeps")).foldl (init := (∅ : Std.HashMap Name (List Name))) fun m l => m.insert l.src (l.dst :: m.getD l.src [])
  -- What only one function gave, and all that it has in it.
  let inside : Std.HashMap Name (Std.HashSet Name) := .ofList ((boxes.filter (!shared.contains ·)).map fun b => (b, Id.run do
    let mut seen : Std.HashSet Name := ∅
    let mut todo := [b]
    repeat
      let x :: rest := todo | break
      todo := rest
      if seen.contains x || shared.contains x then continue
      seen := seen.insert x
      todo := keeps.getD x [] ++ todo
    return seen))
  let given (g l : Link) : Bool := (inside[g.dst]?).any (·.contains l.src) ||
    if ((lastPart l.dst).dropPrefix? "func").any (·.all Char.isDigit) then l.dst.startsWith (g.src ++ ".") else writes { g with dst := l.dst }
  -- Two long lists are not compared.
  let few := gives.length * runs.length ≤ 100000
  let sure := Std.HashSet.ofList ((gives.filter fun g => runs.isEmpty || few && runs.any (given g ·)) ++ runs.filter fun l => gives.isEmpty || few && gives.any (given · l))
  Answer.memo (ks := links) fun l =>
    if general.contains l.src || general.contains l.dst then Book.general
    else if l.rel == meets && w.clear.contains (l.src, l.dst) then Book.route
    else if l.rel == meets && (strangeTo l.src l.dst || w.fallback.contains (l.src, l.dst)) then Book.strangeRoute
    -- That a library gets something is what the code says. The other half is what it runs of that.
    else if l.rel == "keeps" || l.rel == middlewareGives || sure.contains l then Book.names
    else if crowded.contains (l.rel, l.src) then Book.oneOfMany
    else if l.rel == meets then Book.oneRoute
    else if l.rel == oneSignature || l.rel == middlewareFits then Book.fits else if l.rel != "gives" && l.rel != "runs it" && l.rel != runsLean && writes l then Book.names else Book.handed

def Wired.grades (w : Wired) (start : State) (links : List Link) (writes : Link → Bool := fun _ => true) (edit : Bool := false) : Std.HashMap Link Book.Grade :=
  (w.found start links writes edit).map fun _ r => match r.effect with | .finds g => g | _ => .wide

/-- The rule for the reason of a hole: the sentence of a reader, or what the words say. A question about who uses a thing directly has sentences of its own. -/
def Wired.ruleOf (w : Wired) (direct : Bool := false) (why : String) : Book.Rule :=
  let told := w.read.findSome? fun f => f.sentences[why]?.or (if direct then f.directSentences[why]? else f.aside[why]?)
  (told.map Book.told).getD (Book.ofReason why)

/-- Whether this is only a place where a name can be used and nobody resolved it. -/
def Wired.unresolved (w : Wired) (why : String) : Bool := w.read.any (·.aside.contains why)

/-- Who resolved what is known of one of these names, if nobody can know more than that. The start can be a name that only a link has. -/
def Wired.resolvers (w : Wired) (start : Name) (names : List Name) : List String :=
  unique (w.read.filterMap fun f => f.resolves.filter fun _ => f.knows start ||
    let listed := Std.HashSet.ofList (f.names.map (·.2))
    names.any listed.contains)

/-- **If nobody is in it, no name is one of a reader that only resolves.** -/
theorem Wired.resolvers_none {w : Wired} {start : Name} {names : List Name} (h : w.resolvers start names = []) {f : Found} (hf : f ∈ w.read) (hr : f.resolves.isSome = true) :
    f.knows start = false ∧ ∀ n ∈ names, n ∉ f.names.map (·.2) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hr
  have hn : b ∉ w.resolvers start names := by rw [h]; exact List.not_mem_nil
  have := fun hk => hn (mem_unique.2 (List.mem_filterMap.2 ⟨f, hf, by rw [hb]; exact Option.filter_some_pos hk⟩))
  simp only [Bool.or_eq_true, List.any_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem] at this
  exact ⟨by simpa using fun hk => this (.inl hk), fun n hn hm => this (.inr ⟨n, hn, hm⟩)⟩

/-- **What `mitos uses` does not know all of, `mitos ask` does not either.** -/
theorem Wired.resolvers_start {w : Wired} {start : Name} {names : List Name} {f : Found} {b : String} (hf : f ∈ w.read) (hr : f.resolves = some b) (hk : f.knows start = true) :
    b ∈ w.resolvers start names :=
  mem_unique.2 (List.mem_filterMap.2 ⟨f, hf, by simp [hr, hk]⟩)

/-- Whether a link can be missing at a hole with this rule, and no written sentence says that none is. -/
def opens (rule : String → Book.Rule) (h : Hole) : Bool := (rule h.why).effect != .unless

private def doubtsOf (rule : String → Book.Rule) (hs : List Hole) : List Book.Doubt :=
  let rows := unique (hs.map (·.why)) |>.map fun why => (rule why, why)
  let own := rows.foldr (init := (∅ : Std.HashMap String (List String))) fun (r, why) m => m.insert r.id (why :: m.getD r.id [])
  let rules := rows.foldl (init := (∅ : Std.HashMap String Book.Rule)) fun m (r, _) => m.insertIfNew r.id r
  (unique (rows.map (·.1.id))).filterMap fun id => (rules[id]?).map fun r => ⟨r, own.getD id []⟩

/-- These reasons, one row for each rule. -/
def kindsOf (rule : String → Book.Rule) (whys : List String) : List Book.Doubt :=
  (unique (whys.map rule)).map fun r => ⟨r, whys.filter (rule · == r)⟩

/-- A reader that did not run resolved nothing. -/
def resolvedNothing (rule : String → Book.Rule) (why : String) : Bool := ["reader-failed", "nobody-read"].contains (rule why).id

/-- The line "missing" of an answer with these holes. `also` are sentences that the answer needs whatever the walk met. -/
def lacks (ruleOf : String → Book.Rule) (hs : List Hole) (also : List Book.Rule := []) (by_ : List String := []) : Book.Lacks :=
  if !by_.isEmpty then
    let whys := unique (hs.map (·.why))
    let (lost, places) := (whys.filter (resolvedNothing ruleOf), whys.filter (!resolvedNothing ruleOf ·))
    { word := if lost.isEmpty then .resolved else .canBe, opens := kindsOf ruleOf lost, cites := kindsOf ruleOf places ++ also.map (⟨·, []⟩), by_ }
  else
  let more := also.map (⟨·, []⟩)
  -- An answer can have 100,000 holes with one of 1,000 reasons, so the words of each reason are looked at once.
  let rule := Answer.fromTable ruleOf (Answer.memo ruleOf (hs.map (·.why)))
  match Missing.of (fun h => (rule h.why).effect != .unless) hs with
  | .none => { word := if also.isEmpty then .none else .unless, cites := more }
  | .unless gs => { word := .unless, cites := doubtsOf rule gs ++ more }
  | .canBe os gs => { word := .canBe, opens := doubtsOf rule os, cites := doubtsOf rule gs ++ more }

/-- **What a type checker resolves is never called all.** With somebody in `by_` the answer says no plain "none", and each place that can hide a use is in it. -/
theorem lacks_resolved {r : String → Book.Rule} {hs : List Hole} {also : List Book.Rule} {by_ : List String} (hb : by_ ≠ []) :
    (lacks r hs also by_).word ≠ .none ∧ (lacks r hs also by_).word ≠ .unless ∧
      ∀ h ∈ hs, ∃ d ∈ (lacks r hs also by_).opens ++ (lacks r hs also by_).cites, h.why ∈ d.reasons := by
  have hb : by_.isEmpty = false := by cases by_ <;> simp_all
  have kept : ∀ (ws : List String) w, w ∈ ws → ∃ d ∈ kindsOf r ws, w ∈ d.reasons := fun ws w hw =>
    ⟨⟨r w, ws.filter (r · == r w)⟩, List.mem_map.2 ⟨r w, mem_unique.2 (List.mem_map.2 ⟨w, hw, rfl⟩), rfl⟩, List.mem_filter.2 ⟨hw, by simp⟩⟩
  unfold lacks
  simp only [hb, Bool.not_false, ite_true]
  refine ⟨by split <;> simp, by split <;> simp, fun h hh => ?_⟩
  have hw : h.why ∈ unique (hs.map (·.why)) := mem_unique.2 (List.mem_map.2 ⟨h, hh, rfl⟩)
  cases hl : resolvedNothing r h.why
  · obtain ⟨d, hd, hr⟩ := kept ((unique (hs.map (·.why))).filter (!resolvedNothing r ·)) h.why (List.mem_filter.2 ⟨hw, by simp [hl]⟩)
    exact ⟨d, List.mem_append_right _ (List.mem_append_left _ hd), hr⟩
  · obtain ⟨d, hd, hr⟩ := kept ((unique (hs.map (·.why))).filter (resolvedNothing r)) h.why (List.mem_filter.2 ⟨hw, hl⟩)
    exact ⟨d, List.mem_append_left _ hd, hr⟩

/-- The line "missing" of a walk. If it met a name of somebody in `by_`, and no hole but those where a name can be used and nobody resolved it (`aside`), it says what was
resolved and names these places. Another hole opens it, as before. -/
def walkLacks (ruleOf : String → Book.Rule) (aside : String → Bool) (hs : List Hole) (also : List Book.Rule) (by_ : List String) : Book.Lacks :=
  if by_.isEmpty then lacks ruleOf hs also else
  let (places, others) := hs.partition (aside ·.why)
  let l := lacks ruleOf others also
  { l with word := if l.word == .canBe then .canBe else .resolved, cites := kindsOf ruleOf (unique (places.map (·.why))) ++ l.cites, by_ }

/-- **A walk through a name of TypeScript never says a plain "none"**, and the reason of each place that it met and nobody resolved is in the answer. -/
theorem walkLacks_resolved {r : String → Book.Rule} {aside : String → Bool} {hs : List Hole} {also : List Book.Rule} {by_ : List String} (hb : by_ ≠ []) :
    (walkLacks r aside hs also by_).word ≠ .none ∧ (walkLacks r aside hs also by_).word ≠ .unless ∧
      ∀ h ∈ hs, aside h.why = true → ∃ d ∈ (walkLacks r aside hs also by_).cites, h.why ∈ d.reasons := by
  have hb : by_.isEmpty = false := by cases by_ <;> simp_all
  unfold walkLacks
  simp only [hb, Bool.false_eq_true, ite_false]
  refine ⟨by split <;> simp, by split <;> simp, fun h hh ha => ?_⟩
  have hw : h.why ∈ unique ((hs.partition (aside ·.why)).1.map (·.why)) := mem_unique.2 (List.mem_map.2 ⟨h, by simp [hh, ha], rfl⟩)
  exact ⟨⟨r h.why, (unique ((hs.partition (aside ·.why)).1.map (·.why))).filter (r · == r h.why)⟩,
    List.mem_append_left _ (List.mem_map.2 ⟨r h.why, mem_unique.2 (List.mem_map.2 ⟨h.why, hw, rfl⟩), rfl⟩), List.mem_filter.2 ⟨hw, by simp⟩⟩

/-- **An exception is never left out.** Each sentence of `also` is in the answer, and with one the answer does not say a plain "none". Such a sentence is about links that no
reader looks for, so it is no hole, and `missing_unless`, `leads_unless` and `ask_unless` say nothing of it. -/
theorem lacks_also {r : String → Book.Rule} {hs : List Hole} {also : List Book.Rule} {x : Book.Rule} (hx : x ∈ also) :
    (∃ d ∈ (lacks r hs also).cites, d.rule = x) ∧ (lacks r hs also).word ≠ .none := by
  have hm : (⟨x, []⟩ : Book.Doubt) ∈ also.map (⟨·, []⟩) := List.mem_map.2 ⟨x, hx, rfl⟩
  have hn : also.isEmpty = false := by cases also <;> simp_all
  unfold lacks
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · exact ⟨⟨_, hm, rfl⟩, by simp [hn]⟩
  · exact ⟨⟨_, List.mem_append_right _ hm, rfl⟩, by simp⟩
  · exact ⟨⟨_, List.mem_append_right _ hm, rfl⟩, by simp⟩

/-- **An answer says "none" and nothing more only if the walk met no hole.** -/
theorem lacks_none {r : String → Book.Rule} {hs : List Hole} {also : List Book.Rule} (h : (lacks r hs also).word = .none) : hs = [] := by
  unfold lacks at h
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · next hm => exact Missing.of_none.1 hm
  · cases h
  · cases h

/-- And "unless" only if no hole of the walk opens. -/
theorem lacks_unless {r : String → Book.Rule} {hs : List Hole} {also : List Book.Rule} (h : (lacks r hs also).word = .unless) : ∀ x ∈ hs, opens r x = false := by
  unfold lacks at h
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · next hm => simp [Missing.of_none.1 hm]
  · next hm => exact fun x hx => by simpa [Answer.fromTable_memo, opens] using (Missing.of_unless hm x hx).2
  · cases h

end Cli
