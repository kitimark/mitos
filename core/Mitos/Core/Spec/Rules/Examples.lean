module

public import Mitos.Core.Spec.Rules.Go
public import Mitos.Core.Spec.Rules.Theorems

@[expose] public section

/-!
# Examples of `Mitos.Core.Spec.Rules`

Two tables: the Go dependencies that ship, and a small gRPC trace. Those of a Lean import are in
`Mitos.Core.Spec.Rules.LeanImport.Examples`.
The trace uses the observation types of the hand labels in `eval/oracle/trace`, cut down: an import
names its package outright, with no requirement and no module between. It shows that the statements
can say what a trace needs. It is not the product's rules, which #1364 and #1365 own.
-/

namespace Mitos.Rules.Examples

open Run (Placed)

def obs (id : Nat) (repo path type : String) (fields : List (String × String))
    (ident : Option Identity := none) (gap : Bool := false) (role : Role := .source) : Placed :=
  { id, repo, rev := "a", path, origin := .extractor type, role, scope := .runtime, gap, ident
    site := ⟨0, 0⟩, obs := ⟨type, fields.map fun f => ⟨f.1, ⟨0, 0⟩, f.2⟩⟩ }

def answersOf (T : Table) (S : Scan) (q : Question) (s : Placed) : List (List Nat × Value) :=
  (derivations T S.placed q s).map fun d => (d.key.support, d.value)

/-! ## Dependencies

Each obligation refuses a resolver that is plainly wrong. All of them give the finding `good` with
one change. -/

def module_ (id : Nat) (repo key : String) : Placed :=
  obs id repo "go.mod" "go.module" [("module", key)] (some ⟨"go-module", key⟩)

def need : Placed :=
  obs 0 "web" "go.mod" "go.requirement" [("module", "x/sdk")] (some ⟨"go-module", "x/sdk"⟩)

def imports : Placed :=
  obs 1 "web" "main.go" "go.import" [("package", "x/sdk")] (some ⟨"go-package", "x/sdk"⟩)

def envRead : Placed := obs 2 "web" "main.go" "go.env-read" [("key", "PORT")] (some ⟨"env", "PORT"⟩)

def sdk : Placed := module_ 4 "sdk" "x/sdk"

def fork : Placed := module_ 9 "fork" "x/sdk"

/-- Position 3 was refused, so the ids leave a hole. -/
def web : Scan := { placed := [need, imports, envRead, sdk] }

theorem go_answers :
    answersOf Go.table web .dependency need = [([0, 4], .occurrence 4)] ∧
      answersOf Go.table web .dependency imports = [([1, 4], .occurrence 4)] ∧
      answersOf Go.table web .dependency envRead = [] ∧
      answersOf Go.table { placed := [need, sdk, fork] } .dependency need =
        [([0, 4], .occurrence 4), ([0, 9], .occurrence 9)] := by
  decide

/-- Two providers are two values, and one skipped `go.mod` is a gap. A skipped Go file is not. -/
theorem go_status :
    Supported Go.table web .dependency need ∧
      ¬ Supported Go.table { placed := [need, sdk, fork] } .dependency need ∧
      ¬ Supported Go.table { web with skipped := [⟨"x", some "go.mod", some ["go.module"], none⟩] }
        .dependency need ∧
      Supported Go.table { web with skipped := [⟨"x", some "a.go", some ["go.import"], none⟩] }
        .dependency need := by
  decide

/-- A skipped file that no model could be tied to may hold any type, at any path. -/
theorem unknown_skip_reaches :
    ¬ Supported Go.table { web with skipped := [⟨"x", none, none, none⟩] } .dependency need := by
  decide

/-- A module of another name, one with no name, and one that was read as a gap answer nothing. -/
theorem not_a_provider :
    answersOf Go.table { placed := [need, module_ 5 "other" "x/other", { sdk with ident := none },
      { sdk with id := 6, gap := true }] } .dependency need = [] := by
  decide

/-- No rule takes an environment read, so no gap reaches it. -/
theorem no_rule_no_gap :
    gapsAt Go.table { web with skipped := [⟨"x", none, none, none⟩] } .dependency envRead = [] := by
  decide

def answer : Answer :=
  { key := ⟨"go.require", [], [0, 4]⟩, value := .occurrence 4
    assumes := [.extractor "go.requirement", .extractor "go.module"], status := .confirmed }

def good : Finding := { subject := 0, answers := [answer], stops := [], gaps := [], unlinked := [] }

def small : Scan := { placed := [need, sdk] }

def always (f : Finding) : Resolver := fun _ _ _ => [f]

theorem always_each {f : Finding} {P : Table → Scan → Question → Placed → Finding → Prop}
    (h : Each (always f) P) {S : Scan} {s : Placed} (wf : S.WellFormed) (hs : f.About S s) :
    P Go.table S .dependency s f :=
  h Go.table S .dependency Go.table_ok wf f (by simp [always]) s hs

theorem about_need {S : Scan} (h : need ∈ S.placed) {f : Finding} (hf : f.subject = 0) :
    f.About S need := ⟨h, hf.symm⟩

theorem nothing_not_exact : ¬ SubjectsExact fun _ _ _ => [] := fun h =>
  absurd (h Go.table small .dependency Go.table_ok (by decide)) (by decide)

theorem extra_subject_not_exact : ¬ SubjectsExact (always { good with subject := 4 }) := fun h =>
  absurd (h Go.table small .dependency Go.table_ok (by decide)) (by decide)

theorem doubled_subject_not_exact : ¬ SubjectsExact fun _ _ _ => [good, good] := fun h =>
  absurd (h Go.table small .dependency Go.table_ok (by decide)) (by decide)

theorem dropping_not_total : ¬ Total fun _ _ _ => [] := fun h => by
  obtain ⟨f, hf, -⟩ := h Go.table small .dependency Go.table_ok (by decide) need (by decide) (by decide)
  cases hf

theorem nothing_unresolved_not_exact : ¬ UnresolvedExact fun _ _ _ => [] := fun h => by
  obtain ⟨f, hf, -⟩ := (h Go.table { placed := [need] } .dependency Go.table_ok (by decide) 0).2
    ⟨need, by decide⟩
  cases hf

/-- An answer that stays when what it rests on is taken away. -/
theorem sticky_not_retract_exact : ¬ RetractExact (always good) := fun h => by
  obtain ⟨f, hf, a, ha, -, hn⟩ := (h Go.table small .dependency Go.table_ok (by decide)
    (.extractor "go.module") answer.key).1 (by decide)
  simp only [always, List.mem_singleton] at hf
  subst hf
  simp only [good, List.mem_singleton] at ha
  subst ha
  exact absurd hn (by decide)

theorem sticky_not_withdraw_exact : ¬ WithdrawExact (always good) := fun h =>
  absurd ((h Go.table small .dependency Go.table_ok (by decide) [4] answer.key).1 (by decide)).2
    (by decide)

theorem silent_not_complete : ¬ Complete (always { good with answers := [] }) := fun h =>
  absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl)) (by decide)

/-- An answer that stops at the first provider. -/
theorem first_only_not_complete : ¬ Complete (always good) := fun h =>
  absurd (always_each h (S := { placed := [need, sdk, fork] }) (s := need) (by decide)
    (about_need (by decide) rfl)) (by decide)

theorem backwards_not_sound :
    ¬ Sound (always { good with answers := [{ answer with key.support := [4, 0] }] }) := fun h =>
  absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl)) (by decide)

theorem other_rule_not_sound :
    ¬ Sound (always { good with answers := [{ answer with key.rule := "go.import-root" }] }) :=
  fun h =>
    absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl))
      (by decide)

theorem wrong_value_not_sound :
    ¬ Sound (always { good with answers := [{ answer with value := .occurrence 0 }] }) := fun h =>
  absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl)) (by decide)

theorem forgetful_not_exact :
    ¬ AssumptionsExact (always { good with answers := [{ answer with assumes := [] }] }) := by
  intro h
  have := always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl) _
    (List.mem_singleton_self _) ⟨Go.require, [need, sdk]⟩
    (mem_derivations.2 ⟨by decide, by simp [Go.table], by decide⟩) rfl
  simpa using (this (.extractor "go.module")).2 (by decide)

theorem confirmed_fork_not_honest : ¬ StatusHonest (always good) := fun h =>
  absurd (always_each h (S := { placed := [need, sdk, fork] }) (s := need) (by decide)
    (about_need (by decide) rfl)) (by decide)

theorem confirmed_gap_not_honest : ¬ StatusHonest (always good) := fun h =>
  absurd (always_each h (S := { small with skipped := [⟨"x", some "go.mod", none, none⟩] }) (s := need)
    (by decide) (about_need (by decide) rfl)) (by decide)

/-- Nor is doubt without a reason. -/
theorem doubt_not_honest :
    ¬ StatusHonest (always { good with answers := [{ answer with status := .inferred }] }) := fun h =>
  absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl)) (by decide)

theorem trusting_ai_not_honest :
    ¬ StatusHonest (always { good with
      answers := [{ answer with assumes := [.extractor "go.requirement", .ai "x"] }] }) := fun h =>
  absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl)) (by decide)

theorem silent_gap_not_exact : ¬ GapsExact (always good) := by
  intro h
  have := always_each h (S := { small with skipped := [⟨"x", none, none, none⟩] }) (s := need) (by decide)
    (about_need (by decide) rfl) (.file ⟨"x", none, none, none⟩)
  exact absurd (this.2 (by decide)) (by decide)

theorem invented_gap_not_exact : ¬ GapsExact (always { good with gaps := [.form 4] }) := by
  intro h
  have := always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl) (.form 4)
  exact absurd (this.1 (by decide)) (by decide)

theorem silent_stop_not_exact : ¬ StopsExact (always { good with answers := [] }) := by
  intro h
  have := always_each h (S := { placed := [need] }) (s := need) (by decide)
    (about_need (by decide) rfl) ⟨"go.require", [], [0], ["go.module"]⟩
  exact absurd (this.2 (by decide)) (by decide)

theorem doubled_answer_not_nodup : ¬ AnswersNodup (always { good with answers := [answer, answer] }) :=
  fun h =>
    absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl))
      (by decide)

theorem doubled_assumption_not_nodup :
    ¬ AssumptionsNodup (always { good with
      answers := [{ answer with assumes := [.extractor "a", .extractor "a"] }] }) := fun h =>
  absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl)) (by decide)

theorem doubled_gap_not_nodup :
    ¬ ReasonsNodup (always { good with gaps := [.form 4, .form 4] }) := fun h =>
  absurd (always_each h (S := small) (s := need) (by decide) (about_need (by decide) rfl)) (by decide)

theorem doubled_stop_not_nodup :
    ¬ ReasonsNodup (always { good with stops := [⟨"a", [], [0], []⟩, ⟨"a", [], [0], []⟩] }) :=
  fun h => absurd (always_each h (S := small) (s := need) (by decide)
    (about_need (by decide) rfl)) (by decide)

theorem doubled_open_item_not_nodup :
    ¬ ReasonsNodup (always { good with unlinked := [⟨[0], []⟩, ⟨[0], []⟩] }) :=
  fun h => absurd (always_each h (S := small) (s := need) (by decide)
    (about_need (by decide) rfl)) (by decide)

/-- `good` itself meets what the wrong ones break, so none of them fails for another reason. -/
theorem good_holds :
    (∀ a ∈ good.answers, ∃ d ∈ derivations Go.table small.placed .dependency need,
      d.key = a.key ∧ d.value = a.value ∧ d.origins = a.assumes) ∧
      (∀ d ∈ derivations Go.table small.placed .dependency need, ∃ a ∈ good.answers, a.key = d.key) ∧
      Supported Go.table small .dependency need ∧ gapsAt Go.table small .dependency need = [] ∧
      stopsAt Go.table small.placed .dependency need = [] ∧
      unlinkedAt Go.table small.placed .dependency need = [] := by
  decide

/-! ### Edges -/

def edge : Edge :=
  { requiringRepo := "web", providingRepo := "sdk", ident := ⟨"go-module", "x/sdk"⟩
    scope := .runtime, key := answer.key, assumes := answer.assumes, status := .confirmed
    through := [] }

theorem good_edge : edgeOf small.placed answer = some edge := by decide

/-- An edge keeps the doubt of its answer. -/
theorem inferred_edge :
    edgeOf small.placed { answer with status := .inferred } =
      some { edge with status := .inferred } := by
  decide

/-- An edge keeps the kind that its import names. -/
theorem import_edge_kind :
    (edgeOf web.placed { answer with key := ⟨"go.import-root", [], [1, 4]⟩ }).map (·.ident) =
      some ⟨"go-package", "x/sdk"⟩ := by
  decide

theorem edge_wrong_way_not_exact :
    ¬ EdgesExact (always good)
      fun _ _ => [{ edge with requiringRepo := "sdk", providingRepo := "web" }] := by
  intro h
  obtain ⟨f, hf, a, ha, he⟩ := (h Go.table small Go.table_ok (by decide) _).1
    (List.mem_singleton_self _)
  simp only [always, List.mem_singleton] at hf
  subst hf
  simp only [good, List.mem_singleton] at ha
  subst ha
  exact absurd he (by decide)

theorem no_edge_not_exact : ¬ EdgesExact (always good) fun _ _ => [] := by
  intro h
  exact absurd ((h Go.table small Go.table_ok (by decide) edge).2
    ⟨good, by simp [always], answer, by simp [good], by decide⟩) (by simp)

theorem doubled_edge_not_nodup :
    ¬ EdgesNodup fun _ _ => [edge, { edge with status := .inferred }] := fun h =>
  absurd (h Go.table small Go.table_ok (by decide)) (by decide)

/-! ### Impact -/

theorem binding_change_affects_reader {I : Impact} (h : ImpactCorrect I) :
    "web" ∈ I String { edge with through := ["deploy"] }.pairs "deploy" :=
  (h String _ "deploy" "web").2 (.single (by simp [Edge.pairs, edge]))

theorem silent_impact_not_correct : ¬ ImpactCorrect fun _ _ _ _ => [] := fun h =>
  absurd ((h String [("sdk", "web")] "sdk" "web").2 (.single (by simp))) (by simp)

theorem invented_impact_not_correct : ¬ ImpactCorrect fun _ _ _ x => [x] := fun h => by
  have h := (h String [] "a" "a").1 (by simp)
  cases h <;> simp_all

theorem doubled_impact_not_nodup : ¬ ImpactNodup fun _ _ _ x => [x, x] := fun h =>
  absurd (h Nat [] 0) (by simp)

/-! ## A chain through a binding

The rows that the scorer's fixtures and the mutants of the resolver need. They are for tests. -/

def direct : Rule where
  name  := "chain.direct"
  steps := [{ types := ["env.need"] },
    { types := ["env.have"], join := some fun c => c.head?.bind (·.ident) }]
  value := lastOccurrence

def bound : Rule where
  name  := "chain.bound"
  steps := [{ types := ["env.need"] },
    { types := ["env.bind"], join := some fun c => c.head?.bind (·.ident) },
    { types := ["svc.have"], join := some fun c => (c[1]?.bind (·.obs.field? "target")).map
        fun f => ⟨"svc", f.text⟩ }]
  value := lastOccurrence

def chainTable : Table where
  rules | .dependency => [direct, bound] | _ => []
  asks | .dependency, p => p.obs.type == "env.need" && p.ident.isSome | _, _ => false

theorem chainTable_ok : chainTable.Ok where
  rule_unique q := by cases q <;> simp [chainTable, direct, bound]
  rule_question q q' r hr r' hr' _ _ := by cases q <;> cases q' <;> simp_all [chainTable]
  rests_trans := by simp [chainTable]
  rests_irrefl := by simp [chainTable]
  gaps_named := by simp [chainTable]
  roles_right q := by cases q <;> simp [Table.paths, chainTable, direct, bound]
  dependency_ident s h := by simp only [chainTable, Bool.and_eq_true] at h; exact h.2
  dependency_value r hr := by
    simp only [chainTable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, by decide⟩

def needDb : Placed := obs 0 "web" "app.env" "env.need" [("key", "DB")] (some ⟨"env", "DB"⟩)

def bindDb (id : Nat) (repo : String) : Placed :=
  obs id repo "web.yaml" "env.bind" [("key", "DB"), ("target", "orders")] (some ⟨"env", "DB"⟩)

def orders : Placed := obs 2 "orders" "svc.yaml" "svc.have" [("name", "orders")] (some ⟨"svc", "orders"⟩)

theorem two_bindings :
    answersOf chainTable { placed := [needDb, bindDb 1 "deploy", orders, bindDb 3 "staging"] }
      .dependency needDb = [([0, 1, 2], .occurrence 2), ([0, 3, 2], .occurrence 2)] := by
  decide

def haveDb : Placed := obs 4 "legacy" "db.env" "env.have" [("key", "DB")] (some ⟨"env", "DB"⟩)

/-- A direct provider and a chain to another one are two answers, so neither is confirmed. -/
theorem direct_and_bound :
    let S : Scan := { placed := [needDb, bindDb 1 "deploy", orders, haveDb] }
    answersOf chainTable S .dependency needDb = [([0, 4], .occurrence 4), ([0, 1, 2], .occurrence 2)] ∧
      ¬ Supported chainTable S .dependency needDb := by
  decide

/-- Without its only binding the chain goes. With another one the provider stays. -/
theorem binding_withdrawn :
    let S : Scan := { placed := [needDb, bindDb 1 "deploy", orders, bindDb 3 "staging"] }
    answersOf chainTable (S.withdraw [1]) .dependency needDb = [([0, 3, 2], .occurrence 2)] ∧
      answersOf chainTable (S.withdraw [1, 3]) .dependency needDb = [] := by
  decide

/-- Two supports of one provider are one value. -/
theorem two_bindings_supported :
    Supported chainTable { placed := [needDb, bindDb 1 "deploy", orders, bindDb 3 "staging"] }
      .dependency needDb := by
  decide

theorem bound_edge_through :
    (edgeOf [needDb, bindDb 1 "deploy", orders]
      { answer with key := ⟨"chain.bound", [], [0, 1, 2]⟩ }).map (fun e => (e.providingRepo, e.through)) =
      some ("orders", ["deploy"]) := by
  decide

/-- A change in the provider or in the repository of the binding reaches the reader. -/
theorem bound_edge_pairs :
    (edgeOf [needDb, bindDb 1 "deploy", orders]
      { answer with key := ⟨"chain.bound", [], [0, 1, 2]⟩ }).map (·.pairs) =
      some [("orders", "web"), ("deploy", "web")] := by
  decide

/-- A binding with no target does not match a provider with no name. -/
theorem nothing_matches_nothing :
    answersOf chainTable
      { placed := [needDb, obs 1 "deploy" "web.yaml" "env.bind" [("key", "DB")] (some ⟨"env", "DB"⟩),
        { orders with ident := none }] } .dependency needDb = [] := by
  decide

/-! ### What each part of a step is for

A resolver that skips a part answers what the table refuses (`eval/mutants/cases`). A table that leaves
the part out does the same, with a resolver that is right. -/

/-- `chainTable` with other steps after the subject. -/
def chainWith (steps : List Step) : Table :=
  { chainTable with rules := fun
    | .dependency => [{ bound with steps := { types := ["env.need"] } :: steps }]
    | _ => [] }

def ofNeed (c : List Placed) : Option Identity := c.head?.bind (·.ident)

def ofTarget (c : List Placed) : Option Identity :=
  (c[1]?.bind (·.obs.field? "target")).map fun f => ⟨"svc", f.text⟩

theorem chainWith_bound (S : Scan) (s : Placed) :
    answersOf (chainWith [{ types := ["env.bind"], join := some ofNeed },
      { types := ["svc.have"], join := some ofTarget }]) S .dependency s =
      answersOf { chainTable with rules := fun | .dependency => [bound] | _ => [] } S .dependency s :=
  rfl

/-- A binding of another name says nothing about this one. -/
theorem binding_ident_needed :
    let S : Scan := { placed := [needDb, { bindDb 1 "deploy" with ident := some ⟨"env", "LOG"⟩ }, orders] }
    answersOf chainTable S .dependency needDb = [] ∧
      answersOf (chainWith [{ types := ["env.bind"] },
        { types := ["svc.have"], join := some ofTarget }]) S .dependency needDb =
        [([0, 1, 2], .occurrence 2)] := by
  decide

/-- Nor does a service that the binding does not name. -/
theorem binding_target_needed :
    let S : Scan := { placed := [needDb, bindDb 1 "deploy", { orders with ident := some ⟨"svc", "mail"⟩ }] }
    answersOf chainTable S .dependency needDb = [] ∧
      answersOf (chainWith [{ types := ["env.bind"], join := some ofNeed }, { types := ["svc.have"] }])
        S .dependency needDb = [([0, 1, 2], .occurrence 2)] := by
  decide

/-- Another reader of the name does not bind it. -/
theorem binding_type_needed :
    let S : Scan := { placed := [needDb, { bindDb 1 "deploy" with obs.type := "env.need" }, orders] }
    answersOf chainTable S .dependency needDb = [] ∧
      answersOf (chainWith [{ types := ["env.bind", "env.need"], join := some ofNeed },
        { types := ["svc.have"], join := some ofTarget }]) S .dependency needDb =
        [([0, 1, 2], .occurrence 2)] := by
  decide

/-- Nor does another reader of the service provide it. -/
theorem provider_type_needed :
    let S : Scan := { placed := [needDb, bindDb 1 "deploy", { orders with obs.type := "svc.call" }] }
    answersOf chainTable S .dependency needDb = [] ∧
      answersOf (chainWith [{ types := ["env.bind"], join := some ofNeed },
        { types := ["svc.have", "svc.call"], join := some ofTarget }]) S .dependency needDb =
        [([0, 1, 2], .occurrence 2)] := by
  decide

/-- The same text under another kind is another thing. -/
theorem ident_kind_needed :
    let S : Scan := { placed := [needDb, bindDb 1 "deploy", { orders with ident := some ⟨"npm", "orders"⟩ }] }
    answersOf chainTable S .dependency needDb = [] ∧
      answersOf (chainWith [{ types := ["env.bind"], join := some ofNeed },
        { types := ["svc.have"]
          ok := fun c p => p.ident.any fun i => (ofTarget c).any fun t => i.key == t.key }])
        S .dependency needDb = [([0, 1, 2], .occurrence 2)] := by
  decide

/-- An alias gives a name another one. `other` says that it is not the same. -/
def aliasWith (other : Placed → Bool) : Table :=
  { chainTable with rules := fun
    | .dependency => [{ bound with
        name := "chain.alias"
        steps := [{ types := ["env.need"] },
          { types := ["env.alias"], join := some ofNeed, ok := fun _ => other },
          { types := ["env.have"], join := some fun c => (c[1]?.bind (·.obs.field? "target")).map
              fun f => ⟨"env", f.text⟩ }] }]
    | _ => [] }

def aliasTable : Table := aliasWith fun p =>
  (p.obs.field? "target").all fun f => p.ident != some ⟨"env", f.text⟩

theorem aliasTable_ok : aliasTable.Ok where
  rule_unique q := by cases q <;> simp [aliasTable, aliasWith]
  rule_question q q' r hr r' hr' _ _ := by
    cases q <;> cases q' <;> simp_all [aliasTable, aliasWith]
  rests_trans := by simp [aliasTable, aliasWith, chainTable]
  rests_irrefl := by simp [aliasTable, aliasWith, chainTable]
  gaps_named := by simp [aliasTable, aliasWith, chainTable]
  roles_right q := by cases q <;> simp [Table.paths, aliasTable, aliasWith, chainTable, direct, bound]
  dependency_ident := chainTable_ok.dependency_ident
  dependency_value r hr := by
    simp only [aliasTable, aliasWith, List.mem_singleton] at hr
    rw [hr]; exact ⟨rfl, by decide⟩

def aliasDb (target : String) : Placed :=
  obs 1 "deploy" "web.yaml" "env.alias" [("key", "DB"), ("target", target)] (some ⟨"env", "DB"⟩)

/-- A name that stands for itself is no step on the way to a provider. -/
theorem self_binding_refused :
    let S : Scan := { placed := [needDb, aliasDb "DB", haveDb] }
    answersOf aliasTable S .dependency needDb = [] ∧
      answersOf (aliasWith fun _ => true) S .dependency needDb = [([0, 1, 4], .occurrence 4)] := by
  decide

/-- A resolver that takes the binding for the provider answers with the wrong ids. -/
theorem missing_link_not_sound :
    ¬ Sound (always { good with answers := [{ answer with key := ⟨"chain.bound", [], [0, 2]⟩ }] }) :=
  fun h =>
    absurd (h chainTable { placed := [needDb, bindDb 1 "deploy", orders] } .dependency chainTable_ok
      (by decide) _ (List.mem_singleton_self _) needDb (by exact ⟨by decide, rfl⟩)) (by decide)

/-! ## A trace -/

def field (c : List Placed) (i : Nat) (n : String) : Option String :=
  (c[i]?.bind (·.obs.field? n)).map (·.text)

def Has (p : Placed) (n : String) (t : Option String) : Bool :=
  t.isSome && (p.obs.field? n).map (·.text) == t

def fileOf (i : Nat) (c : List Placed) (repo path : String) : Bool :=
  c[i]?.any fun p => p.repo == repo && p.path == path

def traceGaps : List String := ["binding.unsupported", "registration.unsupported"]

/-- A step that no gap type of the trace can hide. -/
def plain (st : Step) : Step := { st with waived := traceGaps }

def callStep : Step := plain { types := ["call"] }

def clientStep : Step := plain
  { types := ["client"], near := fileOf 0
    ok := fun c p => Has p "function" (field c 0 "function") && Has p "name" (field c 0 "receiver") }

/-- The import in the file of observation `i` that its qualifier names. -/
def importStep (i : Nat) (pkg : List Placed → String → Bool := fun _ _ => true) : Step := plain
  { types := ["import"], near := fileOf i
    ok := fun c p => Has p "alias" (field c i "qualifier") &&
      ((p.obs.field? "package").any fun f => pkg c f.text) }

/-- The generated method of the package that the import `i` names. -/
def wireStep (i : Nat) : Step := plain
  { types := ["wire"]
    ok := fun c p => Has p "package" (field c i "package") && Has p "service" (field c 1 "service") &&
      Has p "method" (field c 0 "method") }

def rpcStep : Step := plain
  { types := ["rpc"], ok := fun c p => Has p "operation" (field c 3 "operation") }

def regStep (file : List Placed → String → Bool := fun _ _ => true) : Step where
  types  := ["registration"]
  near c _ path := file c path
  ok c p := p.role == .source && Has p "service" (field c 1 "service")
  gaps   := ["registration.unsupported"]
  gapOk c p := Has p "service" (field c 1 "service")
  waived := ["binding.unsupported"]

def handlerStep (reg : Nat) : Step := plain
  { types := ["handler"], near := fun c repo _ => c[reg]?.any (·.repo == repo)
    ok := fun c p => Has p "receiver" (field c reg "handler") && Has p "method" (field c 0 "method") }

def workloadStep (env : String) (name program : List Placed → Placed → Bool) : Step := plain
  { types := ["workload"], ok := fun c p => Has p "environment" (some env) && name c p && program c p }

def bindingStep (env : String) : Step where
  types  := ["binding"]
  ok c p := Has p "environment" (some env) && Has p "workload" (field c 3 "workload") &&
    Has p "key" (field c 2 "key")
  gaps   := ["binding.unsupported"]
  gapOk _ p := Has p "environment" (some env)
  waived := ["registration.unsupported"]

def connectionStep : Step := plain
  { types := ["connection"], near := fileOf 0
    ok := fun c p => Has p "function" (field c 0 "function") && Has p "name" (field c 1 "connection") }

def samePackage (i : Nat) (c : List Placed) (pkg : String) : Bool := field c i "package" == some pkg

def opSteps : List Step := [callStep, clientStep, importStep 1, wireStep 2]

def regSteps : List Step := opSteps ++ [regStep, importStep 4 (samePackage 3)]

def destSteps (env : String) : List Step :=
  [callStep, clientStep, connectionStep,
    workloadStep env (fun _ _ => true) fun c p => Has p "program" (c.head?.map (·.path)),
    bindingStep env]

def sourceSteps (env : String) : List Step :=
  destSteps env ++
    [workloadStep env (fun c p => Has p "workload" (field c 4 "to")) fun _ _ => true,
      importStep 1, wireStep 6, regStep fun c path => field c 5 "program" == some path,
      importStep 8 (samePackage 7), handlerStep 8]

def defName (c : List Placed) (reg : Nat) : String :=
  (field c reg "handler").getD "" ++ "." ++ (field c 0 "method").getD ""

/-- A registration for the called service must be linked, to that service or to another package's
service of the same name. -/
def regDebt : Debt where
  upto := opSteps ++ [regStep]
  ways := [[importStep 4 (samePackage 3)], [importStep 4 fun c pkg => !samePackage 3 c pkg]]

def defDebt : Debt where
  upto := regSteps
  ways := [[handlerStep 4]]

def trace : Table where
  rules
    | .operation => [⟨"trace.operation", [], opSteps, fun c => .operation ((field c 3 "operation").getD "")⟩]
    | .contract => [⟨"trace.contract", [], opSteps ++ [rpcStep],
        fun c => .operation ((field c 3 "operation").getD "")⟩]
    | .registrations => [⟨"trace.registrations", [], regSteps,
        fun c => .registration ((c[4]?.map (·.id)).getD 0) none⟩]
    | .definitions => [⟨"trace.definitions", [], regSteps ++ [handlerStep 4],
        fun c => .definition (defName c 4)⟩]
    | .destination env => [⟨"trace.destination", [env], destSteps env,
        fun c => .destination env ((field c 4 "to").getD "")⟩]
    | .source env => [⟨"trace.source", [env], sourceSteps env,
        fun c => .source ((field c 5 "program").getD "") (defName c 8)⟩]
    | _ => []
  asks
    | .dependency, _ | .provider _, _ => false
    | _, p => p.obs.type == "call" && p.role == .source
  restsOn
    | .operation => [.contract]
    | .registrations | .definitions => [.operation, .contract]
    | .source env => [.operation, .contract, .destination env]
    | _ => []
  debts
    | .registrations => [regDebt]
    | .definitions | .source _ => [regDebt, defDebt]
    | _ => []
  gapTypes := traceGaps

theorem trace_ok : trace.Ok where
  rule_unique q := by cases q <;> simp [trace]
  rule_question q q' r hr r' hr' hn hp := by
    cases q <;> cases q' <;> simp_all [trace]
  rests_trans q := by cases q <;> simp [trace]
  rests_irrefl q := by cases q <;> simp [trace]
  gaps_named q := by
    cases q <;> simp [trace, Table.paths, regDebt, defDebt, regSteps, opSteps, destSteps, sourceSteps,
      callStep, clientStep, importStep, wireStep, rpcStep, regStep, handlerStep, workloadStep,
      bindingStep, connectionStep, plain, traceGaps]
  roles_right q := by
    cases q <;> simp [trace, Table.paths, regDebt, defDebt, regSteps, opSteps, destSteps, sourceSteps,
      callStep, clientStep, importStep, wireStep, rpcStep, regStep, handlerStep, workloadStep,
      bindingStep, connectionStep, plain]
  dependency_ident s h := by simp [trace] at h
  dependency_value r hr := by simp [trace] at hr

/-! Two calls of one method in one function, two servers with one handler, and one stub. -/

def call (id : Nat) : Placed :=
  obs id "shop" "shop.go" "call" [("function", "f"), ("receiver", "c"), ("method", "Check")]

def client : Placed :=
  obs 2 "shop" "shop.go" "client"
    [("function", "f"), ("name", "c"), ("qualifier", "pb"), ("service", "Status"), ("connection", "n")]

def clientImport : Placed := obs 3 "shop" "shop.go" "import" [("alias", "pb"), ("package", "gen")]

def wire : Placed :=
  obs 4 "api" "gen.go" "wire"
    [("package", "gen"), ("service", "Status"), ("method", "Check"), ("operation", "/S/Check")]
    none false .generated

def rpc : Placed := obs 5 "api" "s.proto" "rpc" [("operation", "/S/Check")]

def reg (id : Nat) (path : String) : Placed :=
  obs id "srv" path "registration" [("qualifier", "pb"), ("service", "Status"), ("handler", "H")]

def regImport (id : Nat) (path : String) : Placed :=
  obs id "srv" path "import" [("alias", "pb"), ("package", "gen")]

def handler : Placed := obs 10 "srv" "h.go" "handler" [("receiver", "H"), ("method", "Check")]

def connection : Placed := obs 11 "shop" "shop.go" "connection" [("function", "f"), ("name", "n"), ("key", "K")]

def workload (id : Nat) (env name program : String) : Placed :=
  obs id "deploy" env "workload" [("environment", env), ("workload", name), ("program", program)]

def binding (id : Nat) (env target : String) : Placed :=
  obs id "deploy" env "binding" [("environment", env), ("workload", "shop"), ("key", "K"), ("to", target)]

def base : List Placed :=
  [call 0, call 1, client, clientImport, wire, rpc, reg 6 "north.go", regImport 7 "north.go",
    reg 8 "south.go", regImport 9 "south.go", handler, connection,
    workload 12 "prod" "shop" "shop.go", workload 13 "prod" "north" "north.go", binding 14 "prod" "north",
    workload 15 "test" "shop" "shop.go", workload 16 "test" "south" "south.go", binding 17 "test" "south"]

def without (is : List Nat) (ps : List Placed := base) : Scan := Scan.withdraw is { placed := ps }

/-- Two calls keep their own answers, though every name in them is the same. -/
theorem two_calls :
    answersOf trace ⟨base, [], []⟩ .operation (call 0) = [([0, 2, 3, 4], .operation "/S/Check")] ∧
      answersOf trace ⟨base, [], []⟩ .operation (call 1) = [([1, 2, 3, 4], .operation "/S/Check")] := by
  decide

theorem base_answers :
    answersOf trace ⟨base, [], []⟩ .registrations (call 0) =
        [([0, 2, 3, 4, 6, 7], .registration 6 none), ([0, 2, 3, 4, 8, 9], .registration 8 none)] ∧
      answersOf trace ⟨base, [], []⟩ (.source "prod") (call 0) =
        [([0, 2, 11, 12, 14, 13, 3, 4, 6, 7, 10], .source "north.go" "H.Check")] ∧
      answersOf trace ⟨base, [], []⟩ (.source "test") (call 0) =
        [([0, 2, 11, 15, 17, 16, 3, 4, 8, 9, 10], .source "south.go" "H.Check")] ∧
      answersOf trace ⟨base, [], []⟩ (.source "dev") (call 0) = [] := by
  decide

/-- Two registrations are two values, and the one handler and the configured source stay supported. -/
theorem base_status :
    ¬ Supported trace ⟨base, [], []⟩ .registrations (call 0) ∧
      ∀ q ∈ [.operation, .contract, .definitions, .destination "prod", .source "prod"],
        Supported trace ⟨base, [], []⟩ q (call 0) := by
  decide

/-- A test double registers nothing. -/
theorem test_double_ignored :
    answersOf trace ⟨base ++ [{ reg 20 "x_test.go" with role := .test }, regImport 21 "x_test.go"], [], []⟩
      .registrations (call 0) = answersOf trace ⟨base, [], []⟩ .registrations (call 0) := by
  decide

/-! ### Targets -/

/-- A second target without source: the source has one value, and is not supported. -/
def conflict : List Placed := base ++ [binding 20 "prod" "west"]

theorem conflicting_target :
    (answersOf trace ⟨conflict, [], []⟩ (.source "prod") (call 0)).length = 1 ∧
      ¬ Supported trace ⟨conflict, [], []⟩ (.destination "prod") (call 0) ∧
      ¬ Supported trace ⟨conflict, [], []⟩ (.source "prod") (call 0) := by
  decide

/-- Two bindings to one target are two supports. Each can go, and the target stays until both do. -/
theorem withdrawn_support :
    let two := base ++ [binding 20 "prod" "north"]
    answersOf trace ⟨two, [], []⟩ (.destination "prod") (call 0) =
        [([0, 2, 11, 12, 14], .destination "prod" "north"),
          ([0, 2, 11, 12, 20], .destination "prod" "north")] ∧
      answersOf trace (without [14] two) (.destination "prod") (call 0) =
        [([0, 2, 11, 12, 20], .destination "prod" "north")] ∧
      Supported trace (without [14] two) (.source "prod") (call 0) ∧
      answersOf trace (without [14, 20] two) (.destination "prod") (call 0) = [] := by
  decide

/-! ### What an answer rests on -/

/-- The table with one relation of `restsOn` taken out. -/
def unrest (q q' : Question) (T : Table) : Table :=
  { T with restsOn := fun x => if x = q then (T.restsOn x).erase q' else T.restsOn x }

/-- Without the `.proto` file no answer about the call is supported, but for its target. Take out any
one relation on `contract` and that question looks sure again. -/
theorem contract_missing :
    let S := without [5]
    (∀ q ∈ [.operation, .definitions, .source "prod"], ¬ Supported trace S q (call 0) ∧
        Supported (unrest q .contract trace) S q (call 0)) ∧
      Supported trace S (.destination "prod") (call 0) := by
  decide

/-- With one registration, the same holds for `registrations`. -/
theorem contract_missing_registrations :
    let S := without [5, 8]
    ¬ Supported trace S .registrations (call 0) ∧
      Supported (unrest .registrations .contract trace) S .registrations (call 0) := by
  decide

/-- An AI's word for the declaration does not settle it. -/
theorem contract_from_ai :
    ¬ Supported trace
      ⟨base.map fun p => if p.id = 5 then { p with origin := .ai "x" } else p, [], []⟩
      .operation (call 0) := by
  decide

/-- One declaration that is free of AI is enough, whatever an AI adds with the same value. -/
theorem contract_beside_ai :
    Supported trace ⟨base ++ [{ rpc with id := 20, origin := .ai "x" }], [], []⟩
      .operation (call 0) := by
  decide

theorem target_relation_needed :
    Supported (unrest (.source "prod") (.destination "prod") trace) ⟨conflict, [], []⟩
      (.source "prod") (call 0) := by
  decide

/-- Two stubs of one service disagree on the wire name, and nothing declares the second name. So
`contract` still looks settled, one package serves both, and each registration looks alone. Only the
relation on `operation` shows the doubt. -/
def twoWires : List Placed :=
  base ++ [obs 20 "api" "gen2.go" "wire"
    [("package", "gen"), ("service", "Status"), ("method", "Check"), ("operation", "/T/Check")]
    none false .generated]

theorem operation_relation_needed :
    let S := without [8] twoWires
    ∀ q ∈ [.registrations, .definitions, .source "prod"],
      ¬ Supported trace S q (call 0) ∧
        Supported (unrest q .operation trace) S q (call 0) := by
  decide

/-! ### Open items -/

/-- The table without its debts. -/
def debtless : Table := { trace with debts := fun _ => [] }

/-- The import that links South is gone. South must not vanish: the open item says what it lacked,
and keeps the handler and the source open too. Without debts all three look sure. -/
theorem unlinked_registration :
    let S := without [9]
    unlinkedAt trace S.placed .registrations (call 0) = [⟨[0, 2, 3, 4, 8], ["import"]⟩] ∧
      ∀ q ∈ [.registrations, .definitions, .source "prod"],
        (answersOf trace S q (call 0)).length = 1 ∧ ¬ Supported trace S q (call 0) ∧
          Supported debtless S q (call 0) := by
  decide

/-- A registration of another package's service of that name takes the second way, so it is closed. -/
theorem other_service_closed :
    let S : Scan := ⟨(without [9]).placed ++
      [obs 20 "srv" "south.go" "import" [("alias", "pb"), ("package", "other")]], [], []⟩
    unlinkedAt trace S.placed .registrations (call 0) = [] ∧
      Supported trace S .registrations (call 0) := by
  decide

/-- An AI cannot rule a registration out. Its word closes nothing, so the item stays open. -/
theorem ai_closes_nothing :
    let S : Scan := ⟨(without [9]).placed ++ [{ obs 20 "srv" "south.go" "import"
      [("alias", "pb"), ("package", "other")] with origin := .ai "x" }], [], []⟩
    unlinkedAt trace S.placed .registrations (call 0) = [⟨[0, 2, 3, 4, 8], ["import"]⟩] ∧
      ¬ Supported trace S .registrations (call 0) := by
  decide

/-- A registration that only an AI saw still opens an item. -/
theorem ai_opens_item :
    let S : Scan := ⟨(without [8]).placed ++ [{ reg 20 "x.go" with origin := .ai "x" }], [], []⟩
    unlinkedAt trace S.placed .registrations (call 0) = [⟨[0, 2, 3, 4, 20], ["import"]⟩] := by
  decide

/-- A linked registration whose handler is not found keeps `definitions` open, not `registrations`. -/
theorem missing_handler :
    let S := without [8, 10]
    unlinkedAt trace S.placed .registrations (call 0) = [] ∧
      unlinkedAt trace S.placed .definitions (call 0) = [⟨[0, 2, 3, 4, 6, 7], ["handler"]⟩] := by
  decide

theorem silent_debt_not_exact : ¬ UnlinkedExact (always good) := by
  intro h
  have := h trace (without [9]) .registrations trace_ok (by decide) good (List.mem_singleton_self _)
    (call 0) ⟨by decide, rfl⟩ ⟨[0, 2, 3, 4, 8], ["import"]⟩
  exact absurd (this.2 (by decide)) (by decide)

/-! ### Gaps -/

/-- A skipped file matters only to a chain that could have gone on in it. Skipping a
server's file leaves the operation and the target alone. -/
theorem skipped_server :
    let S : Scan := { without [8, 9] with
      skipped := [⟨"srv", some "south.go", some ["registration", "import"], none⟩] }
    (∀ q ∈ [.registrations, .definitions], ¬ Supported trace S q (call 0)) ∧
      Supported trace S .operation (call 0) ∧ Supported trace S (.destination "prod") (call 0) := by
  decide

/-- An unsupported binding of the asked environment reaches the target, from any file. One of another
environment does not. -/
def badBinding (env : String) : Placed :=
  obs 20 "deploy" "alias.yaml" "binding.unsupported" [("environment", env)] none true

theorem unsupported_binding :
    gapsAt trace ⟨base ++ [badBinding "prod"], [], []⟩ (.destination "prod") (call 0) = [.form 20] ∧
      gapsAt trace ⟨base ++ [badBinding "test"], [], []⟩ (.destination "prod") (call 0) = [] ∧
      ¬ Supported trace ⟨base ++ [badBinding "prod"], [], []⟩ (.source "prod") (call 0) := by
  decide

/-- An unsupported registration counts for its own service only, even in one file. -/
theorem unsupported_registration :
    let bad (svc : String) := obs 20 "srv" "north.go" "registration.unsupported" [("service", svc)] none true
    gapsAt trace ⟨base ++ [bad "Status"], [], []⟩ .registrations (call 0) = [.form 20] ∧
      gapsAt trace ⟨base ++ [bad "Orders"], [], []⟩ .registrations (call 0) = [] := by
  decide

/-- A gap can hide a registration that would open an item. No rule of this table reads that far, and
the debt's own chain does. -/
theorem gap_reaches_debt :
    let T : Table := { trace with rules := fun _ => [] }
    gapsAt T ⟨base ++ [obs 20 "srv" "x.go" "registration.unsupported" [("service", "Status")] none true],
      [], []⟩ .registrations (call 0) = [.form 20] := by
  decide

/-- What a question rests on is settled only when no gap reaches it and it has no open item. Here
`contract` rests on `registrations`, which has one answer throughout. -/
theorem settled_needs_clear :
    let T : Table := { trace with restsOn := fun q => if q = .contract then [.registrations] else [] }
    let one := without [8]
    let bad := obs 20 "srv" "x.go" "registration.unsupported" [("service", "Status")] none true
    Supported T one .contract (call 0) ∧
      ¬ Supported T { one with placed := one.placed ++ [bad] } .contract (call 0) ∧
      ¬ Supported T (without [9]) .contract (call 0) := by
  decide

/-- A step that looks only in the file of the call, with a gap that can be anywhere. -/
def nearTable : Table where
  rules
    | .operation => [⟨"near", [], [{ types := ["call"] },
        { types := ["b"], near := fileOf 0, gaps := ["b.unsupported"], gapOk := fun _ _ => true }],
        fun _ => .operation "x"⟩]
    | _ => []
  asks
    | .operation, p => p.obs.type == "call"
    | _, _ => false
  gapTypes := ["b.unsupported"]

/-- A gap in another file counts, and so does another file that was skipped and could hold one. A
skipped file that could hold only the step itself counts where the step looks. -/
theorem skipped_as_unsure_as_read :
    let b := obs 20 "shop" "shop.go" "b" []
    let bad := obs 21 "x" "y" "b.unsupported" [] none true
    let skip (path : String) (ts : Option (List String)) : Scan :=
      ⟨[call 0, b], [⟨"shop", some path, ts, none⟩], []⟩
    Supported nearTable ⟨[call 0, b], [], []⟩ .operation (call 0) ∧
      ¬ Supported nearTable ⟨[call 0, b, bad], [], []⟩ .operation (call 0) ∧
      ¬ Supported nearTable (skip "y" (some ["b.unsupported"])) .operation (call 0) ∧
      ¬ Supported nearTable (skip "y" none) .operation (call 0) ∧
      Supported nearTable (skip "y" (some ["b"])) .operation (call 0) ∧
      ¬ Supported nearTable (skip "shop.go" (some ["b"])) .operation (call 0) := by
  decide

/-- A step can say where its gaps are, for one that was read and for one in a skipped file alike. -/
theorem gap_near :
    let near : Table := { nearTable with rules := fun q => (nearTable.rules q).map fun r =>
      { r with steps := r.steps.map fun st => { st with gapNear := fileOf 0 } } }
    let b := obs 20 "shop" "shop.go" "b" []
    let bad (path : String) := obs 21 "shop" path "b.unsupported" [] none true
    let skip (path : String) : Scan := ⟨[call 0, b], [⟨"shop", some path, some ["b.unsupported"], none⟩], []⟩
    Supported near ⟨[call 0, b, bad "y"], [], []⟩ .operation (call 0) ∧
      ¬ Supported near ⟨[call 0, b, bad "shop.go"], [], []⟩ .operation (call 0) ∧
      Supported near (skip "y") .operation (call 0) ∧
      ¬ Supported near (skip "shop.go") .operation (call 0) ∧
      ¬ Supported near ⟨[call 0, b], [⟨"shop", none, none, none⟩], []⟩ .operation (call 0) := by
  decide

/-- What the gaps of the trace can hide. -/
def TraceHides (g h : Placed) : Prop :=
  (g.obs.type = "registration.unsupported" ∧ h.obs.type = "registration" ∧
      g.obs.field? "service" = h.obs.field? "service") ∨
    (g.obs.type = "binding.unsupported" ∧ h.obs.type = "binding" ∧
      g.obs.field? "environment" = h.obs.field? "environment")

/-- So `gaps_sufficient` applies to the trace. -/
theorem trace_covers : trace.Covers TraceHides := by
  have key : ∀ q, ∀ steps ∈ trace.paths q, ∀ st ∈ steps,
      (st.types.contains "registration" = false ∨ ∃ f, st = regStep f) ∧
        (st.types.contains "binding" = false ∨ ∃ e, st = bindingStep e) := by
    intro q steps hs st hst
    cases q <;> simp only [trace, Table.paths, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
    rcases hs with rfl | rfl | rfl <;>
    simp only [regDebt, defDebt, regSteps, opSteps, destSteps, sourceSteps, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst <;>
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨.inl rfl, .inl rfl⟩
      | exact ⟨.inr ⟨_, rfl⟩, .inl rfl⟩
      | exact ⟨.inl rfl, .inr ⟨_, rfl⟩⟩
  intro q steps hs st hst c g h hg hh ht
  obtain ⟨hr, hb⟩ := key q steps hs st (List.mem_of_mem_tail hst)
  rcases hh with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases hr with hr | ⟨f, rfl⟩
    · rw [← h2] at hr
      simp only [Step.takes, hr, Bool.and_false, Bool.false_and, Bool.false_eq_true] at ht
    · simp_all [Step.takes, Step.gapped, regStep, Has]
  · rcases hb with hb | ⟨e, rfl⟩
    · rw [← h2] at hb
      simp only [Step.takes, hb, Bool.and_false, Bool.false_and, Bool.false_eq_true] at ht
    · simp_all [Step.takes, Step.gapped, bindingStep, Has]

/-- `nearTable`, but its step turns every gap down. -/
def deafTable : Table where
  rules
    | .operation => [⟨"near", [], [{ types := ["call"] },
        { types := ["b"], gaps := ["b.unsupported"], gapOk := fun _ _ => false }],
        fun _ => .operation "x"⟩]
    | _ => []
  asks := nearTable.asks
  gapTypes := ["b.unsupported"]

/-- `Table.Ok` does not check `gapOk`. `Table.Covers` does. -/
theorem deaf_step_not_covered :
    ¬ deafTable.Covers fun g h => g.obs.type = "b.unsupported" ∧ h.obs.type = "b" := by
  intro h
  have := h .operation _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) [call 0]
    (obs 21 "x" "y" "b.unsupported" [] none true) (obs 20 "shop" "shop.go" "b" []) rfl ⟨rfl, rfl⟩
    (by decide)
  exact absurd this (by decide)

/-! ### Tables that are not well formed -/

theorem unnamed_gap_not_ok : ¬ ({ nearTable with gapTypes := ["other"] }).Ok := fun h =>
  absurd (h.gaps_named .operation) (by decide)

theorem rests_on_itself_not_ok : ¬ ({ nearTable with restsOn := fun q => [q] }).Ok := fun h =>
  h.rests_irrefl .operation (by simp)

/-- `definitions` rests on `operation`, and so on what `operation` rests on. The list must say so. -/
theorem short_list_not_ok : ¬ (unrest .definitions .contract trace).Ok := fun h =>
  absurd (h.rests_trans .definitions .operation (by decide) .contract (by decide)) (by decide)

def selfTable : Table where
  rules | .dependency => [⟨"self", [], [{ types := ["go.requirement"] }], lastOccurrence⟩] | _ => []
  asks | .dependency, p => p.obs.type == "go.requirement" && p.ident.isSome | _, _ => false

/-- Its edges would go from a repository to itself for want of a provider. -/
theorem one_step_dependency_not_ok : ¬ selfTable.Ok := fun h =>
  absurd (h.dependency_value _ (List.mem_singleton_self _)).2 (by decide)

end Mitos.Rules.Examples
