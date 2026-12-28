module

public import Mitos.Core.Query.Check
public import Mitos.Core.Snapshot.Scan
public import Mitos.Core.Spec.Rules.Theorems

@[expose] public section

/-!
# The rules behind an answer, and what they owe

A result states some facts about its questions itself: what each rests on, which kind of value it
has, and which observations an answer joins (`Query.Result.Ok`). `Rules.Table.Ok` asks for none of
them. A table that says otherwise makes answers that no well-formed result can hold, so `View.Ok`
states them once, for the models of each table to prove.
-/

namespace Mitos.Respond

open Run (Placed)
open Query (Topic InEnv)
open Rules (Table Question Derivation Scan ids derivations)

/-- A rule table, and what it does not say and an answer needs. -/
structure View where
  /-- The rules can read the trusted parts of the snapshot, such as a build context. -/
  table : Snapshot → Table
  /-- The types that a scan must look for, or it can answer nothing (`Covered`). `View.Ok` asks for
  each type that the rules read or are asked about. It allows more, which refuses more scans. -/
  needs : List String
  /-- The steps from an import of a file to a method of a generated client in the package that it names. They
  answer no question. A trace that finds no call uses them to say which calls it could have missed. -/
  clients : Snapshot → List Rules.Step := fun _ => []

/-- An extractor of the snapshot looks for each type that the view needs. This compares names alone.
Whether an extractor says that a type is an unsupported form is for the review of its model. -/
def Covered (v : View) (s : Snapshot) : Prop :=
  ∀ ty ∈ v.needs, ∃ x ∈ s.extractors, ∃ t ∈ x.types, t.name = ty

instance (v : View) (s : Snapshot) : Decidable (Covered v s) := by unfold Covered; infer_instance

/-- The environment that an observation names, by one rule for every type: the text of its field
`environment`. An unsupported form can name one too. -/
def envOf? (p : Placed) : Option String := (p.obs.field? "environment").map (·.text)

/-- The question of the rules behind a topic. Two topics have none while no environment is given. -/
def question : Topic → Option String → Option Question
  | .dependency, _    => some .dependency
  | .operation, _     => some .operation
  | .contract, _      => some .contract
  | .registrations, _ => some .registrations
  | .definitions, _   => some .definitions
  | .destination, e   => e.map .destination
  | .source, e        => e.map .source

/-- `d` answers `t` about `p`. -/
def Gives (T : Table) (S : Scan) (t : Topic) (env : Option String) (p : Placed) (d : Derivation) :
    Prop :=
  ∃ q ∈ question t env, d ∈ derivations T S.placed q p

/-- What a view owes for the answers of one snapshot. A scan here is any that the rules can be given,
since a trace cuts its scan to the scopes that count. -/
structure View.Ok (v : View) (s : Snapshot) : Prop where
  table : (v.table s).Ok
  /-- A question is about types that the view needs, and never about an unsupported form. -/
  subjects : ∀ t env, ∀ q ∈ question t env, ∀ p, (v.table s).asks q p = true →
    p.gap = false ∧ p.obs.type ∈ v.needs
  /-- What any question of a trace is about, `operation` is about too. So the position of a trace
  finds it. -/
  sites : ∀ t env, t ≠ .dependency → ∀ q ∈ question t env, ∀ p, (v.table s).asks q p = true →
    (v.table s).asks .operation p = true
  /-- The rules read no other type. -/
  needs : ∀ q, ∀ st ∈ ((v.table s).paths q).flatten ++ ((v.table s).debts q).flatMap (·.ways.flatten),
    ∀ ty ∈ st.types ++ st.gaps, ty ∈ v.needs
  /-- Nor do the steps to a client, so a scan that is answered has looked for each. -/
  clients : ∀ st ∈ v.clients s, ∀ ty ∈ st.types, ty ∈ v.needs
  /-- The table and `Topic.restsOn` agree. `registrations` and `definitions` count through their open
  items alone, which `debts` hands on. -/
  rests : ∀ t env, ∀ q ∈ question t env, (∃ p, (v.table s).asks q p = true) →
    ∀ q', q' ∈ (v.table s).restsOn q ↔
      ∃ t' ∈ t.restsOn, t' ≠ .registrations ∧ t' ≠ .definitions ∧ question t' env = some q'
  debts : ∀ env, (v.table s).debts .registrations ⊆ (v.table s).debts .definitions ∧
    ∀ q ∈ question .source env, (v.table s).debts .definitions ⊆ (v.table s).debts q
  /-- Each value is of its question's kind and within its support. -/
  values : ∀ S : Scan, S.WellFormed → ∀ t env p d, Gives (v.table s) S t env p d →
    t.takes d.value = true ∧ InEnv env d.value ∧ Query.Value.In (ids d.chain) d.value
  /-- An answer for an environment names it, and so does an observation of the scan. -/
  named : ∀ S : Scan, S.WellFormed → ∀ t e p d, t.takesEnv = true →
    Gives (v.table s) S t (some e) p d → e ∈ d.rule.param ∧ ∃ x ∈ S.placed, envOf? x = some e
  /-- An occurrence is registered with one program, or always with none. -/
  program : ∀ S : Scan, S.WellFormed → ∀ p d d' i x x',
    Gives (v.table s) S .registrations none p d → Gives (v.table s) S .registrations none p d' →
    d.value = .registration i x → d'.value = .registration i x' → x = x'
  /-- A contract declares an operation that is answered too. -/
  contract : ∀ S : Scan, S.WellFormed → ∀ p d, Gives (v.table s) S .contract none p d →
    ∃ d', Gives (v.table s) S .operation none p d' ∧ d'.value = d.value
  /-- A definition is reached through one of the registrations. -/
  definition : ∀ S : Scan, S.WellFormed → ∀ p d, Gives (v.table s) S .definitions none p d →
    ∃ d' i x, Gives (v.table s) S .registrations none p d' ∧ d'.value = .registration i x ∧
      i ∈ ids d.chain
  /-- A source joins a definition, a registration that names no other program, and a whole support of
  a target. -/
  source : ∀ S : Scan, S.WellFormed → ∀ env p d g n, Gives (v.table s) S .source env p d →
    d.value = .source g n →
    (∃ d', Gives (v.table s) S .definitions none p d' ∧ d'.value = .definition n) ∧
    (∃ d' i x, Gives (v.table s) S .registrations none p d' ∧ d'.value = .registration i x ∧
      i ∈ ids d.chain ∧ ∀ y ∈ x, y = g) ∧
    ∃ d', Gives (v.table s) S .destination env p d' ∧ ids d'.chain ⊆ ids d.chain

end Mitos.Respond
