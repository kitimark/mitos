module

public import Mitos.Core.Spec.Rules.Evidence
public import Mitos.Core.Spec.Rules.Examples
public import Mitos.Core.Spec.Run.Examples

@[expose] public section

/-! Examples of `Mitos.Core.Spec.Rules.Evidence`: a chain through a binding, read from three files, and
the edges and chains that are not its evidence. -/

namespace Mitos.Rules.Evidence.Examples

open Run (Placed Reading admit Admitted)
open Run.Examples (place_of_admitted)
open Rules.Examples

def typed (type : String) (fields : List String) (kind : String) : ObsType :=
  { name := type, scope := .runtime, site := fields.headD ""
    shapes := [⟨fields, some ⟨kind, [.field (fields.headD "")]⟩⟩] }

def readings : List Reading :=
  [ { repo := "web", rev := "a", path := "app.env", text := "DB", origin := .extractor "env"
      role := .source, types := [typed "env.need" ["key"] "env"]
      mark := ⟨"env.need", [("key", ⟨0, 2⟩)]⟩ },
    { repo := "deploy", rev := "c", path := "web.yaml", text := "DB orders"
      origin := .humanDeclaredOutsideSource "deploy/web.yaml"
      role := .source, types := [typed "env.bind" ["key", "target"] "env"]
      mark := ⟨"env.bind", [("key", ⟨0, 2⟩), ("target", ⟨3, 6⟩)]⟩ },
    { repo := "orders", rev := "d", path := "svc.yaml", text := "orders", origin := .extractor "svc"
      role := .source, types := [typed "svc.have" ["name"] "svc"]
      mark := ⟨"svc.have", [("name", ⟨0, 6⟩)]⟩ } ]

def needP : Placed :=
  { id := 0, repo := "web", rev := "a", path := "app.env", origin := .extractor "env", role := .source
    scope := .runtime, gap := false, ident := some ⟨"env", "DB"⟩, site := ⟨0, 2⟩
    obs := ⟨"env.need", [⟨"key", ⟨0, 2⟩, "DB"⟩]⟩ }

def bindP : Placed :=
  { id := 1, repo := "deploy", rev := "c", path := "web.yaml"
    origin := .humanDeclaredOutsideSource "deploy/web.yaml", role := .source, scope := .runtime
    gap := false, ident := some ⟨"env", "DB"⟩, site := ⟨0, 2⟩
    obs := ⟨"env.bind", [⟨"key", ⟨0, 2⟩, "DB"⟩, ⟨"target", ⟨3, 6⟩, "orders"⟩]⟩ }

def provP : Placed :=
  { id := 2, repo := "orders", rev := "d", path := "svc.yaml", origin := .extractor "svc"
    role := .source, scope := .runtime, gap := false, ident := some ⟨"svc", "orders"⟩, site := ⟨0, 6⟩
    obs := ⟨"svc.have", [⟨"name", ⟨0, 6⟩, "orders"⟩]⟩ }

def chain : List Placed := [needP, bindP, provP]

theorem admit_chain : admit readings = chain := by decide

def chainEdge : Edge :=
  { requiringRepo := "web", providingRepo := "orders", ident := ⟨"env", "DB"⟩, scope := .runtime
    key := ⟨"chain.bound", [], [0, 1, 2]⟩, assumes := chain.map (·.origin), status := .confirmed
    through := ["deploy"] }

/-- The ids of the edge give its chain back. -/
theorem chain_evidence : evidence chain [chainEdge] = [⟨chainEdge, chain⟩] := by decide

theorem chain_evidenced : EveryEdgeEvidenced chainTable readings chain [⟨chainEdge, chain⟩] := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  exact ⟨by unfold Evidence.Derived; exact ⟨⟨needP, by decide, ⟨bound, chain⟩,
    mem_derivations.2 ⟨by decide, by simp [chainTable], by decide⟩, rfl, rfl⟩, by decide⟩,
    admit_chain ▸ Run.admit_admitted readings⟩

/-- Whatever the correct programs are, the evidence of this scan is that chain. -/
theorem correct_evidence {P : Programs} (h : Correct P) :
    ∀ x ∈ evidence chain (P.edges chainTable { placed := chain }),
      x.chain = chain ∧ x.edge.key = chainEdge.key ∧ x.edge.repoKey = chainEdge.repoKey ∧
        x.edge.through = ["deploy"] := by
  intro x hx
  obtain ⟨⟨s, hs, d, hd, hc, hk⟩, hsh⟩ :=
    h.mem_evidence (S := { placed := chain }) chainTable_ok (by decide) hx
  have key : ∀ s ∈ chain, ∀ d ∈ derivations chainTable chain .dependency s,
      d.chain = chain ∧ d.key = chainEdge.key := by decide
  obtain ⟨hc', hk'⟩ := key s hs d hd
  rw [← hc, hc'] at hsh ⊢
  exact ⟨rfl, hk.symm.trans hk', hsh.repoKey_eq (e' := chainEdge) (by decide), hsh.2.2⟩

/-! ## What is no evidence -/

theorem chain_of_evidenced {ps : List Placed} {x : Evidence}
    (h : EveryEdgeEvidenced chainTable readings ps [x]) :
    (∃ s ∈ ps, ∃ d ∈ derivations chainTable ps .dependency s,
      d.chain = x.chain ∧ d.key = x.edge.key) ∧ x.edge.Shows x.chain ∧
      ∀ p ∈ x.chain, (readings[p.id]?.bind (·.place p.id)) = some p :=
  have ⟨⟨hd, hs⟩, ha⟩ := h x (List.mem_singleton_self _)
  ⟨hd, hs, fun _ hp => place_of_admitted ha hp⟩

theorem forged_chain_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings [needP, { bindP with path := "web.yml" }, provP]
      [⟨chainEdge, [needP, { bindP with path := "web.yml" }, provP]⟩] := fun h =>
  absurd (chain_of_evidenced h).2.2 (by decide)

theorem reversed_chain_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings chain
      [⟨{ chainEdge with requiringRepo := "orders", providingRepo := "web"
                         ident := ⟨"svc", "orders"⟩, key.support := [2, 1, 0] },
        [provP, bindP, needP]⟩] := fun h =>
  absurd (chain_of_evidenced h).1 (by decide)

theorem forged_key_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings chain
      [⟨{ chainEdge with key.support := [0, 2, 1] }, chain⟩] := fun h =>
  absurd (chain_of_evidenced h).1 (by decide)

theorem forged_rule_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings chain
      [⟨{ chainEdge with key.rule := "chain.direct" }, chain⟩] := fun h =>
  absurd (chain_of_evidenced h).1 (by decide)

theorem forged_repos_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings chain
      [⟨{ chainEdge with requiringRepo := "other" }, chain⟩] := fun h =>
  absurd (chain_of_evidenced h).2.1 (by decide)

theorem forged_provider_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings chain
      [⟨{ chainEdge with providingRepo := "other" }, chain⟩] := fun h =>
  absurd (chain_of_evidenced h).2.1 (by decide)

theorem forged_through_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings chain
      [⟨{ chainEdge with through := ["x"] }, chain⟩] := fun h =>
  absurd (chain_of_evidenced h).2.1 (by decide)

theorem moved_requirement_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings [{ needP with path := "app.env.bak" }, bindP, provP]
      [⟨chainEdge, [{ needP with path := "app.env.bak" }, bindP, provP]⟩] := fun h =>
  absurd (chain_of_evidenced h).2.2 (by decide)

theorem moved_provision_not_evidenced :
    ¬ EveryEdgeEvidenced chainTable readings [needP, bindP, { provP with path := "svc.yml" }]
      [⟨chainEdge, [needP, bindP, { provP with path := "svc.yml" }]⟩] := fun h =>
  absurd (chain_of_evidenced h).2.2 (by decide)

/-- An edge whose ids are not all in the scan has no evidence, so it cannot pass for one that has. -/
theorem missing_id_no_evidence :
    evidence chain [{ chainEdge with key.support := [0, 1, 7] }] = [] := by decide

/-! ## Gaps -/

/-- No step takes a gap, should one ever carry a key. -/
theorem gap_not_taken (st : Step) (c : List Placed) {p : Placed} (h : p.gap = true) :
    st.takes c p = false := by
  simp [Step.takes, h]

theorem keyed_gap_no_provider :
    answersOf chainTable { placed := [needP, bindP, { provP with gap := true }] } .dependency needP =
      [] := by
  decide

end Mitos.Rules.Evidence.Examples
