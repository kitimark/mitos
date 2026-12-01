# Exact-head owner review binding (#836)

goal: Bind an authenticated owner's command to one prior review and recheck the frozen pair.
statement: `bind_names_prior`, `bare_explicit_equivalent`, `later_reviews_do_not_rebind` and `check_ok_iff`
touches: gate/MitosGate/OwnerReview.lean, gate/MitosGate/OwnerReview/Fixtures.lean, tasks/836-owner-review-binding.md, ops/runs/2026-12-01/836-owner-review-binding-builder-1.json
must_not_touch: live admission, Land queue, workflows, hooks, #586, #819, updater, protected-path policy, toolchain and dependency pins
checks: `lake build +MitosGate.OwnerReview.Fixtures`, `lake build mitos-gate`, imports, lock, append-only run log, pre-PR check

## Design

library: `MitosGate.Speech.Syntax` supplies `isSha` and the UTC `Stamp` encoding. The historical collector can reuse `Speech.headAt` and `headAtSound` when its completeness assumptions hold. Lean's `List.filter`, `List.any`, `List.zipWith` and list lemmas express selection and ordering. No new dependency.

The offline entry points are `MitosGate.OwnerReview.bind` and `MitosGate.OwnerReview.check`.
Build the examples that call both with `lake build +MitosGate.OwnerReview.Fixtures`.

`bind` takes the original authenticated owner action and immutable creation evidence. Bare
`/land` needs a known ordinary path classification, the unambiguous head at comment creation
and exactly one eligible prior PASS on that head. A potentially eligible PASS with missing
evidence also blocks bare selection. Explicit `/land <full-SHA> <review-ID>` targets the named
head and prior review, including when bare selection is ambiguous. The full SHA requirement applies
to spec paths. A successful binding stores the owner comment ID, head and review comment ID.

`check` rechecks a stored binding against current evidence. It requires the same head, the
same still-active owner command, the same still-eligible review with its publication intact,
clear adverse standing, applicable protections and green CI on that exact head. It returns a
blocker or succeeds without yielding a new binding. An old review becoming ineligible or
unavailable leaves the entry blocked even when another review is eligible.

### Evidence expected from a future consumer

- Authenticate the original creation action as the configured owner through a channel
  distinguishable from agent actions. Use the original typed command and its trusted comment ID
  and creation timestamp. Supply no `AuthenticatedOwnerCommand` on missing or ambiguous identity.
  A login, an agent footer, a claimed session or a publishing account alone cannot prove who acted.
  The type marks the adapter's assertion. Lean checks only how the binding uses that assertion.
- Verify the repository and PR before constructing values indexed by `Pull`. Project the
  [#818 v1 fold contract](https://github.com/kitimark/mitos/blob/546b164cb1d6437d102b3c899789884466d478f3/tasks/818-review-publication.md)
  into `Review` using `review_id` (also `order`), `head`, `created`, `result` and the
  presence of decoded `publication`. Comment IDs are unique within the scope, including across
  reviews and owner actions. Use the ID to order equal-second comments. A lower review ID
  paired with a later timestamp, duplicate prior IDs, or a prior prefix outside fold order
  is inconsistent.
- Corroborate eligible PASS evidence independently of the fold's claimed reviewer and publisher.
  Eligibility covers review independence from contributors to the diff and any applicable
  standing requirements. For each PASS, supply `unknown` if the applicable checks lack evidence,
  or `ineligible` only on affirmative disqualification. `eligible` still requires the matching
  publication. The authenticated owner action attests to the exact PASS that binding identifies.
- Supply complete, immutable creation evidence keyed by the original owner comment ID,
  or use `none` for missing head or history.
  Completeness includes authentic receipts and any unresolved relevant unreceipted publications.
  A consumer must establish whether such publications prevent a complete history. A fresh fold
  supplies current publication availability and cannot by itself recover that availability at
  creation. Preserve the creation evidence and the resulting binding or refusal. Appending
  later review IDs has no effect. Later changes to the availability of earlier reviews must
  not be used to rerun selection for the old command.
- Re-observe the binding before use. The active owner comment excludes edited or withdrawn commands,
  commands superseded by later owner action, and commands affected by intervening changes that
  invalidate authorization. Supply the selected receipt for that exact PR and ID again. Report
  `StandingAdverse.unknown` if applicable history or authority is incomplete. An accepted adverse
  receipt can still stand when its publication is edited or removed. Only the authenticated
  giver's later applicable standing verdict can supersede it. The consumer supplies that
  standing assessment from complete history independently of the selected PASS.
- Supply protections and green CI for the exact current head. Protections include the retained
  owner-only controls and any applicable spec approval and protected-path review requirements.
  Nothing in the binding supplies those checks. Explicit binding on a spec path records a pair
  for review while the existing policy still governs its use. Identical-content carry is a
  separate policy and this module checks exact equality with the frozen head.

### Threat model and activation

In scope are selection among supplied reviews, creation head and comment order, equality of
bare and explicit forms with unique resolved evidence, immutable coordinates, and blockers
in `check_ok_iff`. The Lean fixtures evaluate the public entry points over benign invented
inputs. The proofs concern the Lean definitions. The module supplies no alternate compiled
implementations, external calls or metaprograms that replace those definitions.

Approval-event collection, GitHub and session identity, contributor and reviewer identity,
history completeness, assessment of standing and carry, and merge-time enforcement depend on
trusted evidence and consumer code. This preparatory slice does not connect to live admission,
select sufficiency on protected paths, or decide how to activate the replacement. The producer,
trusted collection and persistence, evidence mapping, and coordinated consumer checks remain
before activation. Keep [#836](https://github.com/kitimark/mitos/issues/836) open for integration.
