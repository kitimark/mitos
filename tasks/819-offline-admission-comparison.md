# Compare workflow and hook admission decisions offline (#819)

goal: Give the coordinated cutover a shared set of expected decisions and a read-only comparison command.
statement: Each consumer's PR, current head, decision and frozen binding match the expected row for every case.
touches: gate/admission-compare.py, gate/admission-compare.test.py, gate/admission-fixtures/expected.json, tasks/819-offline-admission-comparison.md, ops/runs/2026-12-01/819-offline-admission-comparison-builder-1.json, ops/runs/2026-12-01/819-offline-admission-comparison-builder-2.json
must_not_touch: workflow and hook entry points, snapshot and #586 reads, protected-path policy, #821 updater files and fixtures, receipt writer, owner-binding implementation, dependency pins
checks: `python3 -I gate/admission-compare.test.py -v`, pre-PR check

## Design

Run the comparator on saved projections of the shared admission decision from each entry point.

```sh
python3 -I gate/admission-compare.py gate/admission-fixtures/expected.json workflow.json hook.json
```

Each file is a nonempty JSON object keyed by case name. Use lowercase ASCII letters, digits and single
hyphens between segments for case names. Each row carries the positive PR number `pr`,
the current full lowercase SHA `head`, `decision`, and `binding`. Use the shared
decision's blocker name or `admitted`. Decision names start with a lowercase ASCII letter
followed by ASCII letters or digits. Project the frozen binding as
`{ownerComment, head, reviewId}` with positive numeric comment IDs and the full reviewed SHA.
Use null when a binding was never established. Preserve an established binding even when
rechecking it produces a blocker. A hold caused by a changed head must show the current and
reviewed SHAs in their respective fields.

Use the workflow's and hook's own outputs for the projections. Compare their shared review and
admission decision before workflow queue or replay selection and before hook display filtering.
Every fixture case must be present in both outputs. Exit 0 means both files match the expected
rows, exit 1 reports missing, unexpected or different rows, and exit 2 reports unreadable or
malformed inputs, including an empty object or an input that exceeds the JSON decoder's recursion
limit. The expected rows contain invented PR and GitHub comment coordinates.

The expected file covers a valid exact-head binding, a later review, a changed head, pending
exact-head CI and protections, a spec path requiring explicit binding, and an unavailable
selected publication. It also covers standing FAIL after an edit, standing HOLD after a
deletion, unknown legacy adverse standing, incomplete receipt history and a legacy owner
word that needs fresh authorization. The local suite exercises the comparison command over
these saved projections. Actual consumer projections and evidence collection are cutover work.

## Cutover acceptance

1. **Authenticated capture and readback.** Verify original GitHub opening and publication
   deliveries and authenticated immutable owner-action capture. Confirm the actual writer identity,
   status coordinates, original body digest and exact status ID by fresh authenticated API readback
   on the correct commit. Use the v1 review fold from #839 and complete reads of comments, activity
   and statuses for every relevant head. Establish contributor independence and owner identity
   through the #836 integration. Route uncertain writes, unread history and unresolved
   publications to a hold.
2. **Complete adverse retention.** Refresh and verify the inventory of every open PR at the actual
   switch. Preserve standing FAIL and HOLD with original source, giver, reviewed head and ordering.
   Keep legacy record order and GitHub comment IDs in their original coordinate systems. Retain
   adverse receipts across edits, deletion and historical heads. Resolve supersession only with
   authenticated later applicable evidence from the same giver. Hold any gap. The clean cutover expires every old approval. A new ordinary enrollment requires a genuine post-cutover opening and a fresh owner action.
3. **Shared decision and exact-head CI.** At cutover, exercise the trusted workflow, snapshot/admission
   reader and `pr-state.sh` against the same evidence through their actual entry points. Require
   both consumer outputs to match the shared expected decisions. Check replay and identical-content
   carry using the existing rules, keep applicable spec approval and protected-path gates, and
   require verified green required CI on the exact merge SHA, including after replay. Verify held
   cases cannot produce a merge plan and the selected review remains frozen.
4. **One switch and zero reads.** Switch the workflow, snapshot reader and hook together. Confirm
   from code and observed request traces that ordinary workflow and hook paths, including failures
   and retries, make zero #586 reads after activation. Protected and other readers still depend on the ledger. Verify their replacements before retiring the publisher in #820.

The transport and binding interfaces are specified in [#839](https://github.com/kitimark/mitos/pull/839),
[#842](https://github.com/kitimark/mitos/pull/842) and [#841](https://github.com/kitimark/mitos/pull/841).
The comparator takes local JSON, so none of those implementations is an import or a runtime
dependency. Agreement on saved outputs establishes comparison parity for the supplied cases.
Authorization, receipt completeness, replay and real GitHub behavior require the evidence above.
