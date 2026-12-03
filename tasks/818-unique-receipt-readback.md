# Confirm the recorded status for one PR review

goal: Return one authenticated updater status for a publication on first readback and on retry.
touches: gate/review_receipts.py, gate/land_current_review.py, gate/test_review_receipts.py, gate/test_land_current_review.py, tasks/818-review-receipt-writer.md, tasks/818-unique-receipt-readback.md, ops/runs/2026-12-03/818-unique-receipt-readback-builder-1.json
checks: gate/review-evidence-test.sh, .claude/scripts/pre-pr-check.sh

## Design

The writer and archive reader select the updater's review status by its canonical PR/comment
target across the collected heads. A receipt status has a GitHub ID. When two IDs represent the
same logical review, the fold still preserves its original result and order. Capture holds
because choosing either ID would give the archive an ambiguous reference. A reviewer can retry
a read after an uncertain outcome. Only the capture worker writes receipt statuses.

## Publish and check a review

Use the checked renderer from a trusted checkout. For an authorized publication, put the reviewed
repository, PR, full reviewed head, declared reviewer, result, findings and verification evidence
in `publication.json` using the [v1 publication fields](818-review-publication.md#publication).
The reviewer uses their own posting account. The format accepts any model and needs no author or
model claim. The configured writer records who posted. Independent review and owner authorization
require separate evidence under [#836](https://github.com/kitimark/mitos/issues/836).

Run both command blocks in the same fresh directory. Set `checkout` to the absolute path of the
trusted checkout containing the built executable. The renderer compares the fetched PR head with
the SHA in the review before publication. The creation witness checks it again at comment creation.

```bash
set -euo pipefail
gate="$checkout/.lake/build/bin/mitos-gate"
repo=$(jq -er .repo publication.json)
pr=$(jq -er .pr publication.json)
gh api --hostname github.com "repos/$repo/pulls/$pr" > pull.json
jq -n --slurpfile pull pull.json --slurpfile review publication.json \
  '{pull: $pull[0], publication: $review[0]}' > render.json
"$gate" review render render.json > review.md
jq -n --rawfile body review.md '{body: $body}' > comment-request.json
gh api --hostname github.com --method POST "repos/$repo/issues/$pr/comments" \
  --input comment-request.json > posted.json
jq -e --rawfile body review.md '.body == $body and .id > 0' posted.json
```

Keep the original bytes, returned comment ID and publishing account ID. An uncertain POST
requires checking the PR conversation for that publication before sending another comment.
An HTTP success or visible comment alone leaves receipt confirmation outstanding.

For readback use the existing PR-local reader with the configured `LAND_RECEIPT_BOT_ID` from
the trusted installation, the current PR head, and the current tip of main. The review's own
head stays pinned to `publication.json` even if the PR advanced.

```bash
current_head=$(gh api --hostname github.com "repos/$repo/pulls/$pr" --jq .head.sha)
main_tip=$(gh api --hostname github.com "repos/$repo/branches/main" --jq .commit.sha)
python3 -IB "$checkout/gate/land_current_review.py" "$repo" "$pr" "$current_head" "$main_tip" > observed.json
python3 -c 'import json, sys
evidence = json.load(sys.stdin)["evidence"]
if not isinstance(evidence, dict):
    sys.exit("Receipt evidence unavailable")
json.dump(evidence, sys.stdout, ensure_ascii=False, separators=(",", ":"))' < observed.json > evidence.json
"$gate" review fold "$repo" "$pr" "$LAND_RECEIPT_BOT_ID" evidence.json > fold.json
```

For a newly posted, unchanged review, look for one entry in `observed.json`'s `publications`
with the returned comment ID. It names the archived capture ID, its digest and the exact updater
status ID found on reread. In `fold.json`, match the review's URL, ID and order, original full
head, result, publishing account ID and SHA-256 of `review.md`. The attached `publication`
must match the submitted review. Use `sha256sum review.md` to check the original bytes. Missing
or ambiguous readback leaves the review unconfirmed. A repeated read of the same recording
should identify the same status ID.

An edited or deleted comment loses its attached publication. The fold still reports an accepted
FAIL or HOLD with its original coordinates and hash. A duplicate status can therefore stop
confirmation while that adverse result continues to hold. Production verification of the
original opening's producer remains with [#855](https://github.com/kitimark/mitos/issues/855).
The observed PR-head run shape still fails that check. The offline fixtures cover a supported
opening and readback. Activation and the authorized live trial belong to
[#819](https://github.com/kitimark/mitos/issues/819).
