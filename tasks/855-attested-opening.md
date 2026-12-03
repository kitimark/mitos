# Authenticate the original pull request opening

goal: Verify who produced the opening bytes for a same-repository PR originally targeting main.
touches: .github/workflows/record.yml, .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh, gate/MitosGate/Workflow/RecordPins.lean, gate/workflow-pins-check.py, gate/record_opening.py, gate/opening_attestation.py, gate/land_capture.py, gate/land_current_review.py, gate/review-evidence-test.sh, gate/test_land_capture.py, gate/test_land_current_review.py, gate/test_land_review_routes.py, gate/test_opening_attestation.py, gate/test_opening_verifier.py, gate/test_opening_fixture.py, tasks/819-trusted-capture.md, tasks/819-ordinary-cutover.md, tasks/855-unique-opening.md, tasks/855-attested-opening.md, ops/runs/2026-12-03/855-attested-opening-builder-1.json
checks: `gate/review-evidence-test.sh`, `gate/workflow-pins-test.sh`, `.claude/hooks/pr-state.test.sh .lake/build/bin/mitos-gate`

## Design

library: Reuse the workflow pin checker’s existing YAML node constructors and upload step.
The opening job adds expected nodes for its producer fetch, signing action and bundle copy.

## Producer

The opening job reads its standalone Python producer at the workflow revision on main. Its inputs come from the original GitHub delivery and runner coordinates. It writes one bounded `opening.json`. A commit-pinned GitHub action signs the SHA-256 digest of the exact file and publishes standard build provenance for the public repository. Only this job gains `id-token: write` and `attestations: write`. The event payload stays in the existing opening archive. The archive also carries a bounded Sigstore bundle. [Pinned signing action](https://github.com/actions/attest/tree/1e69f48acb82d1966a394da916b4c1698aa569d6)

## Reader

The reader requires one original artifact for the current PR. It checks the repository, successful original run and ZIP digest, then reads exactly two named members. The CLI verifies the signed subject with the Sigstore public trust root. The certificate must identify the expected GitHub-hosted direct workflow on main, its caller, repository and owner IDs, trigger and exact run and attempt. The run and artifact REST head must match the branch and commit in the signed PR opening. The signed event also binds the original pull ID, number and time to the current pull. [GitHub CLI verifier](https://github.com/cli/cli/tree/529111a21612ff1e29dc45e567a157df24e0e243/pkg/cmd/attestation/verify) and [GitHub OIDC claims](https://docs.github.com/en/actions/reference/security/oidc)

On Linux x86-64 the reader can cache the checksum-pinned GitHub CLI release and public Sigstore trust material. On Linux arm64 and macOS arm64 or x86-64 it uses the same release installed on PATH and checks the platform-specific executable digest. Verification uses private local files and the pinned public trust root. A key rotation or platform failure can make evidence unavailable. [GitHub CLI release](https://github.com/cli/cli/releases/tag/v2.106.0) and [Sigstore public root](https://github.com/sigstore/root-signing/tree/10b95d352940c2adbd88b0943e689b063fdf5022/targets)

The reader resolves two files at the authenticated workflow revision and compares their contents with its trusted copy of `.github/workflows/record.yml` and `gate/record_opening.py`. An unrelated change elsewhere on main needs no new approval. Editing either producer file makes earlier openings unverifiable by this reader until a reviewed compatibility decision. The hook copies the reference files from its trusted main commit.

## Hosted acceptance

Unsigned history, a PR originally targeting another branch, expired archives, missing proof and any inconsistent coordinates hold. A fresh, eligible opening after owner merge is needed to observe the actual certificate, artifact layout, digest and verifier result on GitHub. That observation can establish the opening source for that PR. Reviewer independence, complete creation-time history, queue cutover and the atomic merge write have separate evidence requirements under [#819](https://github.com/kitimark/mitos/issues/819), [#836](https://github.com/kitimark/mitos/issues/836) and [#856](https://github.com/kitimark/mitos/issues/856).
