#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
unset GH_TOKEN GITHUB_TOKEN RECORD_APP_TOKEN LAND_APP_TOKEN LAND_GIT_TOKEN
lake build mitos-gate mitos-ordinary-test +MitosGate.OwnerReview.Fixtures +MitosGate.ReviewAdmission.Fixtures
python3 -IB gate/admission-compare.test.py -v
python3 -IB gate/review-publication.test.py -v
python3 -IB gate/review-admission.test.py -v
cd gate
python3 -EB -m unittest -v test_opening_verifier test_opening_attestation test_land_capture test_review_receipts test_land_current_review test_land_review_routes
