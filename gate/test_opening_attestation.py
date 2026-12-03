import hashlib
import unittest
from unittest.mock import patch

import opening_attestation
from review_receipts import EvidenceUnavailable
from test_opening_fixture import verified_document


class OpeningAttestation(unittest.TestCase):
    def setUp(self):
        self.subject = b'{"event":"fictional opening"}\n'
        self.bundle = b'{"fixture":"verified by the test authority"}'
        self.repo = "sample/project"
        self.revision = "a" * 40
        self.result = verified_document({
            "repository": self.repo, "repo_id": 14, "owner_id": 7, "run": 132,
            "revision": self.revision, "digest": hashlib.sha256(self.subject).hexdigest(),
        })

    def verify(self):
        with patch.object(opening_attestation, "verified_result", return_value=self.result):
            return opening_attestation.verify_opening(self.subject, self.bundle, self.repo, 14, 7, 132)

    def test_malformed_or_ambiguous_bundles_stop_before_verifier_setup(self):
        one = b'{"dsseEnvelope":{"signatures":[{}]}}'
        for bundle in (one + b"\n" + one, b"[]", b'{"dsseEnvelope":0,"dsseEnvelope":{"signatures":[{}]}}',
                       b'{"dsseEnvelope":{"signatures":[]}}', b'{"dsseEnvelope":{"signatures":[{},{}]}}',
                       b" " * (256 * 1024 + 1)):
            with self.subTest(size=len(bundle)), patch.object(opening_attestation, "verifier_inputs") as setup:
                with self.assertRaises(EvidenceUnavailable):
                    opening_attestation.verified_result(self.subject, bundle, self.repo)
                setup.assert_not_called()

    def test_returns_the_verified_direct_workflow_revision(self):
        self.assertEqual(self.verify(), self.revision)

    def test_each_required_certificate_coordinate_must_be_present(self):
        certificate = self.result["signature"]["certificate"]
        for field in ("issuer", "subjectAlternativeName", "buildSignerURI", "buildConfigURI",
                      "buildSignerDigest", "buildConfigDigest", "buildTrigger", "runnerEnvironment",
                      "sourceRepositoryURI", "sourceRepositoryRef", "sourceRepositoryDigest",
                      "sourceRepositoryIdentifier", "sourceRepositoryOwnerURI",
                      "sourceRepositoryOwnerIdentifier", "sourceRepositoryVisibilityAtSigning", "runInvocationURI"):
            with self.subTest(field=field):
                original = certificate.pop(field)
                with self.assertRaises((EvidenceUnavailable, KeyError)):
                    self.verify()
                certificate[field] = original

    def test_different_caller_signer_runner_repository_and_run_hold(self):
        certificate = self.result["signature"]["certificate"]
        replacements = {"buildSignerDigest": "b" * 40,
                        "buildConfigURI": certificate["buildConfigURI"].replace("record.yml", "other.yml"),
                        "runnerEnvironment": "self-hosted", "buildTrigger": "push",
                        "sourceRepositoryOwnerIdentifier": "8", "sourceRepositoryIdentifier": "15",
                        "runInvocationURI": certificate["runInvocationURI"].replace("/attempts/1", "/attempts/2")}
        for field, value in replacements.items():
            with self.subTest(field=field), patch.dict(certificate, {field: value}):
                with self.assertRaises(EvidenceUnavailable):
                    self.verify()

    def test_statement_names_one_exact_opening_digest(self):
        statement = self.result["statement"]
        subject, = statement["subject"]
        for subjects in ([], [subject, subject], [dict(subject, name="other.json")],
                         [dict(subject, digest={"sha256": "b" * 64})]):
            with self.subTest(subjects=subjects), patch.dict(statement, subject=subjects):
                with self.assertRaises(EvidenceUnavailable):
                    self.verify()
