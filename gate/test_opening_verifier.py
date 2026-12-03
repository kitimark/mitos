import hashlib
import io
import json
import os
import stat
import subprocess
import tarfile
import tempfile
import unittest
from http.client import IncompleteRead
from pathlib import Path
from unittest.mock import Mock, patch

import opening_attestation as verifier
from review_receipts import EvidenceUnavailable
from test_opening_fixture import verified_document


def digest(data):
    return hashlib.sha256(data).hexdigest()


class OpeningVerifier(unittest.TestCase):
    subject = b'{ "original" : "fixture" }\n'
    bundle = b'{"dsseEnvelope":{"signatures":[{"sig":"fictional"}]}}\n'
    executable = b"fixture verifier"
    root = b'{\n  "fixture": true\n}\n'
    repo = "sample/project"

    def verify(self, subject=None, bundle=None):
        return verifier.verify_opening(self.subject if subject is None else subject,
                                       self.bundle if bundle is None else bundle, self.repo, 14, 7, 132)

    def result(self, revision="a" * 40):
        return verified_document({"repository": self.repo, "repo_id": 14, "owner_id": 7, "run": 132,
                                  "revision": revision, "digest": digest(self.subject)})

    def test_verified_file_bytes_and_isolated_process(self):
        visited = []

        def run(args, *, cwd, env, stdin, stdout, stderr, timeout):
            visited.append(cwd)
            self.assertTrue(cwd.is_absolute())
            self.assertEqual(stat.S_IMODE(cwd.stat().st_mode), 0o700)
            self.assertEqual(args, [str(cwd / "gh"), "attestation", "verify", "opening.json",
                                    "--repo", self.repo, "--hostname", "github.com", "--bundle", "bundle.json",
                                    "--custom-trusted-root", "root.jsonl", "--cert-oidc-issuer",
                                    "https://token.actions.githubusercontent.com", "--cert-identity",
                                    "https://github.com/sample/project/.github/workflows/record.yml@refs/heads/main",
                                    "--deny-self-hosted-runners", "--source-ref", "refs/heads/main", "--predicate-type",
                                    "https://slsa.dev/provenance/v1", "--format", "json", "--jq",
                                    "map(.verificationResult | {signature, statement: (.statement | {subject,predicateType})})"])
            self.assertEqual(env, {"HOME": str(cwd), "GH_CONFIG_DIR": str(cwd), "PATH": os.defpath,
                                   "GH_PROMPT_DISABLED": "1", "GH_NO_UPDATE_NOTIFIER": "1"})
            self.assertEqual((stdin, stdout, stderr, timeout),
                             (subprocess.DEVNULL, subprocess.PIPE, subprocess.DEVNULL, 15))
            self.assertEqual((cwd / "opening.json").read_bytes(), self.subject)
            self.assertEqual((cwd / "bundle.json").read_bytes(), self.bundle)
            self.assertEqual((cwd / "root.jsonl").read_bytes(), b'{"fixture":true}\n')
            self.assertEqual((cwd / "gh").read_bytes(), self.executable)
            self.assertEqual(stat.S_IMODE((cwd / "gh").stat().st_mode), 0o700)
            return subprocess.CompletedProcess(args, 0, json.dumps([self.result()]).encode())

        inherited = {"GH_TOKEN": "fixture", "GH_CONFIG_DIR": "/fixture", "HTTPS_PROXY": "fixture.invalid"}
        with patch.dict(os.environ, inherited), patch.object(verifier, "verifier_inputs",
                return_value=(self.executable, self.root)), patch.object(subprocess, "run", side_effect=run):
            self.assertEqual(self.verify(), "a" * 40)
        self.assertEqual(len(visited), 1)
        self.assertFalse(visited[0].exists())

    def test_unsuccessful_ambiguous_and_oversize_verifier_output_hold(self):
        row = json.dumps(self.result()).encode()
        one = b"[" + row + b"]"
        for code, output in ((1, one), (0, row), (0, b"[]"), (0, b"[" + row + b"," + row + b"]"),
                             (0, b"?"), (0, one.ljust(512 * 1024 + 1))):
            with self.subTest(code=code, size=len(output)), patch.object(verifier, "verifier_inputs",
                    return_value=(self.executable, self.root)), patch.object(subprocess, "run",
                    return_value=subprocess.CompletedProcess([], code, output)):
                with self.assertRaises(EvidenceUnavailable):
                    self.verify()

    def test_absent_or_nonobject_signature_holds_before_setup(self):
        for envelope in ({}, {"signatures": {}}, {"signatures": [None]}):
            bundle = json.dumps({"dsseEnvelope": envelope}).encode()
            with self.subTest(envelope=envelope), patch.object(verifier, "verifier_inputs") as setup:
                with self.assertRaises(EvidenceUnavailable):
                    self.verify(bundle=bundle)
                setup.assert_not_called()

    def test_subject_size_predicate_and_revision(self):
        with patch.object(verifier, "verified_result") as verify_result:
            for subject in (b"", b"x" * (2 * 1024 * 1024 + 1)):
                with self.assertRaises(EvidenceUnavailable):
                    self.verify(subject=subject)
            verify_result.assert_not_called()
        wrong_predicate = self.result()
        wrong_predicate["statement"]["predicateType"] = "fixture"
        for result in (wrong_predicate, self.result("0" * 40), self.result("1" * 39)):
            with patch.object(verifier, "verified_result", return_value=result), self.assertRaises(EvidenceUnavailable):
                self.verify()

    def test_transport_error_holds_before_launch(self):
        with patch.object(verifier, "verifier_inputs", side_effect=IncompleteRead(b"fixture")), \
                patch.object(subprocess, "run") as run, self.assertRaises(EvidenceUnavailable):
            self.verify()
        run.assert_not_called()

    def test_pinned_reads_check_digest_and_length(self):
        original = b"checked bytes"
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "dependency"
            path.write_bytes(original)
            self.assertEqual(verifier.read_pinned(path, len(original), digest(original)), original)
            path.write_bytes(original.upper())
            self.assertIsNone(verifier.read_pinned(path, len(original), digest(original)))
            self.assertIsNone(verifier.read_pinned(path, len(original) + 1, digest(original.upper())))
            self.assertFalse(verifier.verified_bytes(original, len(original) + 1, digest(original)))

    def test_pinned_fetch_checks_its_bounded_response(self):
        original = b"checked bytes"
        url = "https://fixture.invalid/asset"
        for body in (original, original.upper(), original + b"x"):
            with self.subTest(body=body), patch.object(verifier, "build_opener") as build:
                response = io.BytesIO(body)
                with patch.object(response, "read", wraps=response.read) as read:
                    build.return_value.open.return_value = response
                    if body == original:
                        self.assertEqual(verifier.fetch_pinned(url, len(original), digest(original)), original)
                    else:
                        with self.assertRaises(EvidenceUnavailable):
                            verifier.fetch_pinned(url, len(original), digest(original))
                    read.assert_called_once_with(len(original) + 1)
                self.assertEqual(build.call_args.args[0].proxies, {})
                build.return_value.open.assert_called_once_with(url, timeout=15)

    def test_release_members_cache_and_revalidation(self):
        archive = io.BytesIO()
        with tarfile.open(fileobj=archive, mode="w:gz") as release:
            member = tarfile.TarInfo(verifier.GH_ARCHIVE + "/bin/gh")
            member.size = len(self.executable)
            release.addfile(member, io.BytesIO(self.executable))
        data = archive.getvalue()
        requests = []

        def serve(url, *, timeout):
            requests.append(url)
            return io.BytesIO({verifier.GH_URL: data, verifier.ROOT_URL: self.root}[url])

        with tempfile.TemporaryDirectory() as temporary, patch.object(Path, "home", return_value=Path(temporary)), \
                patch.object(verifier.platform, "system", return_value="Linux"), \
                patch.object(verifier.platform, "machine", return_value="x86_64"), \
                patch.object(verifier.shutil, "which", return_value=None), \
                patch.object(verifier, "build_opener", return_value=Mock(open=serve)), \
                patch.multiple(verifier, GH_ARCHIVE_SIZE=len(data), GH_ARCHIVE_DIGEST=digest(data),
                               GH_BINARIES={("Linux", "x86_64"): (len(self.executable), digest(self.executable))},
                               ROOT_SIZE=len(self.root), ROOT_DIGEST=digest(self.root)):
            expected = (self.executable, self.root)
            self.assertEqual(verifier.verifier_inputs(), expected)
            self.assertEqual(requests, [verifier.GH_URL, verifier.ROOT_URL])
            requests.clear()
            self.assertEqual(verifier.verifier_inputs(), expected)
            self.assertEqual(requests, [])
            cache = Path(temporary) / ".cache" / "mitos" / "opening-attestation"
            (cache / f"gh-{verifier.GH_VERSION}").write_bytes(self.executable.upper())
            (cache / f"{digest(self.root)}.json").write_bytes(self.root.upper())
            self.assertEqual(verifier.verifier_inputs(), expected)
            self.assertEqual(requests, [verifier.GH_URL, verifier.ROOT_URL])
            with patch.object(verifier, "GH_BINARIES", {("Linux", "x86_64"): (len(self.executable), "0" * 64)}):
                with self.assertRaises(EvidenceUnavailable):
                    verifier.verifier_inputs()
