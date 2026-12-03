import hashlib
import io
import json
import os
import platform
import shutil
import stat
import subprocess
import tarfile
import tempfile
from http.client import HTTPException
from pathlib import Path
from urllib.request import ProxyHandler, build_opener

from review_receipts import SHA, EvidenceUnavailable, require


GH_VERSION = "2.106.0"
GH_ARCHIVE = f"gh_{GH_VERSION}_linux_amd64"
GH_URL = f"https://github.com/cli/cli/releases/download/v{GH_VERSION}/{GH_ARCHIVE}.tar.gz"
GH_ARCHIVE_SIZE = 15_101_741
GH_ARCHIVE_DIGEST = "a476449fa9625413c54a3734eded62e9e480e49f421ff08e7f3b3879c059a033"
GH_BINARIES = {
    ("Linux", "x86_64"): (41_373_856, "8b9e0e460b7373a42296b83d2683b12af7f2c6e0c7007d01252fc066acbf83cb"),
    ("Linux", "aarch64"): (38_469_792, "a97fbba520e240e7fd12eed8abdd5325750757b4a65a2448c0f8d0e71d29a217"),
    ("Darwin", "arm64"): (39_185_520, "0a46446a5eb024301670cde2fc78025e5489849809bc3597234a9a01b08e18ff"),
    ("Darwin", "x86_64"): (42_437_200, "77b48ef833beeebc9f0e1692d6fda27a7587e1b35b68e82b592be9bb973d633b"),
}
ROOT_REVISION = "10b95d352940c2adbd88b0943e689b063fdf5022"
ROOT_URL = f"https://raw.githubusercontent.com/sigstore/root-signing/{ROOT_REVISION}/targets/trusted_root.json"
ROOT_SIZE = 6787
ROOT_DIGEST = "6494e21ea73fa7ee769f85f57d5a3e6a08725eae1e38c755fc3517c9e6bc0b66"
ISSUER = "https://token.actions.githubusercontent.com"
MAIN = "refs/heads/main"
SLSA = "https://slsa.dev/provenance/v1"


def verified_bytes(data, size, digest):
    return len(data) == size and hashlib.sha256(data).hexdigest() == digest


def read_pinned(path, size, digest):
    try:
        info = path.stat()
        if not stat.S_ISREG(info.st_mode) or info.st_size != size:
            return None
        with path.open("rb") as stream:
            data = stream.read(size + 1)
    except OSError:
        return None
    return data if verified_bytes(data, size, digest) else None


def fetch_pinned(url, size, digest):
    with build_opener(ProxyHandler({})).open(url, timeout=15) as response:
        data = response.read(size + 1)
    require(verified_bytes(data, size, digest), "unverified opening verifier dependency")
    return data


def cache_file(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        candidate = Path(stream.name)
        try:
            stream.write(data)
            stream.flush()
            os.replace(candidate, path)
        finally:
            candidate.unlink(missing_ok=True)


def verifier_inputs():
    system = (platform.system(), platform.machine())
    require(system in GH_BINARIES, "unavailable opening verifier platform")
    size, digest = GH_BINARIES[system]
    cache = Path.home() / ".cache" / "mitos" / "opening-attestation"
    cache.mkdir(mode=0o700, parents=True, exist_ok=True)
    info = cache.lstat()
    require(stat.S_ISDIR(info.st_mode) and info.st_uid == os.getuid() and not info.st_mode & 0o077,
            "untrusted opening verifier cache")

    cached_gh = cache / f"gh-{GH_VERSION}"
    executable = read_pinned(cached_gh, size, digest)
    installed = shutil.which("gh")
    if executable is None and installed:
        executable = read_pinned(Path(installed), size, digest)
    if executable is None:
        require(system == ("Linux", "x86_64"), "pinned GitHub CLI required for opening verification")
        archive = fetch_pinned(GH_URL, GH_ARCHIVE_SIZE, GH_ARCHIVE_DIGEST)
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as release:
            member = release.getmember(f"{GH_ARCHIVE}/bin/gh")
            require(member.isfile() and member.size == size, "invalid opening verifier release")
            with release.extractfile(member) as stream:
                executable = stream.read(size + 1)
        require(verified_bytes(executable, size, digest), "unverified opening verifier executable")
        cache_file(cached_gh, executable)

    cached_root = cache / f"{ROOT_DIGEST}.json"
    root = read_pinned(cached_root, ROOT_SIZE, ROOT_DIGEST)
    if root is None:
        root = fetch_pinned(ROOT_URL, ROOT_SIZE, ROOT_DIGEST)
        cache_file(cached_root, root)
    return executable, root


def validate_bundle(bundle):
    require(0 < len(bundle) <= 256 * 1024, "opening attestation bundle exceeds size bound")

    def unique_fields(fields):
        record = dict(fields)
        require(len(record) == len(fields), "duplicate opening attestation field")
        return record

    try:
        record = json.loads(bundle, object_pairs_hook=unique_fields)
        signatures = record["dsseEnvelope"]["signatures"]
        require(isinstance(signatures, list) and len(signatures) == 1 and isinstance(signatures[0], dict),
                "missing or ambiguous opening attestation signature")
    except (ValueError, TypeError, KeyError, RecursionError) as error:
        raise EvidenceUnavailable("invalid opening attestation bundle") from error


def verified_result(subject, bundle, repository):
    validate_bundle(bundle)
    executable, root = verifier_inputs()
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        gh = directory / "gh"
        gh.write_bytes(executable)
        gh.chmod(0o700)
        (directory / "root.jsonl").write_text(json.dumps(json.loads(root), separators=(",", ":")) + "\n")
        (directory / "bundle.json").write_bytes(bundle)
        (directory / "opening.json").write_bytes(subject)
        workflow = f"https://github.com/{repository}/.github/workflows/record.yml@{MAIN}"
        args = [str(gh), "attestation", "verify", "opening.json", "--repo", repository,
                "--hostname", "github.com", "--bundle", "bundle.json", "--custom-trusted-root", "root.jsonl",
                "--cert-oidc-issuer", ISSUER, "--cert-identity", workflow, "--deny-self-hosted-runners",
                "--source-ref", MAIN, "--predicate-type", SLSA, "--format", "json",
                "--jq", "map(.verificationResult | {signature, statement: (.statement | {subject,predicateType})})"]
        env = {"HOME": temporary, "GH_CONFIG_DIR": temporary, "PATH": os.defpath, "GH_PROMPT_DISABLED": "1",
               "GH_NO_UPDATE_NOTIFIER": "1"}
        result = subprocess.run(args, cwd=directory, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, timeout=15)
    require(result.returncode == 0 and len(result.stdout) <= 512 * 1024, "opening attestation verification failed")
    rows = json.loads(result.stdout)
    require(isinstance(rows, list) and len(rows) == 1, "missing or ambiguous opening attestation")
    return rows[0]


def verify_opening(subject: bytes, bundle: bytes, repository: str, repository_id: int, owner_id: int,
                   run_id: int) -> str:
    try:
        require(0 < len(subject) <= 2 * 1024 * 1024 and 0 < len(bundle) <= 256 * 1024,
                "opening attestation inputs exceed size bounds")
        result = verified_result(subject, bundle, repository)
        statement = result["statement"]
        require(statement["predicateType"] == SLSA and statement["subject"] == [
            {"name": "opening.json", "digest": {"sha256": hashlib.sha256(subject).hexdigest()}}],
            "opening attestation subject mismatch")
        cert = result["signature"]["certificate"]
        revision = cert["buildConfigDigest"]
        repo_url = "https://github.com/" + repository
        workflow = f"{repo_url}/.github/workflows/record.yml@{MAIN}"
        expected = {
            "issuer": ISSUER, "runnerEnvironment": "github-hosted", "buildTrigger": "pull_request_target",
            "runInvocationURI": f"{repo_url}/actions/runs/{run_id}/attempts/1",
            "subjectAlternativeName": workflow, "buildSignerURI": workflow, "buildConfigURI": workflow,
            "buildSignerDigest": revision, "sourceRepositoryDigest": revision, "sourceRepositoryRef": MAIN,
            "sourceRepositoryURI": repo_url, "sourceRepositoryIdentifier": str(repository_id),
            "sourceRepositoryOwnerURI": repo_url.rsplit("/", 1)[0], "sourceRepositoryOwnerIdentifier": str(owner_id),
            "sourceRepositoryVisibilityAtSigning": "public",
        }
        require(SHA.fullmatch(revision) and revision != "0" * 40 and
                all(cert.get(key) == value for key, value in expected.items()), "unexpected opening attestation producer")
        return revision
    except (OSError, HTTPException, ValueError, KeyError, TypeError, subprocess.SubprocessError,
            tarfile.TarError, RecursionError) as error:
        raise EvidenceUnavailable("unavailable opening attestation") from error
