import base64
import hashlib
import json
from pathlib import Path
import runpy
import sys
from unittest.mock import patch


WORKFLOW = ".github/workflows/record.yml"
PRODUCER = "gate/record_opening.py"
SIGNATURE = "opening.sigstore.json"
ROOT = Path(__file__).resolve().parents[1]


def producer_files(repository, revision):
    result = {}
    for path in (WORKFLOW, PRODUCER):
        data = (ROOT / path).read_bytes()
        blob = b"blob %d\0" % len(data) + data
        route = f"/repos/{repository}/contents/{path}?ref={revision}"
        result[route] = {"path": path, "type": "file", "size": len(data),
                         "sha": hashlib.sha1(blob).hexdigest(), "encoding": "base64",
                         "content": base64.b64encode(data).decode()}
    return result


def issue_fixture(registry, subject, repository, repo_id, owner_id, run, revision):
    digest = hashlib.sha256(subject).hexdigest()
    bundle = json.dumps({"fixture": len(registry) + 1}).encode()
    registry[bundle.decode()] = {"repository": repository, "repo_id": repo_id, "owner_id": owner_id,
                                 "digest": digest, "run": run, "revision": revision}
    return bundle


def verified_document(entry):
    url = f"https://github.com/{entry['repository']}"
    workflow = f"{url}/{WORKFLOW}@refs/heads/main"
    revision = entry["revision"]
    owner_url = url.rsplit("/", 1)[0]
    certificate = {
        "issuer": "https://token.actions.githubusercontent.com", "certificateIssuer": "CN=sigstore-intermediate,O=sigstore.dev",
        "subjectAlternativeName": workflow, "buildConfigURI": workflow, "buildSignerURI": workflow,
        "buildConfigDigest": revision, "buildSignerDigest": revision, "sourceRepositoryDigest": revision,
        "sourceRepositoryRef": "refs/heads/main", "sourceRepositoryURI": url,
        "sourceRepositoryIdentifier": str(entry["repo_id"]), "sourceRepositoryOwnerURI": owner_url,
        "sourceRepositoryOwnerIdentifier": str(entry["owner_id"]), "sourceRepositoryVisibilityAtSigning": "public",
        "runnerEnvironment": "github-hosted", "buildTrigger": "pull_request_target",
        "runInvocationURI": f"{url}/actions/runs/{entry['run']}/attempts/1",
    }
    statement = {"predicateType": "https://slsa.dev/provenance/v1",
                 "subject": [{"name": "opening.json", "digest": {"sha256": entry["digest"]}}]}
    return {"signature": {"certificate": certificate}, "statement": statement}


def mock_verifier(registry):
    def verified(subject, bundle, repository):
        from review_receipts import require
        entry = registry.get(bundle.decode())
        require(entry is not None and entry["repository"] == repository
                and hashlib.sha256(subject).hexdigest() == entry["digest"], "unverified fixture opening")
        return verified_document(entry)
    import opening_attestation
    return patch.object(opening_attestation, "verified_result", verified)


if __name__ == "__main__":
    registry, reader = map(Path, sys.argv[1:3])
    sys.argv = [str(reader), *sys.argv[3:]]
    sys.path.insert(0, str(reader.resolve().parent))
    with mock_verifier(json.loads(registry.read_text())):
        runpy.run_path(str(reader), run_name="__main__")
