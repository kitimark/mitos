import pathlib
import re
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import workflow_tree

ROOT = pathlib.Path(sys.argv[1]).resolve()
WORKFLOWS = ROOT / ".github/workflows"
GATE = ROOT / ".lake/build/bin/mitos-gate"
LANES = ROOT / ".github/scripts/ci-lane.sh"

LAKE_STEP_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_./-])lake(?:\s|$)"
    r"|bump-lean\.sh"
    r"|accept-plugins\.sh\s+--(?:record|no-record|lint-only)|run-boundary(?:\.test)?\.sh|run/test\.sh"
    r"|gate-tests\.py\s+run"
    r"|app-token\.test\.sh"
    r"|lock-header-test\.sh"
    r"|mitos-gate\s+cheats(?!\s+aggregate\b)"
    r"|ci-lane\.sh"
)

UNSET_RE = re.compile(
    r"(?:unset\s+(?:-[^\s]+\s+)*LAKE_NO_CACHE\b"
    r"|env\s+[^\n]*(?:-u\s*|--unset=)LAKE_NO_CACHE\b"
    r"|(?<![\w-])--try-cache\b"
    r"|\bLAKE_NO_CACHE=(?!1(?:\s|$|['\"]?\s|['\"]?$)))"
)

GITHUB_ENV_RE = re.compile(r"\bGITHUB_ENV\b")

EXPECTED_LAKE_JOBS = {
    ("ci.yml", "rules"),
    ("ci.yml", "build"),
    ("ci.yml", "lane"),
    ("main-cache.yml", "build"),
    ("nightly.yml", "full"),
    ("nightly.yml", "diff"),
    ("nightly.yml", "canary"),
}


def env_map(container):
    raw = container.get("env") if isinstance(container, dict) else None
    if raw is None:
        return {}
    if not isinstance(raw, dict):
        raise ValueError("non-mapping env")
    return raw


def check_workflows(workflow_dir):
    found_lake_jobs = set()
    problems = []
    files = sorted(
        p for p in workflow_dir.iterdir()
        if p.is_file() and p.suffix in {".yml", ".yaml"}
    )
    for path in files:
        try:
            doc = workflow_tree.load(path, GATE)
        except workflow_tree.Refused as err:
            problems.append(str(err))
            continue
        try:
            root_env = env_map(doc)
        except ValueError as err:
            problems.append(f"{path.name}: {err}")
            continue
        jobs = doc.get("jobs")
        if not isinstance(jobs, dict):
            continue
        for job_name, job in jobs.items():
            if not isinstance(job, dict):
                continue
            try:
                job_env = {**root_env, **env_map(job)}
            except ValueError as err:
                problems.append(f"{path.name}/{job_name}: {err}")
                continue
            steps = job.get("steps")
            if not isinstance(steps, list):
                continue
            job_has_lake = False
            github_env_steps = []
            for idx, step in enumerate(steps):
                if not isinstance(step, dict):
                    continue
                run_cmd = step.get("run")
                if not isinstance(run_cmd, str):
                    continue
                if GITHUB_ENV_RE.search(run_cmd):
                    github_env_steps.append(idx)
                if not LAKE_STEP_RE.search(run_cmd):
                    continue
                job_has_lake = True
                found_lake_jobs.add((path.name, job_name))
                try:
                    step_env = {**job_env, **env_map(step)}
                except ValueError as err:
                    problems.append(f"{path.name}/{job_name}/steps[{idx}]: {err}")
                    continue
                val = step_env.get("LAKE_NO_CACHE")
                if val != "1":
                    problems.append(
                        f"{path.name}/{job_name}/steps[{idx}]: LAKE_NO_CACHE is {val!r}, want '1'"
                    )
                if UNSET_RE.search(run_cmd):
                    problems.append(
                        f"{path.name}/{job_name}/steps[{idx}]: run script overrides or unsets LAKE_NO_CACHE"
                    )
            if job_has_lake:
                for idx in github_env_steps:
                    problems.append(
                        f"{path.name}/{job_name}/steps[{idx}]: run script writes GITHUB_ENV in a Lake job"
                    )
    missing = EXPECTED_LAKE_JOBS - found_lake_jobs
    if missing:
        problems.append(f"expected Lake jobs not checked: {sorted(missing)}")
    return problems, found_lake_jobs


def check_lanes(lanes):
    """Every CI command runs inside ci-lane.sh, so its text may neither unset LAKE_NO_CACHE nor write GITHUB_ENV."""
    text = lanes.read_text()
    problems = []
    if UNSET_RE.search(text) or re.search(r"\bLAKE_NO_CACHE\b", text):
        problems.append(f"{lanes.name}: the lane script names or overrides LAKE_NO_CACHE")
    if GITHUB_ENV_RE.search(text):
        problems.append(f"{lanes.name}: the lane script writes GITHUB_ENV")
    return problems


def check_clean(workflow_dir, lanes=LANES):
    problems, found = check_workflows(workflow_dir)
    problems += check_lanes(lanes)
    if problems:
        raise AssertionError("\n".join(problems))
    return found


found = check_clean(WORKFLOWS)
assert found == EXPECTED_LAKE_JOBS, (found, EXPECTED_LAKE_JOBS)

mutations = 0
with tempfile.TemporaryDirectory(prefix="lake-no-cache-") as tmp:
    tmp = pathlib.Path(tmp)

    def mutate(name, filename, transform):
        global mutations
        dst = tmp / name
        shutil.copytree(WORKFLOWS, dst)
        target = dst / filename
        before = target.read_text() if target.exists() else ""
        after = transform(before)
        assert after != before, name
        target.write_text(after)
        problems, _ = check_workflows(dst)
        assert problems, f"mutation {name} was not caught"
        mutations += 1

    def accept(name, filename, transform):
        dst = tmp / name
        shutil.copytree(WORKFLOWS, dst)
        target = dst / filename
        before = target.read_text()
        after = transform(before)
        assert after != before, name
        target.write_text(after)
        check_clean(dst)

    for wf_name, job_name in sorted(EXPECTED_LAKE_JOBS):
        def drop_env(text, j=job_name):
            idx = text.index(f"  {j}:\n")
            line = "      LAKE_NO_CACHE: '1'\n"
            pos = text.index(line, idx)
            if text[pos - len("    env:\n"):pos] == "    env:\n":
                after_line = text[pos + len(line):]
                if not after_line.startswith("      "):
                    return text[:pos - len("    env:\n")] + after_line
            return text[:pos] + text[pos + len(line):]

        def zero_env(text, j=job_name):
            idx = text.index(f"  {j}:\n")
            pos = text.index("LAKE_NO_CACHE: '1'", idx)
            return text[:pos] + "LAKE_NO_CACHE: '0'" + text[pos + len("LAKE_NO_CACHE: '1'"):]

        mutate(f"drop-{wf_name}-{job_name}", wf_name, drop_env)
        mutate(f"zero-{wf_name}-{job_name}", wf_name, zero_env)

    mutate(
        "step-override",
        "ci.yml",
        lambda s: s.replace(
            "      - name: Build the gate once, and pack the tree\n        run: .github/scripts/ci-lane.sh build\n",
            "      - name: Build the gate once, and pack the tree\n        env:\n          LAKE_NO_CACHE: '0'\n        run: .github/scripts/ci-lane.sh build\n",
            1,
        ),
    )
    mutate(
        "run-unset",
        "ci.yml",
        lambda s: s.replace(
            "        run: .github/scripts/ci-lane.sh build\n",
            "        run: unset LAKE_NO_CACHE && .github/scripts/ci-lane.sh build\n",
            1,
        ),
    )
    mutate(
        "run-env-u",
        "ci.yml",
        lambda s: s.replace(
            "        run: .github/scripts/ci-lane.sh build\n",
            "        run: env -u LAKE_NO_CACHE .github/scripts/ci-lane.sh build\n",
            1,
        ),
    )
    mutate(
        "run-env-unset",
        "ci.yml",
        lambda s: s.replace(
            "        run: .github/scripts/ci-lane.sh build\n",
            "        run: env --unset=LAKE_NO_CACHE .github/scripts/ci-lane.sh build\n",
            1,
        ),
    )
    mutate(
        "run-env-unset-space",
        "ci.yml",
        lambda s: s.replace(
            "        run: .github/scripts/ci-lane.sh build\n",
            "        run: env --unset LAKE_NO_CACHE .github/scripts/ci-lane.sh build\n",
            1,
        ),
    )
    mutate(
        "run-assign-zero",
        "ci.yml",
        lambda s: s.replace(
            "        run: .github/scripts/ci-lane.sh build\n",
            "        run: LAKE_NO_CACHE=0 .github/scripts/ci-lane.sh build\n",
            1,
        ),
    )
    mutate(
        "run-try-cache",
        "ci.yml",
        lambda s: s.replace(
            "        run: .github/scripts/ci-lane.sh build\n",
            "        run: .github/scripts/ci-lane.sh build --try-cache\n",
            1,
        ),
    )
    mutate(
        "github-env-zero",
        "ci.yml",
        lambda s: s.replace(
            "      - name: Build the gate once, and pack the tree\n",
            "      - name: Override cache via GITHUB_ENV\n        run: echo 'LAKE_NO_CACHE=0' >> \"$GITHUB_ENV\"\n      - name: Build the gate once, and pack the tree\n",
            1,
        ),
    )
    mutate(
        "github-env-dynamic",
        "ci.yml",
        lambda s: s.replace(
            "      - name: Build the gate once, and pack the tree\n",
            "      - name: Dynamic cache via GITHUB_ENV\n        run: echo \"LAKE_NO_CACHE=$VAL\" >> \"$GITHUB_ENV\"\n      - name: Build the gate once, and pack the tree\n",
            1,
        ),
    )
    mutate(
        "github-env-heredoc",
        "ci.yml",
        lambda s: s.replace(
            "      - name: Build the gate once, and pack the tree\n",
            "      - name: Heredoc cache via GITHUB_ENV\n        run: |\n          { echo 'LAKE_NO_CACHE<<EOF'; echo 0; echo EOF; } >> \"$GITHUB_ENV\"\n      - name: Build the gate once, and pack the tree\n",
            1,
        ),
    )
    mutate(
        "github-env-split",
        "ci.yml",
        lambda s: s.replace(
            "      - name: Build the gate once, and pack the tree\n",
            "      - name: Split cache via GITHUB_ENV\n        run: echo 'LAKE_NO_'CACHE'=0' >> \"$GITHUB_ENV\"\n      - name: Build the gate once, and pack the tree\n",
            1,
        ),
    )
    accept(
        "github-env-non-lake-job",
        "ci.yml",
        lambda s: s.replace(
            "      - name: Cancel this branch's superseded runs, or only this run when the PR is closed\n",
            "      - name: Non-Lake GITHUB_ENV\n        run: echo 'OTHER_VAR=0' >> \"$GITHUB_ENV\"\n      - name: Cancel this branch's superseded runs, or only this run when the PR is closed\n",
            1,
        ),
    )
    for name, command in (
        ("accept-record", ".github/scripts/accept-plugins.sh --record ToyRequire"),
        ("accept-no-record", ".github/scripts/accept-plugins.sh --no-record"),
        ("accept-lint-only", ".github/scripts/accept-plugins.sh --lint-only"),
        ("run-boundary", ".github/scripts/run-boundary.sh"),
        ("test-boundary", ".github/scripts/run-boundary.test.sh"),
        ("test-run", "run/test.sh"),
        ("lane-script", ".github/scripts/ci-lane.sh core"),
    ):
        mutate(name, "extra.yml", lambda _, cmd=command: f"jobs:\n  b:\n    steps:\n      - run: {cmd}\n")

    for name, line in (("unset", "unset LAKE_NO_CACHE"), ("assign", "LAKE_NO_CACHE=0"),
                       ("github-env", "echo LAKE_NO_CACHE=0 >> \"$GITHUB_ENV\"")):
        lanes = tmp / f"lanes-{name}.sh"
        lanes.write_text(LANES.read_text().replace("set -euo pipefail\n", f"set -euo pipefail\n{line}\n", 1))
        assert check_lanes(lanes), f"lane-script mutation {name} was not caught"
        mutations += 1

    mutate(
        "new-lake-build-job",
        "extra.yml",
        lambda _: "jobs:\n  b:\n    steps:\n      - run: lake build\n",
    )
    mutate(
        "reader-refusal",
        "extra.yml",
        lambda _: "jobs:\n  b: &job\n    steps:\n      - run: echo ok\n",
    )
    mutate(
        "new-lake-exe-job",
        "extra.yml",
        lambda _: "jobs:\n  b:\n    steps:\n      - run: lake exe mitos-gate imports\n",
    )
    mutate(
        "new-lake-test-job",
        "extra.yml",
        lambda _: "jobs:\n  b:\n    steps:\n      - run: lake test -- --jobs 4 --shard 0/1\n",
    )

print(f"lake-no-cache: {len(found)} Lake jobs pinned, {mutations} mutations rejected")
