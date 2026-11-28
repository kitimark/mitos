import json
import sys

import yaml

PYYAML = "6.0.1"


class Refused(Exception):
    pass


class Loader(yaml.BaseLoader):
    def construct_mapping(self, node, deep=False):
        seen = set()
        for key, _ in node.value:
            if isinstance(key, yaml.ScalarNode):
                if key.value in seen:
                    raise Refused(f"the key {key.value!r} is repeated")
                seen.add(key.value)
        return super().construct_mapping(node, deep)


def uses_values(workflow):
    if not isinstance(workflow, dict):
        raise Refused("the file is not a YAML mapping")
    if "jobs" not in workflow:
        raise Refused("the workflow has no jobs")
    jobs = workflow["jobs"]
    if not isinstance(jobs, dict):
        raise Refused("jobs is not a mapping")
    for job_id, job in jobs.items():
        if not isinstance(job, dict):
            raise Refused(f"jobs.{job_id} is not a mapping")
        if "uses" in job:
            yield scalar(job["uses"], f"jobs.{job_id}.uses")
        steps = job.get("steps", [])
        if not isinstance(steps, list):
            raise Refused(f"jobs.{job_id}.steps is not a sequence")
        for n, step in enumerate(steps):
            if not isinstance(step, dict):
                raise Refused(f"jobs.{job_id}.steps[{n}] is not a mapping")
            if "uses" in step:
                yield scalar(step["uses"], f"jobs.{job_id}.steps[{n}].uses")


def scalar(value, where):
    if not isinstance(value, str):
        raise Refused(f"{where} is not a scalar")
    return value


def main(argv):
    if len(argv) != 2:
        print("usage: python3 -I ghauses.py <workflow file>", file=sys.stderr)
        return 2
    if yaml.__version__ != PYYAML:
        print(f"PyYAML {yaml.__version__} is not the pinned {PYYAML}", file=sys.stderr)
        return 2
    if argv[1] == "--version":
        print(f"python {sys.version.split()[0]}, PyYAML {yaml.__version__}")
        return 0
    try:
        with open(argv[1], "rb") as f:
            text = f.read().decode("utf-8")
        workflow = yaml.load(text, Loader=Loader)
        lines = [json.dumps(["requires", v], ensure_ascii=False) + "\n" for v in uses_values(workflow)]
        out = "".join(lines).encode("utf-8")
    except (Refused, UnicodeError, yaml.YAMLError) as e:
        print(f"{type(e).__name__}: {e}", file=sys.stderr)
        return 2
    sys.stdout.buffer.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
