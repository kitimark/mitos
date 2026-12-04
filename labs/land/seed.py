import argparse
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
MODULES = (
    "land_local_git", "land_worker", "land_github_api", "land_github_checks",
    "land_github_events", "land_github_lab", "land_github_replay",
    "land_github_rules", "land_github_veto",
)
WORKFLOWS = ("candidate", "commands", "exercise")


def seed(target):
    target = target.absolute()
    if target != target.resolve():
        raise ValueError("choose a path without symlinks or parent traversal")
    for directory in (target, *target.parents):
        if (directory.name == ".git" or (directory / ".git").is_file() or (directory / ".git/HEAD").is_file()
                or ((directory / "HEAD").is_file() and (directory / "objects").is_dir())):
            raise ValueError("choose an empty directory outside existing Git repositories")
    if target.exists() and (not target.is_dir() or any(target.iterdir())):
        raise ValueError("the destination must be empty")

    paths = {f"gate/{name}.py": f"gate/{name}.py" for name in MODULES}
    paths.update({f".github/workflows/land-{name}.yml": f"labs/land/{name}.yml" for name in WORKFLOWS})
    paths["labs/land/candidate.yml"] = "labs/land/candidate.yml"
    paths["sample.txt"] = "labs/land/sample.txt"
    files = {}
    for destination, source in paths.items():
        path = ROOT / source
        if path != path.resolve() or not path.is_file():
            raise ValueError(f"expected a regular source file at {source}")
        files[destination] = path.read_bytes()

    target.mkdir(exist_ok=True)
    for subdir in (".github", ".github/workflows", "gate", "labs", "labs/land"):
        (target / subdir).mkdir()
    for destination, data in files.items():
        with (target / destination).open("xb") as file:
            file.write(data)
        print(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Copy the reviewed lab seed into an empty local directory.")
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    try:
        seed(args.target)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Land lab seed stopped: {error}\n")
