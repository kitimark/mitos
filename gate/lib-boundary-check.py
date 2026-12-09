import pathlib
import re
import sys
import tomllib

sys.dont_write_bytecode = True

MODULE_LIB = "MitosGate"
NON_MODULE_LIB = "MitosGateNonModule"
HEADER_MODULE_RE = re.compile(r"(?:\s|--[^\n]*(?:\n|\Z)|/-.*?-/)*module(?![A-Za-z0-9_.'!?])", re.DOTALL)


def is_module(text):
    return HEADER_MODULE_RE.match(text) is not None


def source_modules(gate):
    base = gate / "MitosGate"
    out = {}
    for file in sorted(base.rglob("*.lean")):
        rel = file.relative_to(gate).with_suffix("")
        out["MitosGate." + ".".join(rel.parts[1:])] = file
    return out


def problems(root):
    root = pathlib.Path(root)
    found = []
    try:
        with open(root / "lakefile.toml", "rb") as f:
            cfg = tomllib.load(f)
    except (OSError, tomllib.TOMLDecodeError) as err:
        return [f"lakefile.toml: cannot read it ({err})"]
    libs = {t.get("name"): t for t in cfg.get("lean_lib", []) if isinstance(t, dict)}
    roots = {}
    for name in (MODULE_LIB, NON_MODULE_LIB):
        lib = libs.get(name)
        if lib is None:
            found.append(f"lakefile.toml: no lean_lib {name}")
            continue
        if lib.get("srcDir") != "gate":
            found.append(f"lakefile.toml: the lean_lib {name} has srcDir {lib.get('srcDir')!r}, not 'gate'")
        if "globs" in lib:
            found.append(f"lakefile.toml: the lean_lib {name} sets globs, so its roots do not name its modules")
        r = lib.get("roots")
        if not isinstance(r, list) or not all(isinstance(x, str) for x in r):
            found.append(f"lakefile.toml: the lean_lib {name} has no roots list of strings")
            r = []
        for x in sorted({x for x in r if r.count(x) > 1}):
            found.append(f"lakefile.toml: the lean_lib {name} lists {x} twice")
        roots[name] = set(r)
    if len(roots) < 2:
        return found
    for m in sorted(roots[MODULE_LIB] & roots[NON_MODULE_LIB]):
        found.append(f"lakefile.toml: {m} is a root of both {MODULE_LIB} and {NON_MODULE_LIB}")
    mods = source_modules(root / "gate")
    for m, file in mods.items():
        want = MODULE_LIB if is_module(file.read_text(encoding="utf-8")) else NON_MODULE_LIB
        other = NON_MODULE_LIB if want == MODULE_LIB else MODULE_LIB
        rel = file.relative_to(root).as_posix()
        kind = "a module (it starts with module)" if want == MODULE_LIB else "not a module"
        if m not in roots[want] and m in roots[other]:
            found.append(f"{rel}: {kind}, but lakefile.toml lists {m} in {other}, not in {want}")
        elif m not in roots[want]:
            found.append(f"{rel}: {kind}, but lakefile.toml lists {m} in no library; list it in {want}")
    for name, rs in roots.items():
        for m in sorted(rs - mods.keys()):
            found.append(f"lakefile.toml: the lean_lib {name} lists {m}, which has no file under gate/MitosGate/")
    return found


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: lib-boundary-check.py <root>", file=sys.stderr)
        sys.exit(2)
    ps = problems(sys.argv[1])
    for p in ps:
        print(f"::error::{p}")
    print(f"lib-boundary: {len(ps)} problem(s)" if ps else "lib-boundary: ok, every file of gate/MitosGate/ is a root of the library for its kind")
    sys.exit(1 if ps else 0)
