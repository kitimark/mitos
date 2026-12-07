import json
import pathlib
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
GATE = ROOT / ".lake/build/bin/mitos-gate"


class Refused(ValueError):
    pass


def tree(leaves):
    root, empty = {}, set()
    for leaf in leaves:
        path, value = leaf["path"], leaf["value"]
        if not path:
            if value != {} or root or id(root) in empty:
                raise ValueError("root is not a mapping")
            empty.add(id(root))
            continue
        if type(value) is not str:
            if type(value) not in (dict, list) or value:
                raise ValueError(f"leaf value at {path} is not text or an empty collection")
            value = type(value)()
            empty.add(id(value))
        node = root
        for depth, seg in enumerate(path):
            last = depth == len(path) - 1
            child = value if last else [] if type(path[depth + 1]) is int else {}
            if id(node) in empty:
                raise ValueError(f"leaf path {path} extends an empty collection")
            if type(node) is dict and type(seg) is str and (seg not in node or not last):
                node = node.setdefault(seg, child)
            elif type(node) is list and type(seg) is int and seg == len(node):
                node.append(child)
                node = child
            elif type(node) is list and type(seg) is int and seg == len(node) - 1 and not last:
                node = node[seg]
            else:
                raise ValueError(f"leaf path {path} does not extend the tree")
            if not last and type(node) is not type(child):
                raise ValueError(f"leaf path {path} crosses another node")
    return root


_leaves = {}


def load(file, gate=GATE):
    file = pathlib.Path(file)
    key = (str(gate), file.read_bytes())
    if key not in _leaves:
        result = subprocess.run([str(gate), "workflow", "leaves", str(file)],
                                capture_output=True, text=True, timeout=30)
        if result.returncode != 0 or result.stderr:
            raise Refused(f"{file.name}: mitos-gate workflow leaves exited {result.returncode}: "
                          f"{result.stderr.strip()}")
        _leaves[key] = [json.loads(line) for line in result.stdout.splitlines()]
    return tree(_leaves[key])
