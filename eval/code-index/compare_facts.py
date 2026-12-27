#!/usr/bin/env python3
"""Compares two fact files of one checkout place by place: compare_facts.py <old.tsv> <new.tsv>"""
import collections, re, sys


def load(p):
    s, r = [], {"def": {}, "ref": {}, "impl": set()}
    for l in open(p):
        f = l.rstrip("\n").split("\t")
        # The symbol without the tool and the version in front of the package.
        if f[0] == "sym":
            s.append(re.sub(r"^\S+ (gomod \S+ \S+ )?", "", f[1]).replace("`", ""))
        elif f[0] in ("def", "ref"):
            r[f[0]].setdefault((f[1], int(f[2])), set()).add(s[int(f[5])])
        elif f[0] == "impl":
            r["impl"].add((f[1], int(f[2]), s[int(f[6])]))
    return r


a, b = load(sys.argv[1]), load(sys.argv[2])
kind = lambda s: "package" if s.endswith("/") else "method or function" if s.endswith("().") else "type" if s.endswith("#") else "parameter" if re.search(r":\w*\.?$|\(\w+\)$", s) else "field, value or interface method"
for k in ("def", "ref"):
    x, y = a[k], b[k]
    both = set(x) & set(y)
    same = sum(bool(x[p] & y[p]) for p in both)
    print(f"{k}: old {len(x)}, new {len(y)}, same place {len(both)}, same symbol there {same}")
    for n, p, q in (("only old", x, y), ("only new", y, x)):
        o = set(p) - set(q)
        print("  ", n, len(o), collections.Counter(kind(min(p[i])) for i in o).most_common(5))
        for i in sorted(o)[:: max(1, len(o) // 4)][:4]:
            print("       ", *i, min(p[i])[-70:])
    d = [(p, min(x[p])[-60:], min(y[p])[-60:]) for p in both if not x[p] & y[p]]
    for i in sorted(d)[:: max(1, len(d) // 5)][:5]:
        print("    differ", i)
print("impl: old", len(a["impl"]), "new", len(b["impl"]), "both", len(a["impl"] & b["impl"]))
for n, o in (("only old", a["impl"] - b["impl"]), ("only new", b["impl"] - a["impl"])):
    print("  ", n, len(o), sorted(o)[:: max(1, len(o) // 4)][:4])
