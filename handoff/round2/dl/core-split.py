#!/usr/bin/env python3
"""Split cli/Mitos into one responsibility a file. It only moves lines. Run from the root of a clean checkout."""
import os
D = "cli/Mitos/"
src = {f: open(D + f + ".lean").read().split("\n") for f in ["Ledger", "Walk", "Answer", "Views", "Extension", "Leads", "Search"]}
def at(f, a, b): return "\n".join(src[f][a - 1:b]).strip("\n")
ANS = "namespace Answer\nvariable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts) {W : World}"
ANS0 = "namespace Answer\nvariable {G : Graph} {q : Query} {starts : List State} (a : Answer G q starts)"
def put(name, imports, doc, *body, std=False, close=False):
    out = ["module", "", *["public import " + i for i in imports], "", "@[expose] public section", "", "/-!", doc, "-/", "", "namespace Mitos"]
    if std: out.append("open Std")
    text = "\n".join(out) + "\n\n" + "\n\n".join(body) + ("\n\nend Answer" if close else "") + "\n\nend Mitos\n"
    os.makedirs(os.path.dirname(D + name), exist_ok=True)
    open(D + name + ".lean", "w").write(text)

put("Ledger", ["Std.Data.HashMap", "Std.Data.HashSet"], at("Ledger", 9, 11) + "\n\nThis file and `Mitos.Walk` say what every answer means. There is no proof in them.",
    at("Ledger", 16, 97), "/-! ### What is trusted -/", at("Ledger", 124, 129), at("Ledger", 145, 146))
put("Accounted", ["Mitos.Ledger"], "# If each source tells the truth, no link is lost\n\nEach true link is in the ledger or under a hole.",
    at("Ledger", 131, 143), at("Ledger", 148, 167), at("Ledger", 99, 120))
put("Walk", ["Mitos.Ledger"], at("Walk", 8, 8), at("Walk", 13, 56))
put("Reach", ["Mitos.Walk"], "# Facts about walks: they join, and backward is the same question", at("Walk", 58, 117))
put("Graph", ["Mitos.Walk"], "# A ledger that is ready for questions: the links at each name", at("Answer", 22, 82), std=True)
put("Answer", ["Mitos.Graph"], "# What an answer is: marks that pass a small check, and the holes that open it\n\nThe check looks at one number per state. Who found the marks does not matter.",
    at("Answer", 16, 21), at("Answer", 84, 100), ANS0, at("Answer", 130, 195), std=True, close=True)
put("Find", ["Mitos.Answer"], "# The search: breadth first\n\nNo theorem about an answer needs this file.", at("Answer", 102, 125), std=True)
put("Sound", ["Mitos.Answer", "Mitos.Accounted", "Mitos.Reach"], "# What an answer says is so\n\nWhat it has is reached, by a shortest way. What a complete one lacks, the code lacks.",
    ANS, at("Answer", 197, 302), std=True, close=True)
put("Exact", ["Mitos.Sound"], "# An answer is complete exactly when nothing can be missing", ANS, at("Answer", 306, 345), std=True, close=True)
put("Ways", ["Mitos.Sound"], "# The ways, the hops and the dead ends of an answer", ANS, at("Views", 17, 37), at("Views", 88, 98), at("Views", 100, 131), std=True)
put("Verdict", ["Mitos.Sound"], "# Whether a rule holds", at("Views", 39, 86), std=True)
put("Extension/Basic", ["Mitos.Ledger"], at("Extension", 11, 14), at("Extension", 19, 82))
ext = at("Extension", 84, 129).replace("/-! ### How the program talks to it -/\n\n", "")
put("Extension", ["Mitos.Extension.Basic", "Lean.Data.Json.Parser", "Lean.Data.Json.Printer", "Lean.Data.Json.FromToJson.Basic"],
    "# How `mitos` talks to the program of an extension", ext)
os.remove(D + "Views.lean")
def sub(p, *rs):
    s = open(p).read()
    for a, b in rs:
        assert a in s, (p, a); s = s.replace(a, b)
    open(p, "w").write(s)
sub(D + "Direct.lean", ("public import Mitos.Answer", "public import Mitos.Sound"))
sub(D + "Leads.lean", ("public import Mitos.Views", "public import Mitos.Find\npublic import Mitos.Ways"))
sub(D + "Search.lean", ("public import Mitos.Answer\nmeta import Mitos.Answer", "public import Mitos.Find\nmeta import Mitos.Find"))
both = "public import Mitos.Find\npublic import Mitos.Verdict\npublic import Mitos.Ways"
for p in ["cli/Cli/Wired.lean", "cli/Cli/Facts.lean"]: sub(p, ("public import Mitos.Views", both))
sub("cli/proofs/MitosProofs/Lts.lean", ("public import Mitos.Views", "public import Mitos.Exact"))
