from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
base = root / "gate/MitosGate"
source = json.loads((root / "gate/provenance-fixtures/488.json").read_text())
model = (base / "ModelIdentity.lean").read_text().split("theorem acceptedNeedsClaude")[0]
land = (base / "Land.lean").read_text().split("theorem next_landable")[0]
start = land.index("theorem reportedCovered_iff")
end = land.index("instance (o : Obs) : Decidable o.Covered", start)
land = land[:start] + land[end:]
provenance = (base / "Provenance.lean").read_text().split("theorem projectionPreservesEvents")[0]
decode = (base / "Provenance/Decode.lean").read_text().split("theorem render_isDecoded")[0]
original = {
    "ModelIdentity": model + "\nend MitosGate.ModelIdentity\n",
    "Land": land + "\nend MitosGate.Land\n",
    "Provenance": provenance + "\nend MitosGate.Provenance\n",
    "Provenance/Decode": decode + "\nend MitosGate.Provenance\n",
}
probe = '''import MitosGate.Provenance.Decode
open MitosGate MitosGate.Provenance
def main (args : List String) : IO UInt32 := do
  let [path, mode] := args | return 2
  let .ok [e] := decode "kitimark/mitos" (← IO.FS.readFile path) | return 1
  let some p := e.recorded? | return 1
  let head := "60b10dc1c4428c26e5cbcb78a4f8aaf83e1977cc"
  let o : Land.Obs :=
    { pr := 488, updatable := true, enforced := true, head, pushes := [],
      ids := [(head, "same-content")], paths := some (if mode == "critical" then ["gate/Test.lean"] else ["ordinary"]),
      base := .current, gate := .success, author := none, verdicts := [],
      delegates := [], words := [], rest := true }
  let p := if mode == "typed-placeholder" then
    { p with author := { p.author with identity := { p.author.identity with actualModel := some "inherited" } } }
    else p
  let value := if mode == "same-provider" then
      ModelIdentity.different "openai" .absent "openai" "gpt-6.2-astra"
    else if mode == "unknown-judge" then ModelIdentity.different "openai" .absent "claude" "unknown"
    else if mode == "noncanonical-relation" then ModelIdentity.different "outside" .absent "claude" "claude-opus-5-5"
    else if mode == "retained" then (authorOf o p).isSome
    else if mode == "covered" then (withFacts o p).covered
    else admitted o p
  IO.println (toString value)
  return 0
'''


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def changed(modules, name, old, new):
    require(old in modules[name], (name, old))
    modules[name] = modules[name].replace(old, new)


def case(name, mutate, change_source=lambda p: None, mode="ordinary", scope="admission"):
    payload = copy.deepcopy(source)
    change_source(payload["pulls"][0])
    modules = dict(original)
    mutate(modules)
    return name, modules, payload, mode, scope


def word(p):
    p["verdicts"] = [dict(p["verdicts"][0], actor="root", result="wordingOnly")]


def append(p, result, actor=None):
    event = dict(p["verdicts"][0], result=result, order=2,
                 evidence=p["verdicts"][0]["evidence"] + "-later")
    if actor:
        event["actor"] = actor
    p["verdicts"].append(event)


def remove_word_guards(ms):
    changed(ms, "Land", "a.model ≠ .absent ∧", "True ∧")
    changed(ms, "Provenance", "a.model != .absent &&", "true &&")


def remove_acceptance(ms):
    changed(ms, "Land", "ModelIdentity.acceptedClaude v.judge.provider v.model = true", "True")
    changed(ms, "Provenance",
            'ModelIdentity.acceptedClaude v.identity.provider (v.identity.actualModel.getD "unknown") &&',
            'true &&')

cases = [
    case("canonical membership", lambda ms: changed(ms, "ModelIdentity", '| _ => false\n\ninductive Key',
         '| _ => true\n\ninductive Key'), lambda p: p["author"].update(provider="outside")),
    case("mandatory PASS / both wording branches", remove_word_guards, word),
    case("actual accepted Claude PASS", remove_acceptance,
         lambda p: p["verdicts"][0].update(provider="google", actualModel="gemini-3-pro")),
    case("source wording branch cannot bypass critical effort", lambda ms: changed(ms, "Provenance",
         "a.model != .absent &&", "true &&"),
         lambda p: (p["verdicts"][0].update(effort="low"), append(p, "wordingOnly", "root")), "critical"),
    case("standing PASS retirement", lambda ms: changed(ms, "Land",
         "o.carries v.head = true ∧\n    ∀ w ∈ o.verdicts, o.carries w.head = true → w.judge = v.judge → w.said ≤ v.said",
         "o.carries v.head = true"), lambda p: append(p, "wordingOnly")),
    case("standing adverse veto", lambda ms: changed(ms, "Land",
         "(∀ v ∈ o.verdicts, o.stands v → v.result ≠ .fail ∧ v.result ≠ .hold)", "True"),
         lambda p: append(p, "hold", "adverse")),
    case("author carry", lambda ms: changed(ms, "Provenance", "unless o.carries p.author.head do none",
         "unless true do none"), lambda p: p["author"].update(head="f" * 40)),
    case("critical actual effort", lambda ms: changed(ms, "Provenance", "| _ => false\n\ndef requiresOpus",
         "| _ => true\n\ndef requiresOpus"), lambda p: p["verdicts"][0].update(effort="low"), "critical"),
    case("provider inequality", lambda ms: changed(ms, "ModelIdentity", "authorProvider != judgeProvider &&",
         "true &&"), mode="same-provider", scope="relation helper; accepted-Claude remains separate"),
    case("known actual judge key", lambda ms: changed(ms, "ModelIdentity", "(key judgeProvider judgeModel).isSome",
         "true"), mode="unknown-judge", scope="relation helper; accepted-Claude remains separate"),
    case("absent relation canonical guard", lambda ms: changed(ms, "ModelIdentity",
         "canonicalOutside authorProvider &&", "true &&"), mode="noncanonical-relation", scope="relation helper; retention still rejects"),
    case("absent author retention canonical guard", lambda ms: changed(ms, "Provenance",
         "unless ModelIdentity.canonicalOutside p.author.identity.provider do none", "unless true do none"),
         lambda p: p["author"].update(provider="outside"), "retained", "projection helper; independence still rejects"),
    case("Land wording branch cannot cover absent author", lambda ms: changed(ms, "Land",
         "a.model ≠ .absent ∧", "True ∧"), word, "covered", "Land coverage helper; source still rejects"),
    case("null-only projection", lambda ms: changed(ms, "Provenance",
         'unless (ModelIdentity.key p.author.identity.provider actual).isSome do none\n    return ⟨p.author.identity.who, .reported actual⟩',
         'if (ModelIdentity.key p.author.identity.provider actual).isSome then\n      return ⟨p.author.identity.who, .reported actual⟩\n    else return ⟨p.author.identity.who, .absent⟩'),
         mode="typed-placeholder", scope="typed helper; raw decoder independently rejects inherited"),
]

lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True).strip()
lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=root, text=True).strip()
with tempfile.TemporaryDirectory(prefix="mitos-provider-mutants-") as directory:
    work = Path(directory)

    def evaluate(modules, payload, mode, name):
        build = work / name
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + lean_path)
        if not build.exists():
            build.mkdir()
            shutil.copytree(root / ".lake/build/lib/lean/MitosGate", build / "MitosGate")
            for module, contents in modules.items():
                path = build / "MitosGate" / (module + ".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(contents)
                result = subprocess.run([lean, "-o", str(path.with_suffix(".olean")), str(path)],
                                        cwd=build, env=env, capture_output=True, timeout=60)
                require(result.returncode == 0, result.stdout.decode() + result.stderr.decode())
            (build / "Probe.lean").write_text(probe)
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode().hex().upper()
        frame = "<!-- mitos-provenance:v2 -->\n```text\n" + "\n".join(raw[i:i+64] for i in range(0, len(raw), 64))
        (build / "source.block").write_text(frame + "\n```\n<!-- /mitos-provenance:v2 -->")
        result = subprocess.run([lean, "--run", "Probe.lean", "source.block", mode], cwd=build, env=env,
                                capture_output=True, timeout=60)
        require(result.returncode == 0, result.stdout.decode() + result.stderr.decode())
        return result.stdout.decode().strip()

    for n, (name, modules, payload, mode, scope) in enumerate(cases):
        baseline = evaluate(original, payload, mode, "baseline")
        mutant = evaluate(modules, payload, mode, str(n) + "-mutant")
        require(baseline == "false" and mutant == "true", (name, baseline, mutant))
        print(f"ok {name}: negative expectation false -> true ({scope}; fresh .olean closure + Lean interpreter)", flush=True)
print(f"{len(cases)} guard mutants rejected by their named negative expectations")

# The outside-author guards. In the statement layer the mutant is applied to the whole module, and
# that module's own theorems must fail. In the fixture layer `Outside.lean` loses its statements
# first, so only `OutsideFixtures.lean` can kill the mutant. A kill is a failed declaration that is
# a theorem; a mutant that breaks a definition proves nothing.
outside = "Provenance/Outside"
outside_text = (base / "Provenance/Outside.lean").read_text()
bare = outside_text[:outside_text.index("theorem mem_claims")] + "end MitosGate.Provenance.Outside\n"
texts = {outside: outside_text, "ModelIdentity": (base / "ModelIdentity.lean").read_text()}
guards = [
    ("edit", outside, " || c.updated != c.created", "",
     {"claim?_spec", "claim?_edited"}, {"editedClaimIsIgnored"}),
    ("slug", outside, "c.slug != some a.slug || ", "",
     {"claim?_spec", "claim?_otherApp"}, {"claudeAppCannotClaimACodexPull", "typedClaimIsIgnored"}),
    ("login", outside, " || !a.speaksAs owner c.login", "", {"claim?_spec"}, {"anotherLoginThroughTheAppIsIgnored"}),
    ("bot witness", outside, "if botPushed b s.pushes c.head then", "if true then",
     {"claimed_ok"}, {"cursorClaimAtAPushByTheOwnerAccountHolds"}),
    ("harness needs a model", outside, "| none, .required => .error .modelMissing",
     "| none, .required => .ok ⟨a.provider, a.slug, none, none⟩",
     {"identity_ok"}, {"cursorClaimWithoutAModelHolds", "antigravityClaimWithoutAModelHolds",
                       "real504WithoutAModelHolds"}),
    ("record beside claims", outside, "if r.author.isSome then .error .recordBesideClaims",
     "if false then .error .recordBesideClaims",
     {"outsideAuthorIsAClaim", "harnessNamesItsModel", "botHeadWasPushedByTheBot", "recordBesideClaimsHolds"},
     {"recordBesideClaimsHoldsEvenWithAClaim"}),
    ("task in the model branch", outside, 'if k == "author".toList && t == pr then some (h, some',
     'if k == "author".toList then some (h, some', None, {"claimForAnotherPullIsIgnored"}),
    ("outsideModel in identity", outside, "if actualOk a.provider m && ModelIdentity.outsideModel a.provider m then",
     "if actualOk a.provider m then", {"identity_ok"},
     {"claudeFamilyClaimIsRefused", "aliasPlaceholderAndModeClaimsAreRefused", "aNewerRefusedClaimIsNotSkipped"}),
    ("claude app needs a claude record", outside, 'if f.identity.provider == "claude" then', "if true then",
     {"providerIsTheOpener", "outsideAuthorIsAClaim", "outsideModelIsNeverClaude"},
     {"claudePullWithAnOutsideRecordHolds"}),
    ("newest picks the greatest id", outside, "match (claims s.owner pr a s.comments).maxOn? (·.said)",
     "match (claims s.owner pr a s.comments).minOn? (·.said)", None,
     {"theNewestClaimNamesTheHead", "anOlderClaimDoesNotOutliveANewerOne", "aNewerRefusedClaimIsNotSkipped"}),
    ("nothing nested beside the fence", outside,
     "if (Speech.scan (Speech.unbom c.body.toList)).top.any Speech.nested then none", "if false then none",
     None, {"aListItemBesideTheFenceIsRefused"}),
    ("digit rule", "ModelIdentity", " && namesAVersion model", "",
     {"outsideModel_key", "aliasesPlaceholdersAndModesAreNotOutsideModels"}, None),
]
header = re.compile(r"^(?:private |protected )?(theorem|def|abbrev|instance|example|inductive|structure)\s+(\S+)")
error = re.compile(r"^.*?\.lean:(\d+):\d+: error")


def failures(text, output):
    lines = text.splitlines()
    found = set()
    for match in map(error.match, output.splitlines()):
        if not match:
            continue
        line = int(match.group(1)) - 1
        while line >= 0 and not header.match(lines[line]):
            line -= 1
        require(line >= 0, ("error before any declaration", output))
        found.add(header.match(lines[line]).groups())
    return found


def compiled(path, env, cwd):
    result = subprocess.run([lean, "-o", str(path.with_suffix(".olean")), str(path)], cwd=cwd, env=env,
                            capture_output=True, timeout=900)
    return result.returncode, result.stdout.decode() + result.stderr.decode()


def statement_layer(name, module, text):
    build = work / ("statement-" + name.replace(" ", "-"))
    build.mkdir()
    path = build / (module.replace("/", "-") + ".lean")
    path.write_text(text)
    code, output = compiled(path, dict(os.environ, LEAN_PATH=lean_path), build)
    return code, failures(text, output), output


def fixture_layer(name, text):
    build = work / ("fixture-" + name.replace(" ", "-"))
    library = root / ".lake/build/lib/lean/MitosGate"
    shutil.copytree(library, build / "MitosGate", copy_function=os.symlink)
    env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + lean_path)
    target = build / "MitosGate/Provenance"
    for stem in ["Outside", "OutsideFixtures"]:
        for link in target.glob(stem + ".*"):
            require(link.is_symlink(), link)
            link.unlink()
    (target / "Outside.lean").write_text(text)
    code, output = compiled(target / "Outside.lean", env, build)
    require(code == 0, (name, "Outside.lean without its statements must build", output))
    fixtures = (base / "Provenance/OutsideFixtures.lean").read_text()
    (target / "OutsideFixtures.lean").write_text(fixtures)
    code, output = compiled(target / "OutsideFixtures.lean", env, build)
    return code, failures(fixtures, output), output


def mutated(module, old, new, text=None):
    text = texts[module] if text is None else text
    require(text.count(old) == 1, (module, old))
    return text.replace(old, new)


def names(found):
    return sorted(n for _, n in found)


with tempfile.TemporaryDirectory(prefix="mitos-outside-mutants-") as directory:
    work = Path(directory)
    for module, text in texts.items():
        code, found, output = statement_layer("control " + module.replace("/", "-"), module, text)
        require(code == 0 and not found, ("statement control", module, output))
    print("ok statement-layer controls build with no mutant", flush=True)
    jobs = [("control", bare, None)] + [(name, mutated(module, old, new, bare), kills)
                                        for name, module, old, new, _, kills in guards if kills is not None]
    statements = [(name, module, mutated(module, old, new), wanted) for name, module, old, new, wanted, _ in guards]
    workers = max(1, min(len(jobs), int(os.environ.get("MUTANT_JOBS", "2"))))
    with ThreadPoolExecutor(workers) as pool:
        running = {name: pool.submit(fixture_layer, name, text) for name, text, _ in jobs}
        for name, module, text, wanted in statements:
            code, found, output = statement_layer(name, module, text)
            require(all(kind == "theorem" for kind, _ in found), (name, "a definition failed", output))
            if wanted is None:
                result = "killed by " + ", ".join(names(found)) if found else "survives every statement"
                print(f"ok {name}: statement layer not required ({result})", flush=True)
            else:
                require(code != 0 and wanted <= {n for _, n in found}, (name, names(found), output))
                print(f"ok {name}: statement layer killed by {', '.join(names(found))}", flush=True)
        for name, _, wanted in jobs:
            code, found, output = running[name].result()
            if wanted is None:
                require(code == 0 and not found, ("fixture control", output))
                print("ok fixture-layer control builds with no mutant", flush=True)
                continue
            require(all(kind == "theorem" for kind, _ in found), (name, "a definition failed", output))
            require(code != 0 and wanted <= {n for _, n in found}, (name, names(found), output))
            print(f"ok {name}: fixture layer killed by {', '.join(names(found))}", flush=True)
print(f"{len(guards)} outside-author guard mutants killed")
