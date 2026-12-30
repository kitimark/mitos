# Writes programs, one folder each, for programs.mjs.
#   programs.py <new folder> --set random-4242.txt      a set that was measured
#   programs.py <new folder> --seed 99 --each 3 [--places 1|2]   new ones: places x values x calls from parts.json
# The first set was drawn with seed 20261230 and 4 for each place, the second with 4242. A new draw with these seeds gives other programs.
import argparse, json, os, random
a = argparse.ArgumentParser(); a.add_argument("to"); a.add_argument("--set"); a.add_argument("--seed", type=int); a.add_argument("--each", type=int, default=3); a.add_argument("--places", type=int)
a = a.parse_args(); here = os.path.dirname(os.path.abspath(__file__)); all = {}
if a.set:
    for p in ("\n" + open(os.path.join(here, a.set)).read()).split("\n== ")[1:]:
        name, text = p.split("\n", 1); all[name] = text.rstrip("\n") + "\n"
else:
    if a.seed is None: raise SystemExit("--set or --seed")
    random.seed(a.seed); parts = json.load(open(os.path.join(here, "parts.json"))); values, calls = parts["values"], parts["calls"]
    for name, p in parts["places"].items():
        if a.places and p["set"] != a.places: continue
        for v, c in random.sample([(v, c) for v in range(len(values)) for c in range(len(calls))], a.each):
            all[f"{name}.{v}.{c}"] = ("type F = () => void\nexport function target() { console.log('HIT') }\nfunction run(f: F) { f() }\n" + p["decl"] +
                "\nexport function setup() { " + p["put"].replace("V", values[v], 1) + " }\nexport function caller() { " + calls[c].replace("T", p["take"], 1) + " }\nsetup()\ncaller()\n")
config = {"compilerOptions": {"strict": True, "noEmit": True, "target": "esnext", "lib": ["esnext", "dom"], "module": "nodenext", "moduleResolution": "nodenext", "types": []}, "include": ["*.ts"]}
for name, text in all.items():
    d = os.path.join(a.to, name); os.makedirs(d)
    for f, t in (("a.ts", text), ("tsconfig.json", json.dumps(config)), ("package.json", '{"type":"module"}')): open(os.path.join(d, f), "w").write(t)
print(len(all), "programs")
