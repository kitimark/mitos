import concurrent.futures
import os
import pathlib
import shutil
import subprocess
import sys

src = pathlib.Path(sys.argv[1])
work = pathlib.Path(sys.argv[2])

mutants = [
    ("goenv ignores shadowing", "goenv.go", "return ok && !declaredInFile(x) && imp.names[x.Name]", "return ok && imp.names[x.Name]"),
    ("goenv ignores aliases", "goenv.go", "\t\t\timp.names[spec.Name.Name] = true\n", ""),
    ("goenv drops dot imports", "goenv.go", "\t\treturn imp.dot && !declaredInFile(fun) && envReaders[fun.Name]", "\t\treturn false"),
    ("goenv keeps parentheses", "goenv.go", "lit, ok := ast.Unparen(call.Args[0]).(*ast.BasicLit)", "lit, ok := call.Args[0].(*ast.BasicLit)"),
    ("goimport keeps the source text", "goimport.go", "path, err := strconv.Unquote(spec.Path.Value)", "path, err := spec.Path.Value, error(nil)"),
    ("render keeps duplicates", "expected.go", "\trows = slices.Compact(rows)\n", ""),
    ("render drops the header", "expected.go", '\tb.WriteString(header + "\\n")\n', ""),
    ("no control-character rule", "expected.go", "\t\t\tif r < 0x20 || r == 0x7f {", "\t\t\tif false {"),
    ("empty keys pass", "expected.go", '\t\tif f.Key == "" {', "\t\tif false {"),
    ("a refused case does not stop the write", "refresh.go", "\tif len(refused) > 0 {", "\tif false {"),
    ("stray case files pass", "refresh.go", "\tif !slices.Equal(files, pinned) {", "\tif false {"),
    ("ghauses applies merge keys", "ghauses.py", "class Loader(yaml.BaseLoader):", "class Loader(yaml.SafeLoader):"),
    ("ghauses skips job-level uses", "ghauses.py", '        if "uses" in job:\n            yield scalar(job["uses"], f"jobs.{job_id}.uses")\n', ""),
    ("ghauses reads the last repeated key", "ghauses.py", "                if key.value in seen:", "                if False:"),
    ("check mode writes", "refresh.go", "\t\tif check {\n\t\t\tstate = \"differs\"\n\t\t}\n", ""),
    ("the summary drops the tool", "refresh.go", "state, tool)", "state, \"\")"),
    ("goenv ignores shadowing of a dot import", "goenv.go", "return imp.dot && !declaredInFile(fun) && envReaders[fun.Name]", "return imp.dot && envReaders[fun.Name]"),
    ("the control-character rule lets DEL pass", "expected.go", "\t\t\tif r < 0x20 || r == 0x7f {", "\t\t\tif r < 0x20 {"),
    ("ghauses refuses only a repeated uses", "ghauses.py", "                if key.value in seen:", "                if key.value == \"uses\" and key.value in seen:"),
    ("refresh writes a new file and renames it", "refresh.go", "\t\tif err := os.WriteFile(path, want, 0o644); err != nil {", "\t\tif err := errors.Join(os.WriteFile(path+\".new\", want, 0o644), os.Rename(path+\".new\", path)); err != nil {"),
    ("refresh rewrites an unchanged file", "refresh.go", "\tcase \"written\":", "\tcase \"written\", \"unchanged\":"),
    ("refresh follows links", "refresh.go", "\tif !dir && !fi.Mode().IsRegular() {", "\tif !dir && fi.IsDir() {"),
    ("a linked directory passes", "refresh.go", "\tif dir && !fi.IsDir() {", "\tif false {"),
    ("non-regular case files pass", "refresh.go", "\t\tif !e.Type().IsRegular() {", "\t\tif false {"),
    ("a later argument may start with -", "refresh.go", "\t\tif strings.HasPrefix(a, \"-\") {", "\t\tif false {"),
    ("trace reads a conflict as one answer", "trace/derive.go", '\t\to.outcome = "conflict"\n', '\t\to.outcome = "one"\n'),
    ("trace calls a provisional answer unique", "trace/derive.go", "len(reasons) == 0 && len(gaps) == 0", "len(reasons) == 0"),
    ("trace binds a key of another workload", "trace/derive.go", 'o.text("workload") == w.text("workload") && ', ""),
    ("trace binds across environments", "trace/derive.go", 'o.text("environment") == environment && o.text("workload") == w', 'o.text("workload") == w'),
    ("trace binds another key", "trace/derive.go", ' && o.text("key") == key', ""),
    ("trace counts a test double as a registration", "trace/derive.go", 'fs.pick("production", "registration"', 'fs.pick("", "registration"'),
    ("trace selects a registration of another program", "trace/derive.go", 'program != w.text("program")', "false"),
    ("trace ignores a withdrawal", "trace/derive.go", " && !slices.Contains(v.withdraw, o.id)", ""),
    ("trace ignores a skip", "trace/derive.go", "\t\t\t!slices.Contains(v.skip, o.file()) && ", "\t\t\t"),
    ("trace accepts a splice", "trace/labels.go", '\treturn "no-such-occurrence", nil', '\treturn "", nil'),
    ("trace accepts a target with no span", "trace/labels.go", "\t\tcase !f.anchored:", "\t\tcase false:"),
    ("trace accepts fields of two files", "trace/labels.go", "\t\tcase f.path != o.path:", "\t\tcase false:"),
    ("trace accepts any role", "trace/labels.go", "\tif roleOf(o.path, src) != o.role {", "\tif false {"),
    ("a trace label loses the conflicting target", "trace/testdata/status/answers.tsv", "conflicting-target\tcall-orders\tproduction\tdestination\tproduction/west\tcall-orders,client-ready,conn-ready,mod-checkout,production-checkout,bind-west\n", ""),
    ("a trace label loses one of two supports", "trace/testdata/status/answers.tsv", "duplicate-binding\tcall-orders\tproduction\tdestination\tproduction/north\tcall-orders,client-ready,conn-ready,mod-checkout,production-checkout,bind-copy\n", ""),
    ("a trace label calls the conflict's source unique", "trace/testdata/status/outcomes.tsv", "source\tone\tno\tdestination-conflict", "source\tone\tyes\tdestination-conflict"),
    ("a trace label closes the probe's destination", "trace/testdata/kubernetes/outcomes.tsv", "base\tcall-probe\t-\tdestination\tunresolved", "base\tcall-probe\t-\tdestination\tone"),
    ("a pinned Kubernetes file changes", "trace/testdata/kubernetes/repos/kubernetes/pkg/probe/grpc/grpc.go", "// New Prober for execute grpc probe", "// New prober for execute grpc probe"),
    ("a new call site has no label", "trace/testdata/status/repos/checkout/cmd/checkout/main.go", "\treturn nil\n}\n", "\tclient.Check(ctx, nil)\n\treturn nil\n}\n"),
    ("leanimport reads one level of nested comments", "leanimport/check.go", "depth, j = depth+1, j+2", "depth, j = depth, j+2"),
    ("leanimport ignores an import after the end", "leanimport/check.go", "\tif moreHeader.MatchString(src[i:]) {", "\tif false {"),
    ("leanimport splits an escaped name at its dots", "leanimport/check.go", "case r == '.' && !escaped:", "case r == '.':"),
    ("leanimport maps an executable root for importers", "leanimport/lake.go", "\t\t\tif t.kind == \"exe\" {\n\t\t\t\tadd(", "\t\t\tif false {\n\t\t\t\tadd("),
    ("leanimport ignores srcDir", "leanimport/lake.go", "return path.Join(p.repo, p.dir, src)", "return path.Join(p.repo, p.dir)"),
    ("leanimport lets A.+ hold A", "leanimport/lake.go", "isPrefix(root, module) && len(root) < len(module)", "isPrefix(root, module)"),
    ("leanimport calls an answer with unexamined packages unique", "leanimport/lake.go", "complete = complete && p.mapping == \"toml\"", "complete = true"),
    ("leanimport follows a .. component", "leanimport/lake.go", " && s != \"..\"", ""),
    ("leanimport hides a target with no file", "leanimport/lake.go", "\t\t\t\tadd(&reasons, \"no-file:\"+name)\n", ""),
    ("a leanimport label calls a cheat fixture source", "leanimport/testdata/mitos/files.tsv", "Plugins/ToyRequire.lean\tcheat", "Plugins/ToyRequire.lean\tsource"),
    ("a leanimport label loses the meta import of a repeated name", "leanimport/testdata/mitos/imports.tsv", "bench-4\tmitos\teval/score/GoImportBench.lean\t-\t77:meta\t82:import\t-\t89:Score.GoImport\tScore|GoImport\n", ""),
    ("a leanimport label calls a meta import ordinary", "leanimport/testdata/headers/imports.tsv", "repeated-2\tcases\trepeated.lean\t-\t22:meta\t", "repeated-2\tcases\trepeated.lean\t-\t-\t"),
    ("a leanimport span counts characters", "leanimport/testdata/headers/imports.tsv", "38:import\t-\t45:Δelta.x₁", "32:import\t-\t39:Δelta.x₁"),
    ("a leanimport label loses one of two providers", "leanimport/testdata/workspace/answers.tsv", "app\tapp-6\tright/Common\tright\tCommon/Both.lean\n", ""),
    ("a leanimport label merges the two Main modules", "leanimport/testdata/mitos/modules.tsv", "run\tmitos-run/mitos-run\tmitos\trun/Main.lean\tMain", "run\tmitos-run/mitos-run\tmitos\tgate/Main.lean\tMain"),
    ("a leanimport label closes the gap of the pinned packages", "leanimport/testdata/mitos/outcomes.tsv", "score\tbench-1\tone\tno", "score\tbench-1\tone\tyes"),
    ("a new pinned import has no label", "leanimport/testdata/mitos/repos/mitos/run/Main.lean", "import MitosRun\n", "import MitosRun\nimport MitosRun.Tables\n"),
    ("leandecl reads one level of nested comments", "leandecl/source.go", "depth, n = depth+1, n+2", "depth, n = depth, n+2"),
    ("leandecl calls the holes of a string text", "leandecl/source.go", "case src[i] == '{' && interpolated:", "case false:"),
    ("leandecl starts a body at the := of a binder", "leandecl/source.go", "if depth == 0 && body", "if body"),
    ("leandecl misses the metadata of an old import", "leandecl/check.go", "\t\t\tif c {\n\t\t\t\twhy", "\t\t\tif c && false {\n\t\t\t\twhy"),
    ("leandecl trusts metadata of another toolchain", "leandecl/check.go", "if e.toolchain != r[6] {", "if false {"),
    ("leandecl reads a proof in an exported artifact", "leandecl/check.go", " && (r[1] == \"type\" || b[8] == \"private\")", ""),
    ("leandecl calls a partial inventory complete", "leandecl/check.go", "if !e.complete {", "if false {"),
    ("leandecl swaps code before the substitution", "leandecl/check.go", "at.at < d.name.at", "at.at >= 0"),
    ("a leandecl label gives a stub use to the implementation", "leandecl/testdata/mitos/uses.tsv", "245:Mitos.Impl.resolve\treference\tresolve-stub", "245:Mitos.Impl.resolve\treference\tresolve"),
    ("a leandecl label calls a proof use a type use", "leandecl/testdata/mitos/uses.tsv", "resolve\tresolve-eq\tproof", "resolve\tresolve-eq\ttype"),
    ("a leandecl label calls a generated obligation a reference", "leandecl/testdata/mitos/uses.tsv", "Mitos.CompleteWrt\tstring:obligation", "Mitos.CompleteWrt\treference"),
    ("a leandecl label calls a comment a reference", "leandecl/testdata/cases/uses.tsv", "42:Demo.Impl.pick\tcomment\t-", "42:Demo.Impl.pick\treference\tpick"),
    ("a leandecl span counts characters", "leandecl/testdata/cases/uses.tsv", "420:pick", "415:pick"),
    ("a leandecl label loses a use of the lemma", "leandecl/testdata/mitos/uses.tsv", "cheats-1\tmitos\tgate/MitosGate/Cheats.lean\t34569:List.mapM_eq_ok_iff_forall₂\treference\tlemma\tmapM-map-ok\tproof\n", ""),
    ("a leandecl label loses an unexamined module", "leandecl/testdata/mitos/unexamined.tsv", "study\tchallenge\tmitos\tcore/Challenge/Resolver.lean\tno-metadata\n", ""),
    ("a leandecl label calls none-found an examined absence", "leandecl/testdata/cases/outcomes.tsv", "stale-othr\tstale\tdemo\tothr-pick\treferences\tnone-found\tpart\tunexamined", "stale-othr\tstale\tdemo\tothr-pick\treferences\tnone-found\tall\t-"),
    ("a leandecl label runs the replaced resolver", "leandecl/testdata/mitos/compiled.tsv", "run\tbuild\tresolve\tindexed\tindexed", "run\tbuild\tresolve\tresolve\t-"),
    ("a leandecl label links a stub to another theorem", "leandecl/testdata/mitos/links.tsv", "stub-sound\tsound", "stub-sound\tcomplete"),
    ("leandecl looks for stale direct imports only", "leandecl/check.go", "out, todo = append(out, m), append(todo, m)", "out = append(out, m)"),
    ("leandecl says that a declaration holds what its helper holds", "leandecl/check.go", "if !l.holds(r[0], r[1], constant) {", "if false {"),
    ("a leandecl label calls a decoy a reference without a dependency", "leandecl/testdata/mitos/uses.tsv", "2436:CompleteWrt\tother\t-", "2436:CompleteWrt\treference\tcomplete-wrt"),
    ("a leandecl label gives a quoted name to another constant", "leandecl/testdata/cases/uses.tsv", "793:Demo.Impl.pick\tquoted\tpick", "793:Demo.Impl.pick\tquoted\tothr-pick"),
    ("a leandecl label runs a constant that the definition does not hold", "leandecl/testdata/mitos/compiled.tsv", "score\tscore\tresolve\tresolve\t-", "score\tscore\tlemma\tlemma\t-"),
    ("a new pinned use has no label", "leandecl/testdata/mitos/repos/mitos/run/MitosRun/Output.lean", "Impl.resolve", "Impl.resolve, Impl.resolve"),
]

env = dict(os.environ, GOTOOLCHAIN="local", GOWORK="off", GOENV="off", GOFLAGS="", GOPROXY="off", CGO_ENABLED="0")
# Four at a time, each in a folder of its own: go test -count=1 runs serially 175 s, 4 at a time 68 s.
JOBS = 4


def run(i, mutant):
    name, file, old, new = mutant
    dir = work / str(i)
    shutil.copytree(src, dir)
    p = dir / file
    text = p.read_text()
    assert text.count(old) == 1, (name, old)
    p.write_text(text.replace(old, new))
    package = "./" + file.split("/")[0] if "/" in file else "."
    # One failing test catches the mutant, so -failfast skips only tests that cannot change the verdict.
    r = subprocess.run(["go", "test", "-count=1", "-failfast", package], cwd=dir, env=env, capture_output=True, text=True)
    shutil.rmtree(dir)
    return r.returncode != 0


if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
    killed = list(pool.map(run, range(len(mutants)), mutants))
caught = 0
for (name, _, _, _), k in zip(mutants, killed):
    caught += k
    print(f"{'caught' if k else 'MISSED'}: {name}")
print(f"{caught} of {len(mutants)} mutants caught")
sys.exit(0 if caught == len(mutants) else 1)
