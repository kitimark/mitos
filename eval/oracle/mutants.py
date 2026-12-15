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
    r = subprocess.run(["go", "test", "-count=1", "./..."], cwd=dir, env=env, capture_output=True, text=True)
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
