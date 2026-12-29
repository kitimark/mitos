#!/usr/bin/env python3
"""Show that a move of code changed no answer: the program from before the move against the one after it.
   tests-diff.py <old mitos> <cli folder with the new build> [suite...]

1. `suites`: a stand-in takes the place of `mitos` for the test driver. It runs both programs for each question that a suite
   asks (`ask`, `checks`, `rules`, `doctor`, `--help`), compares the whole output and the exit code, and gives the new one back.
   So each project that a suite makes is a case, and all of the text counts and not only the parts that the suite looks at.
   `run` and `setup` change what is there, so only the new program runs them.
2. `repo`: both answer questions about this repository itself.
It ends with 1 if something differs, or if fewer than 20 answers were compared."""
import os, subprocess, sys, time, pathlib, shutil, tempfile
old, cli, suites = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve(), sys.argv[3:]
SHIM = '''#!/usr/bin/python3
import os, re, subprocess, sys
OLD, NEW, OUT = %r, %r, %r
args = sys.argv[1:]
if (args[:1] or [""])[0] not in ("ask", "checks", "rules", "doctor", "--help"): os.execv(NEW, [NEW] + args)
a, b = (subprocess.run([p] + args, capture_output=True) for p in (OLD, NEW))
said = lambda r: b"\\n".join(l for l in r.stderr.split(b"\\n") if b"building the reader" not in l)
same = (a.returncode, a.stdout, said(a)) == (b.returncode, b.stdout, said(b))
with open(OUT, "ab") as f:
    f.write(("same " if same else "DIFF ").encode() + repr((os.getcwd(), args)).encode() + b"\\n")
    if not same:
        for n, r in (("old", a), ("new", b)):
            f.write(("  --- %%s, exit %%d\\n" %% (n, r.returncode)).encode() + (r.stdout + r.stderr)[:3000] + b"\\n")
sys.stdout.buffer.write(b.stdout); sys.stderr.buffer.write(a.stderr if b"building" in a.stderr else b.stderr)
sys.exit(b.returncode)
'''
tmp = pathlib.Path(tempfile.mkdtemp()); out = tmp/'out'; out.touch()
# A copy of the build's `bin`, so that no build of Lake sees the stand-in. The driver finds `cli/` from its own path.
fake = tmp/'cli'; (fake/'.lake/build/bin').mkdir(parents=True)
for e in cli.iterdir():
    if e.name != '.lake': (fake/e.name).symlink_to(e)
for e in cli.parent.iterdir():
    if e.name not in ('.git', 'cli'): (tmp/e.name).symlink_to(e)
new = tmp/'mitos-new'; shutil.copy(os.environ.get('NEW', cli/'.lake/build/bin/mitos'), new)
shim = fake/'.lake/build/bin/mitos'; shim.write_text(SHIM % (str(old), str(new), str(out))); shim.chmod(0o755)
print(tmp)
def count(): t = out.read_text(errors='replace'); return t.count('same (') , t.count('DIFF (')
t0 = time.time()
if suites:
    driver = fake/'.lake/build/bin/mitos-cli-test'; shutil.copy(cli/'.lake/build/bin/mitos-cli-test', driver)
    r = subprocess.run([driver, *suites, '--jobs', '1'], capture_output=True, text=True); print(r.stdout, r.stderr)
    print('suites:', '%d same, %d differ' % count(), f'{time.time()-t0:.0f} s')
root = cli.parent; t1 = time.time(); before = sum(count())
fs = subprocess.run(['git', 'ls-files'], cwd=root, capture_output=True, text=True).stdout.split('\n')[:-1]
qs = [['checks', *fs[i::40][:12], *j] for i in range(8) for j in ([], ['--json', '--all'])]
qs += [['doctor'], ['--help'], ['checks', *[f for f in fs if f.startswith('cli/')], '--all'], ['checks', 'no.such'], ['ask'], ['rules']]
# A file that sets how a package is built, each alone, since a list of files hides which one led to a check.
qs += [['checks', f] for f in fs if f.split('/')[-1] in ('lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json')][::3]
for q in qs: subprocess.run([shim, *q], cwd=root, capture_output=True)
print('repo:', sum(count()) - before, 'answers', f'{time.time()-t1:.0f} s')
same, diff = count(); print(f'{same} same, {diff} differ')
if diff: print(out.read_text(errors='replace').split('DIFF', 1)[1][:3000])
shutil.rmtree(tmp, ignore_errors=True)
sys.exit(diff > 0 or same < 20)
