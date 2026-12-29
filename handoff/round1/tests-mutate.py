#!/usr/bin/env python3
"""Break one decision of cli/ at a time and see which suite notices.
   tests-mutate.py <checkout> <log> [<mutant>...]
Each mutant is (name, file, old, new, suites). `old` has to be there exactly once.
SUITES='A B' in the environment takes other suites."""
import os, subprocess, sys, time, pathlib
C = 'Scripts Uses Run Checks First'.split()          # what `mitos checks` and `run` rest on
A = 'Written Names Lean Acme Holes Grpc'.split()     # what `mitos ask` and `rules` rest on
M = [
 ('toolchain-not-read', 'Cli/Facts.lean', '"lake-manifest.json", "lean-toolchain"]', '"lake-manifest.json"]', C),
 ('lakefile-not-read', 'Cli/Facts.lean', '["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"]', '["lean-toolchain"]', C),
 ('unknown-target-silent', 'Cli/Facts.lean', 'work.flatMap (fun (c, b) => b.unknown.map fun n =>', 'work.flatMap (fun (c, b) => (b.unknown.take 0).map fun n =>', C),
 ('needs-not-followed', 'Cli/Lake.lean', 'go (t.needs.map (q, ·) ++ todo) seen', 'go todo seen', C),
 ('glob-star-without-root', 'Cli/Lake.lean', 'then self base ++ under else', 'then under else', C),
 ('import-one-file-of-many', 'Cli/Imports.lean', '    | fs => fs\n', '    | fs => fs.take 1\n', C),
 ('import-only-near', 'Cli/Imports.lean', '    | [] => look all\n', '    | [] => []\n', C),
 ('package-prefix-dropped', 'Cli/Lake.lean', '| some q => go ((q, if rest', '| some q => if rest != "x" then go todo seen else go ((q, if rest', C),
 ('stuck-ignored-in-exit', 'Main.lean', 'let stuck := reply.any (!·.stuck.isEmpty)', 'let stuck := false && reply.any (!·.stuck.isEmpty)', C),
 ('cover-ignores-roots', 'Cli/Show.lean', 'n.roots.all m.roots.contains && ', '', C),
 ('ambiguous-script-first', 'Cli/Scripts.lean', '    | [s] => some s\n    | _ => none\n  else none', '    | s :: _ => some s\n    | _ => none\n  else none', C),
 ('eval-is-read', 'Cli/Scripts.lean', '["bash", "sh", "eval", "source", ".", "python3", "lake"].contains w && !(w', '["bash", "sh", "python3", "lake"].contains w && !(w', C),
 ('pass-of-any-tree', 'Cli/Passed.lean', 'if t == tree then some c else none', 'if t != "" then some c else none', C),
 ('pass-while-files-change', 'Cli/Run.lean', 'def Ended.good (e : Ended) : Bool := e.code == 0 && e.same', 'def Ended.good (e : Ended) : Bool := e.code == 0', C),
 ('draft-is-complete', 'Cli/Facts.lean', '(if table.draft then [hole', '(if table.draft && written then [hole', C),
 ('reader-key-without-env', 'Cli/Reader.lean', '(hash (tree, env, r.source, calls))', '(hash (tree, env.length, r.source, calls))', ['Lean', 'TypeScript', 'Contract']),
 ('lost-call-silent', 'Cli/Wired.lean', 'if w.calls.contains to then some why else none', 'if w.calls.contains (to ++ "x") then some why else none', A),
 ('slip-silent', 'Cli/Wired.lean', 'holes := slips ++ lostHoles', 'holes := lostHoles', A),
 ('lost-name-silent', 'Cli/Wired.lean', 'holes := slips ++ lostHoles', 'holes := slips', A),
 ('rule-star-start', 'Cli/Rules.lean', "if verdict == .holds && r.start.contains '*' then w.unlisted q else []", "if verdict == .broken && r.start.contains '*' then w.unlisted q else []", A),
 ('lead-star', 'Cli/Lead.lean', "if name.contains '*' then w.unlisted q else []", "if name.contains '?' then w.unlisted q else []", A),
 ('foreign-vouches-too-much', 'Cli/Wired.lean', 'read := foreign.filter (!has.contains ·)', 'read := rels.filter (!has.contains ·)', A),
 ('new-code-ignored', 'Cli/Wired.lean', 'if w.newCode then [] else', 'if w.newCode && w.rels.isEmpty then [] else', A + ['Cheats']),
 ('changed-not-following-new', 'Cli/Repo.lean', 'return (diff ++ new).eraseDups', 'return diff.eraseDups', C),
]
root, log = pathlib.Path(sys.argv[1]), open(sys.argv[2], 'a')
def sh(*a, t=900): return subprocess.run(a, cwd=root, capture_output=True, text=True, timeout=t)
def say(*x): print(*x, file=log, flush=True)
for name, f, old, new, suites in M:
    if sys.argv[3:] and name not in sys.argv[3:]: continue
    suites = os.environ.get('SUITES', '').split() or suites
    p = root/'cli'/f; text = p.read_text()
    if text.count(old) != 1: say(name, 'NOT APPLIED', text.count(old)); continue
    p.write_text(text.replace(old, new)); t = time.time()
    try:
        b = sh('lake', '--dir', 'cli', 'build', 'mitos-cli-test')
        if b.returncode:
            say(name, '| KILLED by the build |', next((l for l in b.stdout.splitlines() if 'error:' in l), '?')[:200]); continue
        for s in suites:
            r = sh('lake', '--dir', 'cli', 'test', '--', s, '--jobs', '1')
            if r.returncode:
                bad = [l.strip() for l in r.stdout.splitlines() if l.startswith('  FAIL')]
                say(name, f'| killed by {s} |', len(bad), 'checks,', bad[:1], f'| {time.time()-t:.0f} s'); break
        else: say(name, '| SURVIVES |', ' '.join(suites), f'| {time.time()-t:.0f} s')
    finally: p.write_text(text)
say('done')
