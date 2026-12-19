module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import TestSupport.Offline

@[expose] public section

/-!
Replay a synthetic request against Land's real read and visibility logic. The fake
GitHub transport permits only the expected read. The clock advances without waiting.
Check the complete transcript as well as the adapter's exit status.
-/
namespace PRTest.Suite.Land

open MitosGateTest

def replay := r#"
import json, os, subprocess, sys
from unittest.mock import patch
sys.path.insert(0, '.github/scripts/land-command')
import land

assert not any(k.startswith(('GH_', 'GITHUB_')) for k in os.environ)
stamp = '2026-01-02T03:04:05Z'
user = dict(id=land.OWNER_ID, type='User', login='kitimark')
first = dict(id=1, user=user, body='/land', created_at=stamp, updated_at=stamp,
             issue_url=f'{land.API}/issues/42')
clock = 0
def advance(seconds):
    global clock
    clock += seconds

def read(argv, **kwargs):
    assert argv == ['gh', 'api', '--hostname', 'github.com', '--method', 'GET', '-H',
                    'Cache-Control: no-cache', '--paginate', '--slurp',
                    f'repos/{land.REPO}/issues/42/comments?since=2026-01-02T03:04:04Z&per_page=100']
    print('read', clock)
    if clock == 0:
        return subprocess.CompletedProcess(argv, 1, '', 'try again')
    later = dict(first, id=2, body='/bench full')
    return subprocess.CompletedProcess(argv, 0, json.dumps([[first], [later]]), '')

with patch.object(land, 'sleep', advance), patch.object(subprocess, 'run', read):
    rows = land.comments(42, stamp)
    land.visible(42, 1, stamp, rows)
    print('visible')
    try:
        land.visible(42, 1, stamp, rows + [dict(first, id=3, body='/hold')])
    except land.Stop as stop:
        print(stop.notice)
"#

def run (ctx : Context) : CheckM Unit := do
  TestSupport.tracked ctx.root #[".github/scripts/land-command/land.py", "gate/land_local_git.py"]
  let out ← TestSupport.offline ctx.root "python3" #["-IB", "-c", replay]
  expect "Land retries at two seconds and only the hold withdraws the request"
    (out.exitCode == 0 && out.stdout == "read 0\nread 2\nvisible\nwithdrawn\n")
    s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end PRTest.Suite.Land
