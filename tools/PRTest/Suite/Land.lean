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
event = dict(repository=dict(full_name=land.REPO, id=land.REPO_ID, owner=user),
             issue=dict(number=42, state='open', pull_request=dict(url=f'{land.API}/pulls/42')),
             comment=first, sender=user, action='created')
env = dict(GITHUB_REPOSITORY=land.REPO, GITHUB_EVENT_NAME='issue_comment',
           GITHUB_REF='refs/heads/main', GITHUB_RUN_ATTEMPT='1',
           GITHUB_ACTOR_ID=str(land.OWNER_ID), GITHUB_ACTOR=user['login'])

class Clock(land.datetime):
    @classmethod
    def now(cls, zone):
        return cls(2026, 1, 2, 3, 4, 6, tzinfo=zone)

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

with (patch.object(land, 'sleep', advance), patch.object(land, 'uniform', return_value=1.125),
      patch.object(subprocess, 'run', read), patch.object(land, 'datetime', Clock)):
    pr = land.owner_event(env, event)
    print('event', pr)
    rows = land.comments(pr, stamp)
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
  let transcript := "event 42\nread 0\n" ++
    "GET issues/42/comments attempt 1 failed (gh exit 1), retrying in 2.25s\nread 2.25\n" ++
    "GET issues/42/comments recovered on attempt 2\nvisible\nwithdrawn\n"
  expect "Land retries with jitter and only the hold withdraws the request"
    (out.exitCode == 0 && out.stdout == transcript)
    s!"exit {out.exitCode}: {out.stdout}{out.stderr}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end PRTest.Suite.Land
