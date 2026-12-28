"""Run the trusted Land adapter on the same offline grammar as PR.Commands."""
import json
import sys
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, ".github/scripts/land-command")
import land

stamp = "2026-01-02T03:04:05Z"
later = "2026-01-02T03:04:06Z"
owner = dict(id=land.OWNER_ID, login="kitimark", type="User")
repo = dict(id=land.REPO_ID, owner=owner, full_name=land.REPO)
pr_url = land.API + "/pulls/42"
first = dict(id=8, body="/land", user=owner, created_at=stamp, updated_at=stamp,
             issue_url=land.API + "/issues/42")
env = dict(GITHUB_REPOSITORY=land.REPO, GITHUB_EVENT_NAME="issue_comment", GITHUB_ACTOR="kitimark",
           GITHUB_REF="refs/heads/main", GITHUB_RUN_ATTEMPT="1", GITHUB_ACTOR_ID=str(land.OWNER_ID))


def event(comment):
    return dict(action="created", issue=dict(number=42, state="open", pull_request=dict(url=pr_url)),
                repository=repo, sender=owner, comment=comment)


def refuses(fn, reason):
    try:
        fn()
    except land.Stop as stop:
        assert reason in str(stop), stop
    else:
        raise AssertionError(f"expected Land to stop: {reason}")


def check():
    for case in json.loads(Path("tools/PRTest/grammar.json").read_text(encoding="utf8")):
        body = case["body"]
        assert (land.word(body) or "") == case["land"], repr(body)
        original = dict(first, body=body)
        if case["land"] == "/land":
            assert land.owner_event(env, event(original)) == 42
            land.visible(42, 8, stamp, [original])
        else:
            refuses(lambda: land.owner_event(env, event(original)), "fresh original")
            refuses(lambda: land.visible(42, 8, stamp, [original]), "missing or edited")
        for updated in (stamp, later):
            rows = [dict(original, id=9, updated_at=updated), first]
            if case["land"]:
                refuses(lambda: land.visible(42, 8, stamp, rows), "withdrew or replaced")
            else:
                land.visible(42, 8, stamp, rows)
    print("grammar and visibility")

    edited = dict(first, updated_at=later)
    refuses(lambda: land.owner_event(env, event(edited)), "fresh original")
    refuses(lambda: land.visible(42, 8, stamp, [edited]), "missing or edited")
    hold = dict(first, id=9, body="/hold")
    retry = dict(first, id=10)
    rows = [first, hold, retry, dict(first, id=11, body="/bench full")]
    refuses(lambda: land.visible(42, 8, stamp, rows), "withdrew or replaced")
    land.visible(42, 10, stamp, rows)
    land.visible(42, 8, stamp, [first, dict(hold, user=dict(owner, id=1)),
                               dict(hold, id=10, performed_via_github_app={"id": 1})])
    print("edits, identities, holds and retries")

    head, base = "a" * 40, "b" * 40
    pull = dict(number=42, state="open", draft=False, auto_merge=None, base=dict(ref="main", repo=repo),
                head=dict(sha=head, ref="topic", repo=repo))
    activity = dict(ref="refs/heads/topic", after=head, timestamp="2026-01-02T03:04:04Z")
    tip = dict(type="commit", sha=head)
    fake = {"pulls/42": pull, "git/ref/heads/main": dict(ref="refs/heads/main", object=dict(type="commit", sha=base)),
            "git/ref/heads/topic": dict(ref="refs/heads/topic", object=tip),
            "activity?ref=refs%2Fheads%2Ftopic&direction=desc&per_page=1": [activity],
            "stacks?pull_request=42&per_page=100": []}
    with patch.object(land, "get", lambda path, repository=None: fake[path]):
        req = land.authorization(env, event(first))
        assert land.current(req, {42: head})
        with patch.dict(pull, auto_merge={"enabled_by": owner}):
            refuses(lambda: land.current(req, {42: head}), "already enabled")
        activity["timestamp"] = stamp
        refuses(lambda: land.authorization(env, event(first)), "changed at or after")
        tip["sha"] = "c" * 40
        refuses(lambda: land.current(req, {42: head}), "branch moved")
        tip["sha"] = head
        pull["head"]["sha"] = "d" * 40
        refuses(lambda: land.current(req, {42: head}), "head moved")
    print("changed heads")


with patch.object(land.subprocess, "run", side_effect=AssertionError("unexpected subprocess")), \
     patch.object(land.http.client, "HTTPSConnection", side_effect=AssertionError("unexpected HTTP")):
    check()
