import fcntl
import json
import sqlite3
from contextlib import closing, contextmanager
from dataclasses import asdict, dataclass, replace
from uuid import uuid4

from land_local_git import GitError


@dataclass(frozen=True)
class Comment:
    id: int
    pr: int
    body: str
    actor: int
    native: bool
    ref: str
    head: str
    generation: int
    lifecycle: int


@dataclass(frozen=True)
class Checks:
    pr: int
    base: str
    head: str
    checkout: str
    passed: bool


@dataclass(frozen=True)
class Pull:
    pr: int
    source_repo: int
    ref: str
    head: str
    generation: int
    lifecycle: int
    target: str
    open: bool
    draft: bool
    stacked: bool
    replay_id: str | None = None
    checks: Checks | None = None


def counter(value):
    return type(value) is int and value >= 0


@dataclass(frozen=True)
class Snapshot:
    repo: int
    owner: int
    revision: int
    through: int
    main: str
    comments: tuple[Comment, ...]
    pulls: tuple[Pull, ...]
    complete: bool

    def usable(self):
        return (self.complete is True and counter(self.repo) and self.repo > 0
                and counter(self.owner) and self.owner > 0 and counter(self.through)
                and counter(self.revision) and len({p.pr for p in self.pulls}) == len(self.pulls)
                and len({c.id for c in self.comments}) == len(self.comments)
                and all(counter(c.id) and 0 < c.id <= self.through for c in self.comments)
                and all(type(c.native) is bool and counter(c.actor) and c.actor > 0
                        for c in self.comments if c.body in ("/land", "/hold"))
                and all(counter(p.generation) and counter(p.lifecycle) for p in self.pulls))


@dataclass(frozen=True)
class Activation:
    repo: int
    owner: int
    through: int


@dataclass(frozen=True)
class Accepted:
    command: int
    pr: int
    ref: str
    head: str
    generation: int
    lifecycle: int


@dataclass(frozen=True)
class Replay:
    id: str
    pr: int
    command: int
    ref: str
    before: str
    generation: int
    base: str
    candidate: str


@dataclass(frozen=True)
class Offer:
    id: str
    pr: int
    command: int
    ref: str
    base: str
    candidate: str


@dataclass(frozen=True)
class Receipt:
    offer: Offer
    merged: bool


@contextmanager
def journal(path):
    with open(path, "a+b") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with closing(sqlite3.connect(path)) as db:
            db.execute("CREATE TABLE IF NOT EXISTS facts (name TEXT PRIMARY KEY, value TEXT NOT NULL)")
            yield db


def fact(db, name, record):
    row = db.execute("SELECT value FROM facts WHERE name = ?", (name,)).fetchone()
    return record(**json.loads(row[0])) if row else None


def save(db, **facts):
    with db:
        for name, value in facts.items():
            if value is None:
                db.execute("DELETE FROM facts WHERE name = ?", (name,))
            else:
                db.execute("INSERT OR REPLACE INTO facts VALUES (?, ?)", (name, json.dumps(asdict(value))))


def activate(path, source):
    with journal(path) as db:
        if fact(db, "activation", Activation):
            raise ValueError("Land is already activated")
        snapshot = source.snapshot()
        if not snapshot.usable():
            raise ValueError("activation requires a complete authority snapshot")
        save(db, activation=Activation(snapshot.repo, snapshot.owner, snapshot.through))


def front(snapshot, through, accepted):
    pulls = {p.pr: p for p in snapshot.pulls
             if p.open is True and p.draft is False and p.stacked is False and p.target == "main"
             and p.source_repo == snapshot.repo and p.ref and p.ref.casefold() != "main"}
    requests = {}
    for c in sorted(snapshot.comments, key=lambda c: c.id):
        p = pulls.get(c.pr)
        if p is None or c.id <= through or c.native is not True or c.actor != snapshot.owner:
            continue
        if c.body == "/hold":
            requests.pop(c.pr, None)
        elif (c.body == "/land" and c.ref == p.ref and counter(c.generation)
              and counter(c.lifecycle) and c.lifecycle == p.lifecycle):
            current = Accepted(c.id, p.pr, p.ref, p.head, p.generation, p.lifecycle)
            if (c.head == p.head and c.generation == p.generation) or current == accepted:
                requests.setdefault(c.pr, current)
    if requests:
        winner = min(requests.values(), key=lambda a: a.command)
        return winner, pulls[winner.pr]
    return None


def settle(db, offer, receipt, success):
    if not isinstance(receipt, Receipt) or receipt.offer != offer or type(receipt.merged) is not bool:
        return "uncertain"
    save(db, submitted=None)
    return success if receipt.merged else "changed"


def reconcile(path, source, git):
    with journal(path) as db:
        activation = fact(db, "activation", Activation)
        if activation is None:
            raise ValueError("Land requires fresh activation")
        snapshot = source.snapshot()
        if (not snapshot.usable() or (snapshot.repo, snapshot.owner) != (activation.repo, activation.owner)
                or snapshot.through < activation.through):
            return "wait"

        submitted = fact(db, "submitted", Offer)
        if submitted:
            try:
                receipt = source.receipt(submitted)
            except TimeoutError:
                return "uncertain"
            return settle(db, submitted, receipt, "recovered")

        accepted = fact(db, "accepted", Accepted)
        replay = fact(db, "replay", Replay)
        if replay:
            p = next((p for p in snapshot.pulls if p.pr == replay.pr), None)
            if (p and p.replay_id == replay.id and p.ref == replay.ref and p.head == replay.candidate
                    and p.generation == replay.generation + 1):
                accepted = replace(accepted, head=p.head, generation=p.generation)
                save(db, accepted=accepted, replay=None)
                replay = None

        entry = front(snapshot, activation.through, accepted)
        if entry is None:
            return "idle"
        current, pull = entry
        if current != accepted:
            save(db, accepted=current, replay=None)
            replay = None
        try:
            if git.tip("main") != snapshot.main or git.tip(pull.ref) != pull.head:
                return "changed"
            if replay and replay.base == snapshot.main:
                candidate = replay.candidate
            else:
                candidate = git.rebase(pull.head, snapshot.main)
            if candidate != pull.head:
                if replay is None or replay.base != snapshot.main:
                    replay = Replay(uuid4().hex, pull.pr, current.command, pull.ref, pull.head,
                                    pull.generation, snapshot.main, candidate)
                    save(db, replay=replay)
                return "replayed" if source.publish(snapshot, replay, git) else "changed"
            checks = pull.checks
            if (checks is None or checks.passed is not True
                    or checks != Checks(pull.pr, snapshot.main, candidate, candidate, True)):
                return "wait"
            offer = Offer(uuid4().hex, pull.pr, current.command, pull.ref, snapshot.main, candidate)
            save(db, submitted=offer)
            return settle(db, offer, source.rebase_merge(snapshot, offer), "submitted")
        except GitError:
            return "wait"
        except TimeoutError:
            return "uncertain"
