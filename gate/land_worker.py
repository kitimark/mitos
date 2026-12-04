import fcntl
import json
import sqlite3
from contextlib import closing, contextmanager
from dataclasses import asdict, dataclass, replace
from uuid import uuid4

from land_local_git import GitError, MissingCandidate, ReplayConflict, valid_commit_id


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

    def readable(self, owner):
        if isinstance(self.body, str) and self.body not in ("/land", "/hold"):
            return True
        if self.native is False or (positive_id(self.actor) and self.actor != owner):
            return True
        return (isinstance(self.body, str) and self.native is True and positive_id(self.actor)
                and self.actor == owner and positive_id(self.pr))


@dataclass(frozen=True)
class Checks:
    pr: int
    base: str
    head: str
    checkout: str
    result: str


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


def positive_id(value):
    return type(value) is int and value > 0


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

    def usable(self, after):
        return (self.complete is True and positive_id(self.repo) and positive_id(self.owner)
                and counter(self.through) and counter(self.revision) and valid_commit_id(self.main)
                and all(positive_id(p.pr) and positive_id(p.source_repo) and isinstance(p.ref, str) and p.ref
                        and isinstance(p.target, str) and p.target and valid_commit_id(p.head)
                        and counter(p.generation)
                        and counter(p.lifecycle) and all(type(flag) is bool for flag in (p.open, p.draft, p.stacked))
                        for p in self.pulls)
                and all(positive_id(c.id) and c.id <= self.through for c in self.comments)
                and len({p.pr for p in self.pulls}) == len(self.pulls)
                and len({c.id for c in self.comments}) == len(self.comments)
                and all(c.readable(self.owner) for c in self.comments if c.id > after))


@dataclass(frozen=True)
class Activation:
    repo: int
    owner: int
    through: int
    slot: str = ""
    pin_version: int = 0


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

    def matches(self, entry, pull, main):
        return (self.command == entry.command and self.pr == pull.pr and self.ref == pull.ref
                and self.before == pull.head and self.generation == pull.generation and self.base == main)


@dataclass(frozen=True)
class Pin:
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
        if not snapshot.usable(snapshot.through):
            raise ValueError("activation requires a complete authority snapshot")
        save(db, activation=Activation(snapshot.repo, snapshot.owner, snapshot.through, uuid4().hex, 1))


def queue(snapshot, through, accepted):
    pulls = {p.pr: p for p in snapshot.pulls
             if p.open is True and p.draft is False and p.stacked is False and p.target == "main"
             and p.source_repo == snapshot.repo and p.ref and p.ref.casefold() != "main"}
    requests = {}
    for c in sorted(snapshot.comments, key=lambda c: c.id):
        if c.id <= through or c.native is not True or c.actor != snapshot.owner or c.body not in ("/land", "/hold"):
            continue
        p = pulls.get(c.pr)
        if p is None:
            continue
        if c.body == "/hold":
            requests.pop(c.pr, None)
        elif (c.body == "/land" and c.ref == p.ref and counter(c.generation)
              and counter(c.lifecycle) and c.lifecycle == p.lifecycle):
            current = Accepted(c.id, p.pr, p.ref, p.head, p.generation, p.lifecycle)
            if (c.head == p.head and c.generation == p.generation) or current == accepted.get(p.pr):
                requests.setdefault(c.pr, current)
    return [(entry, pulls[entry.pr]) for entry in sorted(requests.values(), key=lambda a: a.command)]


def settle(db, offer, receipt, success):
    if (not isinstance(receipt, Receipt) or receipt.offer != offer or type(receipt.merged) is not bool
            or not positive_id(receipt.offer.pr) or not positive_id(receipt.offer.command)):
        return "uncertain"
    save(db, submitted=None)
    return success if receipt.merged else "changed"


def release_pin(db, git, slot, pin):
    git.release(slot, pin.candidate)
    save(db, cleanup=None)


def finish_replay(db, git, slot, replay, **facts):
    pin = Pin(replay.candidate)
    save(db, replay=None, retiring=None, cleanup=pin, **facts)
    release_pin(db, git, slot, pin)


def retire_replay(db, source, snapshot, git, slot, replay):
    save(db, replay=None, retiring=replay)
    if source.fence_replay(snapshot, replay) is not True:
        return False
    finish_replay(db, git, slot, replay)
    return True


def advance(db, source, git, activation, snapshot):
    legacy = fact(db, "accepted", Accepted)
    if legacy:
        save(db, accepted=None, **{f"accepted:{legacy.pr}": legacy})
    rows = db.execute("SELECT value FROM facts WHERE name LIKE 'accepted:%'")
    bindings = [Accepted(**json.loads(value)) for value, in rows]
    accepted = {item.pr: item for item in bindings}
    retiring = fact(db, "retiring", Replay)
    replay = retiring or fact(db, "replay", Replay)
    if activation.pin_version == 0:
        if activation.slot and not replay:
            for binding in bindings:
                git.release(activation.slot, binding.head)
        slot = activation.slot if replay and activation.slot else uuid4().hex
        activation = replace(activation, slot=slot, pin_version=1)
        save(db, activation=activation)
    slot = activation.slot
    cleanup = fact(db, "cleanup", Pin)
    if cleanup:
        release_pin(db, git, slot, cleanup)

    if replay:
        p = next((p for p in snapshot.pulls if p.pr == replay.pr), None)
        if (p and p.replay_id == replay.id and p.ref == replay.ref and p.head == replay.candidate
                and p.generation == replay.generation + 1):
            confirmed = replace(accepted[p.pr], head=p.head, generation=p.generation)
            accepted[p.pr] = confirmed
            finish_replay(db, git, slot, replay, **{f"accepted:{p.pr}": confirmed})
            replay = None

    entries = queue(snapshot, activation.through, accepted)
    if replay and (retiring or not any(replay.matches(entry, pull, snapshot.main) for entry, pull in entries)):
        if not retire_replay(db, source, snapshot, git, slot, replay):
            return "uncertain"
        replay = None
    active = {entry for entry, _ in entries}
    expired = {f"accepted:{item.pr}": None for item in accepted.values()
               if item not in active and (replay is None or item.pr != replay.pr)}
    if expired:
        save(db, **expired)

    for current, pull in entries:
        if git.tip("main") != snapshot.main or git.tip(pull.ref) != pull.head:
            return "changed"
        if replay and replay.matches(current, pull, snapshot.main):
            try:
                git.pin(slot, replay.candidate)
            except MissingCandidate:
                if not retire_replay(db, source, snapshot, git, slot, replay):
                    return "uncertain"
                replay = None
            else:
                return "replayed" if source.publish(snapshot, replay, git) else "changed"
        try:
            candidate = git.rebase(pull.head, snapshot.main)
        except ReplayConflict:
            continue
        if candidate == pull.head:
            checks = pull.checks
            if (not isinstance(checks, Checks) or not positive_id(checks.pr)
                    or (checks.pr, checks.base, checks.head, checks.checkout) !=
                    (pull.pr, snapshot.main, candidate, candidate)):
                return "wait"
            if checks.result == "failure":
                continue
            if checks.result != "success":
                return "wait"
        if replay:
            if not retire_replay(db, source, snapshot, git, slot, replay):
                return "uncertain"
            replay = None
        if candidate != pull.head:
            replay = Replay(uuid4().hex, pull.pr, current.command, pull.ref, pull.head,
                            pull.generation, snapshot.main, candidate)
            save(db, cleanup=Pin(candidate))
            git.pin(slot, candidate)
            save(db, cleanup=None, replay=replay, **{f"accepted:{pull.pr}": current})
            return "replayed" if source.publish(snapshot, replay, git) else "changed"
        offer = Offer(uuid4().hex, pull.pr, current.command, pull.ref, snapshot.main, candidate)
        save(db, submitted=offer)
        return settle(db, offer, source.rebase_merge(snapshot, offer), "submitted")
    return "idle"


def reconcile(path, source, git):
    with journal(path) as db:
        activation = fact(db, "activation", Activation)
        if activation is None:
            raise ValueError("Land requires fresh activation")
        snapshot = source.snapshot()
        if (not snapshot.usable(activation.through)
                or (snapshot.repo, snapshot.owner) != (activation.repo, activation.owner)
                or snapshot.through < activation.through):
            return "wait"
        try:
            submitted = fact(db, "submitted", Offer)
            if submitted:
                return settle(db, submitted, source.receipt(submitted), "recovered")
            return advance(db, source, git, activation, snapshot)
        except GitError:
            return "wait"
        except TimeoutError:
            return "uncertain"
