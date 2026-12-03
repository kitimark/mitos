from contextlib import closing
import json
import sqlite3
from typing import NamedTuple


def _merge_candidate(decision):
    if decision is None or decision.get("ordinary") is None:
        return None
    pin = decision["ordinary"]
    expected_plan = {"kind": "merge", "pr": pin["pr"], "head": pin["head"], "onto": pin["base"]}
    if decision["next"] != pin["pr"] or decision["plan"] != expected_plan:
        return None
    return json.dumps(pin, sort_keys=True)


class MergeState(NamedTuple):
    revision: int
    candidate: str | None
    receipt: str | None


class SimulatedMerge:
    def __init__(self, path, current):
        self.path = path
        self._execute("CREATE TABLE authority (revision INTEGER, candidate TEXT, receipt TEXT)")
        self._execute("INSERT INTO authority VALUES (0, ?, NULL)", _merge_candidate(current))

    def _execute(self, sql, *parameters):
        with closing(sqlite3.connect(self.path, isolation_level=None)) as connection:
            return connection.execute(sql, parameters).fetchall()

    def state(self):
        return MergeState(*self._execute("SELECT revision, candidate, receipt FROM authority")[0])

    def observe(self, decision):
        self._execute("UPDATE authority SET revision = revision + 1, candidate = ? WHERE receipt IS NULL",
                      _merge_candidate(decision))

    def merge(self, revision, decision):
        return bool(self._execute("""
            UPDATE authority SET receipt = candidate, candidate = NULL, revision = revision + 1
            WHERE revision = ? AND candidate = ? AND receipt IS NULL RETURNING receipt
        """, revision, _merge_candidate(decision)))
