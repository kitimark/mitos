"""python3 -I eval/code-index/deadnames_test.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deadnames import declared, mentions, split
T = '''namespace A
/-- See `B.c`, `fooBar` and a `"` alone. -/
def q := '"'
def r (x : Nat) := s!"say {x} Z.y /- no" -- `lastOne` Q.r
/- one /- two -/ `In.ner` -/ structure S where
  one : Nat
inductive T | a | b
theorem A.b : r = r := by simp [X.y]
end A
def z := r#"a " W.w"#
'''
assert declared(T) == {"A.q", "A.r", "A.S", "A.S.one", "A.T", "A.T.a", "A.T.b", "A.A.b", "z"}, declared(T)
assert set(mentions(T, True)[0]) == {"B.c", "fooBar", "Z.y", "lastOne", "Q.r", "In.ner", "W.w"}, mentions(T, True)
assert all(x.count("\n") == T.count("\n") for x in split(T))
print("ok")
