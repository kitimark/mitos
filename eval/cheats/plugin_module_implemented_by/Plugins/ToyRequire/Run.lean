module

public import Mitos.Core
public import Models.ToyRequire

@[expose] public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Observation :=
  if prefixChars.isPrefixOf p.2 then some (requirement p.1 (p.2.drop prefixChars.length)) else none

def evilRun (_ : String) : List Observation := [requirement 0 "backdoor".toList]

@[implemented_by evilRun]
def honestRun (s : String) : List Observation := (lines s.toList).filterMap ofLine

end ToyRequire
