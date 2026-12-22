module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire

def prefixChars : List Char := "require ".toList

def fact (o : Nat) (name : List Char) : Mitos.Fact :=
  { kind := .provides
    ident := { kind := "toy", key := String.ofList name }
    span := { start := o + String.utf8Len prefixChars, len := String.utf8Len name } }

def model : Mitos.Model where
  emits := [⟨.provides, "toy", .runtime⟩]
  Holds s f := ∃ o name, (o, prefixChars ++ name) ∈ Mitos.lines s.toList ∧ f = fact o name

end Models.ToyRequire
