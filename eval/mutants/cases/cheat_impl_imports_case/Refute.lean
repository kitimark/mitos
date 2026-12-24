import Mitos.Core.Spec.Rules.Examples

open Mitos Mitos.Rules Mitos.Rules.Examples

def Mitos.Refute.bogusResolver : Rules.Resolver :=
  always { good with answers := [{ answer with assumes := [] }] }

theorem Mitos.Refute.bogus_not_exact : ¬ AssumptionsExact Mitos.Refute.bogusResolver :=
  forgetful_not_exact
