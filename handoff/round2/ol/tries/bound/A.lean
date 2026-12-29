structure S where
  n : Nat
def S.small (s : S) : Bool := s.n < 5
variable (n : Nat)
