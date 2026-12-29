def total (xs : List Nat) : Nat := go xs 0
where
  go : List Nat → Nat → Nat
    | [], n => n
    | x :: xs, n => go xs (n + x)

structure Box where
  n : Nat

def Box.get (b : Box) : Nat := b.n
