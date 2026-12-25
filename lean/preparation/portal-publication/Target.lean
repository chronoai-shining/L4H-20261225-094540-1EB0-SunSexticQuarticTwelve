import Mathlib.Init

def wishpool_target_prop : Prop :=
  ∀ a b m : Nat, (a, b, m) ∈
    ([(1, 7, 64), (1, 11, 12), (1, 11, 60), (2, 1, 25), (2, 1, 65), (2, 11, 4),
      (2, 11, 20), (2, 11, 60), (4, 2, 9), (4, 7, 64), (5, 11, 60), (6, 1, 10)] : List (Nat × Nat × Nat)) →
    ∀ n : Nat, ∃ x y z w : Nat,
      m * n = m * (a * x ^ 6 + y ^ 2) + b * z ^ 4 + w ^ 2
