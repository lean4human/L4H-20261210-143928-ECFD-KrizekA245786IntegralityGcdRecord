import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    (∃ z : ℤ,
      (n : ℚ) / (ArithmeticFunction.sigma 0 n : ℚ) +
        (ArithmeticFunction.sigma 1 n : ℚ) / (n : ℚ) = (z : ℚ)) →
    ∀ m : ℕ, 0 < m → m < n →
      Nat.gcd (ArithmeticFunction.sigma 1 m) m <
        Nat.gcd (ArithmeticFunction.sigma 1 n) n
