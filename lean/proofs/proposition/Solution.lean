-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target

-- Counterexample from D5.S0.Certificates.KrizekIntegralityGcdRecordRefutation.
private lemma sigma_n_product (k : ℕ) :
    ArithmeticFunction.sigma k 275890944 =
      (((((ArithmeticFunction.sigma k (2 ^ 8) * ArithmeticFunction.sigma k (3 ^ 1)) *
        ArithmeticFunction.sigma k (7 ^ 1)) * ArithmeticFunction.sigma k (19 ^ 1)) *
        ArithmeticFunction.sigma k (37 ^ 1)) * ArithmeticFunction.sigma k (73 ^ 1)) := by
  have hn : 275890944 =
      (((((2 ^ 8 * 3 ^ 1) * 7 ^ 1) * 19 ^ 1) * 37 ^ 1) * 73 ^ 1) := by
    norm_num
  rw [hn]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]

private lemma sigma_n : ArithmeticFunction.sigma 1 275890944 = 919636480 := by
  rw [sigma_n_product,
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 8) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 3) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 7) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 19) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 37) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 73) (i := 1) (by norm_num)]
  norm_num

private lemma tau_n : ArithmeticFunction.sigma 0 275890944 = 288 := by
  rw [sigma_n_product,
    ArithmeticFunction.sigma_zero_apply_prime_pow (p := 2) (i := 8) (by norm_num),
    ArithmeticFunction.sigma_zero_apply_prime_pow (p := 3) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_zero_apply_prime_pow (p := 7) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_zero_apply_prime_pow (p := 19) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_zero_apply_prime_pow (p := 37) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_zero_apply_prime_pow (p := 73) (i := 1) (by norm_num)]

private lemma sigma_m : ArithmeticFunction.sigma 1 142990848 = 571963392 := by
  have hm : 142990848 =
      (((((2 ^ 9 * 3 ^ 2) * 7 ^ 1) * 11 ^ 1) * 13 ^ 1) * 31 ^ 1) := by
    norm_num
  rw [hm]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 9) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 3) (i := 2) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 7) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 11) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 13) (i := 1) (by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (p := 31) (i := 1) (by norm_num)]
  norm_num

private lemma gcd_n : Nat.gcd 919636480 275890944 = 91963648 := by
  have hsum : 919636480 = 91963648 + 3 * 275890944 := by norm_num
  have hmul : 275890944 = 3 * 91963648 := by norm_num
  calc
    Nat.gcd 919636480 275890944 = Nat.gcd (91963648 + 3 * 275890944) 275890944 :=
      congrArg (fun a => Nat.gcd a 275890944) hsum
    _ = Nat.gcd 91963648 275890944 := Nat.gcd_add_mul_right_left 275890944 91963648 3
    _ = Nat.gcd 91963648 (3 * 91963648) := congrArg (Nat.gcd 91963648) hmul
    _ = 91963648 := Nat.gcd_mul_left_right 3 91963648

private lemma gcd_m : Nat.gcd 571963392 142990848 = 142990848 := by
  have hmul : 571963392 = 4 * 142990848 := by norm_num
  calc
    Nat.gcd 571963392 142990848 = Nat.gcd (4 * 142990848) 142990848 :=
      congrArg (fun a => Nat.gcd a 142990848) hmul
    _ = 142990848 := Nat.gcd_mul_left_left 4 142990848

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hclaim
  have hmember : ∃ z : ℤ,
      (275890944 : ℚ) / (ArithmeticFunction.sigma 0 275890944 : ℚ) +
        (ArithmeticFunction.sigma 1 275890944 : ℚ) / (275890944 : ℚ) = (z : ℚ) := by
    refine ⟨957958, ?_⟩
    rw [tau_n, sigma_n]
    norm_num
  have hrecord := hclaim 275890944 (by norm_num) hmember 142990848
    (by norm_num) (by norm_num)
  rw [sigma_m, sigma_n, gcd_m, gcd_n] at hrecord
  exact (by norm_num : ¬ 142990848 < 91963648) hrecord
