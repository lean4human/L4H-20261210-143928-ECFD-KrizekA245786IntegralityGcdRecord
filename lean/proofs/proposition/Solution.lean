-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target

-- Counterexample from D5.S0.Certificates.KrizekIntegralityGcdRecordRefutation.
private lemma sigma_mul_of_remainder (k whole partialProduct factor quotient remainder : ℕ)
    (hprod : partialProduct * factor = whole)
    (hrem : partialProduct = remainder + quotient * factor)
    (hsmall : Nat.Coprime remainder factor) :
    ArithmeticFunction.sigma k whole =
      ArithmeticFunction.sigma k partialProduct * ArithmeticFunction.sigma k factor := by
  have hcoprime : Nat.Coprime partialProduct factor := by
    change Nat.gcd partialProduct factor = 1
    calc
      Nat.gcd partialProduct factor = Nat.gcd (remainder + quotient * factor) factor :=
        congrArg (fun a => Nat.gcd a factor) hrem
      _ = Nat.gcd remainder factor :=
        Nat.gcd_add_mul_right_left factor remainder quotient
      _ = 1 := hsmall
  exact (congrArg (fun a => ArithmeticFunction.sigma k a) hprod.symm).trans
    (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcoprime)

private lemma sigma_of_power (k : ℕ) {prime exponent factor value : ℕ}
    (hpow : prime ^ exponent = factor)
    (hvalue : ArithmeticFunction.sigma k (prime ^ exponent) = value) :
    ArithmeticFunction.sigma k factor = value :=
  (congrArg (fun a => ArithmeticFunction.sigma k a) hpow.symm).trans hvalue

private lemma sigma_n_product (k : ℕ) :
    ArithmeticFunction.sigma k 275890944 =
      (((((ArithmeticFunction.sigma k 256 * ArithmeticFunction.sigma k 3) *
        ArithmeticFunction.sigma k 7) *
        ArithmeticFunction.sigma k 19) *
        ArithmeticFunction.sigma k 37) *
        ArithmeticFunction.sigma k 73) := by
  rw [sigma_mul_of_remainder k 275890944 3779328 73 51771 45
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 3779328 102144 37 2760 24
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 102144 5376 19 282 18
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 5376 768 7 109 5
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 768 256 3 85 1
      (by norm_num) (by norm_num) (by norm_num)]

private lemma sigma_n : ArithmeticFunction.sigma 1 275890944 = 919636480 := by
  have h2 : ArithmeticFunction.sigma 1 256 = 511 :=
    sigma_of_power 1 (prime := 2) (exponent := 8) (by norm_num)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 8) (by norm_num)).trans
        (by norm_num))
  have h3 : ArithmeticFunction.sigma 1 3 = 4 :=
    sigma_of_power 1 (prime := 3) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 3) (i := 1) (by norm_num)).trans
        (by norm_num))
  have h7 : ArithmeticFunction.sigma 1 7 = 8 :=
    sigma_of_power 1 (prime := 7) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 7) (i := 1) (by norm_num)).trans
        (by norm_num))
  have h19 : ArithmeticFunction.sigma 1 19 = 20 :=
    sigma_of_power 1 (prime := 19) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 19) (i := 1) (by norm_num)).trans
        (by norm_num))
  have h37 : ArithmeticFunction.sigma 1 37 = 38 :=
    sigma_of_power 1 (prime := 37) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 37) (i := 1) (by norm_num)).trans
        (by norm_num))
  have h73 : ArithmeticFunction.sigma 1 73 = 74 :=
    sigma_of_power 1 (prime := 73) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 73) (i := 1) (by norm_num)).trans
        (by norm_num))
  calc
    ArithmeticFunction.sigma 1 275890944 = (((((511 * 4) * 8) * 20) * 38) * 74) := by
      rw [sigma_n_product, h2, h3, h7, h19, h37, h73]
    _ = 919636480 := by norm_num

private lemma tau_n : ArithmeticFunction.sigma 0 275890944 = 288 := by
  have h2 : ArithmeticFunction.sigma 0 256 = 9 :=
    sigma_of_power 0 (prime := 2) (exponent := 8) (by norm_num)
      (ArithmeticFunction.sigma_zero_apply_prime_pow (p := 2) (i := 8) (by norm_num))
  have h3 : ArithmeticFunction.sigma 0 3 = 2 :=
    sigma_of_power 0 (prime := 3) (exponent := 1) (pow_one _)
      (ArithmeticFunction.sigma_zero_apply_prime_pow (p := 3) (i := 1) (by norm_num))
  have h7 : ArithmeticFunction.sigma 0 7 = 2 :=
    sigma_of_power 0 (prime := 7) (exponent := 1) (pow_one _)
      (ArithmeticFunction.sigma_zero_apply_prime_pow (p := 7) (i := 1) (by norm_num))
  have h19 : ArithmeticFunction.sigma 0 19 = 2 :=
    sigma_of_power 0 (prime := 19) (exponent := 1) (pow_one _)
      (ArithmeticFunction.sigma_zero_apply_prime_pow (p := 19) (i := 1) (by norm_num))
  have h37 : ArithmeticFunction.sigma 0 37 = 2 :=
    sigma_of_power 0 (prime := 37) (exponent := 1) (pow_one _)
      (ArithmeticFunction.sigma_zero_apply_prime_pow (p := 37) (i := 1) (by norm_num))
  have h73 : ArithmeticFunction.sigma 0 73 = 2 :=
    sigma_of_power 0 (prime := 73) (exponent := 1) (pow_one _)
      (ArithmeticFunction.sigma_zero_apply_prime_pow (p := 73) (i := 1) (by norm_num))
  calc
    ArithmeticFunction.sigma 0 275890944 = (((((9 * 2) * 2) * 2) * 2) * 2) := by
      rw [sigma_n_product, h2, h3, h7, h19, h37, h73]
    _ = 288 := by norm_num

private lemma sigma_m_product (k : ℕ) :
    ArithmeticFunction.sigma k 142990848 =
      (((((ArithmeticFunction.sigma k 512 * ArithmeticFunction.sigma k 9) *
        ArithmeticFunction.sigma k 7) *
        ArithmeticFunction.sigma k 11) *
        ArithmeticFunction.sigma k 13) *
        ArithmeticFunction.sigma k 31) := by
  rw [sigma_mul_of_remainder k 142990848 4612608 31 148793 25
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 4612608 354816 13 27293 7
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 354816 32256 11 2932 4
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 32256 4608 7 658 2
      (by norm_num) (by norm_num) (by norm_num),
    sigma_mul_of_remainder k 4608 512 9 56 8
      (by norm_num) (by norm_num) (by norm_num)]

private lemma sigma_m : ArithmeticFunction.sigma 1 142990848 = 571963392 := by
  have h2 : ArithmeticFunction.sigma 1 512 = 1023 :=
    sigma_of_power 1 (prime := 2) (exponent := 9) (by norm_num)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 9) (by norm_num)).trans
        (by norm_num))
  have h3 : ArithmeticFunction.sigma 1 9 = 13 :=
    sigma_of_power 1 (prime := 3) (exponent := 2) (by norm_num)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 3) (i := 2) (by norm_num)).trans
        (by norm_num))
  have h7 : ArithmeticFunction.sigma 1 7 = 8 :=
    sigma_of_power 1 (prime := 7) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 7) (i := 1) (by norm_num)).trans
        (by norm_num))
  have h11 : ArithmeticFunction.sigma 1 11 = 12 :=
    sigma_of_power 1 (prime := 11) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 11) (i := 1) (by norm_num)).trans
        (by norm_num))
  have h13 : ArithmeticFunction.sigma 1 13 = 14 :=
    sigma_of_power 1 (prime := 13) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 13) (i := 1) (by norm_num)).trans
        (by norm_num))
  have h31 : ArithmeticFunction.sigma 1 31 = 32 :=
    sigma_of_power 1 (prime := 31) (exponent := 1) (pow_one _)
      ((ArithmeticFunction.sigma_one_apply_prime_pow (p := 31) (i := 1) (by norm_num)).trans
        (by norm_num))
  calc
    ArithmeticFunction.sigma 1 142990848 = (((((1023 * 13) * 8) * 12) * 14) * 32) := by
      rw [sigma_m_product, h2, h3, h7, h11, h13, h31]
    _ = 571963392 := by norm_num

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

private lemma integral_from_certificates (n s q d : ℕ)
    (hdivision : n = q * 288 + 192) (hn : n = d * 3)
    (hs : s = d * 10) (hd : d ≠ 0) :
    (n : ℚ) / 288 + (s : ℚ) / (n : ℚ) = (((q : ℤ) + 4 : ℤ) : ℚ) := by
  have hdivisionQ : (n : ℚ) = (q : ℚ) * 288 + 192 := by exact_mod_cast hdivision
  have hnQ : (n : ℚ) = (d : ℚ) * 3 := by exact_mod_cast hn
  have hsQ : (s : ℚ) = (d : ℚ) * 10 := by exact_mod_cast hs
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  calc
    (n : ℚ) / 288 + (s : ℚ) / (n : ℚ) =
        ((q : ℚ) * 288 + 192) / 288 + ((d : ℚ) * 10) / ((d : ℚ) * 3) :=
      congrArg₂ (fun a b : ℚ => a + b)
        (congrArg (fun a : ℚ => a / 288) hdivisionQ)
        (congrArg₂ (fun a b : ℚ => a / b) hsQ hnQ)
    _ = _ := by
      push_cast
      field_simp [hdQ] <;> ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hclaim
  have hmember : ∃ z : ℤ,
      (275890944 : ℚ) / (ArithmeticFunction.sigma 0 275890944 : ℚ) +
        (ArithmeticFunction.sigma 1 275890944 : ℚ) / (275890944 : ℚ) = (z : ℚ) := by
    refine ⟨(957954 : ℤ) + 4, ?_⟩
    calc
      _ = (275890944 : ℚ) / 288 + (919636480 : ℚ) / (275890944 : ℚ) :=
        congrArg₂ (fun count sum : ℕ =>
          (275890944 : ℚ) / (count : ℚ) + (sum : ℚ) / (275890944 : ℚ)) tau_n sigma_n
      _ = _ := integral_from_certificates 275890944 919636480 957954 91963648
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrecord := hclaim 275890944 (by norm_num) hmember 142990848
    (by norm_num) (by norm_num)
  rw [sigma_m, sigma_n, gcd_m, gcd_n] at hrecord
  exact (by norm_num : ¬ 142990848 < 91963648) hrecord
