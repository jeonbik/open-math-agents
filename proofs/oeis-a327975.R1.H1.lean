import OMAReductions.R_oeis_a327975_R1

-- OEIS A327975, reduction R1.H1: if the arithmetic derivative of n is at
-- least 2, then 4 * n ≤ (arithDeriv n) ^ 2. Case split on the prime
-- factorization: an exponent ≥ 2 gives one large term of the sum; in the
-- squarefree case two distinct primes give two terms and (p + q) ^ 2 ≥
-- 4 * p * q; a single prime factor with exponent 1 means arithDeriv n = 1.
-- Credit: @jeonbik

open OMA.S_oeis_a327975

theorem OMA.solution : OMA.R_oeis_a327975_R1.H1 := by
  intro n hd
  by_cases hn0 : n = 0
  · simp [hn0]
  by_cases hP : n.primeFactors.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    simp [arithDeriv, hP] at hd
  by_cases hcase : ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p
  · -- Some prime occurs with exponent at least 2: one term of the sum
    -- already gives arithDeriv n ≥ 2 * (n / p) and p ∣ n / p.
    obtain ⟨p, hpP, hp2⟩ := hcase
    obtain ⟨hp, -, -⟩ := Nat.mem_primeFactors.mp hpP
    have hterm : (n / p) * n.factorization p ≤ arithDeriv n :=
      Finset.single_le_sum (s := n.primeFactors)
        (f := fun x => (n / x) * n.factorization x)
        (fun i _ => Nat.zero_le _) hpP
    have hpp : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hp2
    obtain ⟨m, hm⟩ := hpp
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hm; exact absurd hm hn0
      · exact h
    have hdiv : n / p = p * m := by
      rw [hm, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hd2 : 2 * (p * m) ≤ arithDeriv n := by
      calc 2 * (p * m) = (n / p) * 2 := by rw [hdiv]; ring
        _ ≤ (n / p) * n.factorization p := Nat.mul_le_mul (Nat.le_refl _) hp2
        _ ≤ arithDeriv n := hterm
    calc 4 * n = 4 * (p ^ 2 * m) := by rw [hm]
      _ ≤ 4 * (p ^ 2 * m) * m := by
          have h := Nat.mul_le_mul (Nat.le_refl (4 * (p ^ 2 * m))) hm1
          simpa using h
      _ = (2 * (p * m)) ^ 2 := by ring
      _ ≤ arithDeriv n ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hd2 2
  · -- Squarefree case: every exponent is 1.
    push_neg at hcase
    have hexp : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
      intro p hpP
      have h1 : 1 ≤ n.factorization p := by
        have hmem : p ∈ n.factorization.support := by
          rw [Nat.support_factorization]; exact hpP
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      have h2 := hcase p hpP
      omega
    by_cases htwo : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q
    · -- Two distinct primes p, q: arithDeriv n ≥ n / p + n / q
      -- and (p + q) ^ 2 ≥ 4 * p * q.
      obtain ⟨p, hpP, q, hqP, hpq⟩ := htwo
      obtain ⟨hp, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpP
      obtain ⟨hq, hqdvd, -⟩ := Nat.mem_primeFactors.mp hqP
      have hsum : (n / p) * 1 + (n / q) * 1 ≤ arithDeriv n := by
        have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpP
          · exact hqP
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun x => (n / x) * n.factorization x)
          (fun i _ _ => Nat.zero_le _)
        have hpair : (∑ x ∈ ({p, q} : Finset ℕ), (n / x) * n.factorization x)
            = (n / p) * 1 + (n / q) * 1 := by
          rw [Finset.sum_pair hpq, hexp p hpP, hexp q hqP]
        rw [hpair] at hle
        exact hle
      have hpqdvd : p * q ∣ n :=
        ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpdvd hqdvd
      obtain ⟨m, hm⟩ := hpqdvd
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · simp [h] at hm; exact absurd hm hn0
        · exact h
      have hdivp : n / p = q * m := by
        rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      have hdivq : n / q = p * m := by
        rw [hm, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
      have hd2 : m * (p + q) ≤ arithDeriv n := by
        have heq : (n / p) * 1 + (n / q) * 1 = m * (p + q) := by
          rw [hdivp, hdivq]; ring
        rw [heq] at hsum
        exact hsum
      have h4 : 4 * p * q ≤ (p + q) ^ 2 := by
        have h : (4 : ℤ) * p * q ≤ (p + q) ^ 2 := by
          push_cast
          nlinarith [sq_nonneg ((p : ℤ) - q)]
        exact_mod_cast h
      calc 4 * n = m * (4 * p * q) := by rw [hm]; ring
        _ ≤ m * (p + q) ^ 2 := Nat.mul_le_mul (Nat.le_refl m) h4
        _ ≤ (m * (p + q)) ^ 2 := by
            have h1 : (p + q) ^ 2 ≤ m * (p + q) ^ 2 := by
              have h := Nat.mul_le_mul hm1 (Nat.le_refl ((p + q) ^ 2))
              simpa using h
            have h2 := Nat.mul_le_mul (Nat.le_refl m) h1
            have heq : (m * (p + q)) ^ 2 = m * (m * (p + q) ^ 2) := by ring
            rw [heq]
            exact h2
        _ ≤ arithDeriv n ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hd2 2
    · -- A single prime factor with exponent 1: n is prime and
      -- arithDeriv n = 1, contradicting the hypothesis.
      push_neg at htwo
      obtain ⟨p, hpP⟩ := hP
      obtain ⟨hp, -, -⟩ := Nat.mem_primeFactors.mp hpP
      have hPeq : n.primeFactors = {p} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hpP, fun x hx => htwo x hx p hpP⟩
      have hn_eq : n = p := by
        have h := Nat.prod_factorization_pow_eq_self hn0
        simp only [Finsupp.prod, Nat.support_factorization, hPeq,
          Finset.prod_singleton, hexp p hpP, pow_one] at h
        exact h.symm
      have hderiv : arithDeriv n = 1 := by
        have h1 : arithDeriv n = n / p * 1 := by
          simp only [arithDeriv, hPeq, Finset.sum_singleton, hexp p hpP]
        rw [h1, hn_eq, Nat.div_self hp.pos, mul_one]
      omega
