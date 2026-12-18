import OMAReductions.R_mo_368675_R2
import Mathlib

-- MO 368675, reduction R2.H1: an even perfect number has a prime
-- occurring to the first power (the odd part is a Mersenne prime).
-- Original proof: write n = 2^a * m with m odd; sigma multiplicativity
-- gives (2^(a+1) - 1) * sigma(m) = 2^(a+1) * m, forcing m = s * t with
-- sigma(m) = m + t, hence t = 1 and m prime.
-- Credit: @jeonbik

theorem OMA.solution : OMA.R_mo_368675_R2.H1 := by
  intro n hn hev hsig
  have hn0 : n ≠ 0 := by omega
  have h2dvd : 2 ∣ n := hev.two_dvd
  set a := n.factorization 2 with ha
  set m := ordCompl[2] n with hm
  have ha1 : 1 ≤ a :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mp h2dvd
  have hnm : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hmpos : 0 < m := Nat.ordCompl_pos 2 hn0
  have h2m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hcop : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a (Nat.coprime_ordCompl Nat.prime_two hn0)
  set s := ArithmeticFunction.sigma 1 (2 ^ a) with hs
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), 2 ^ i) + 1 = 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have h1 : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) := by
          rw [pow_succ]
          ring
        omega
  have hs1 : s + 1 = 2 ^ (a + 1) := by
    rw [hs, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    exact hgeom a
  have hs3 : 3 ≤ s := by
    have h4 : 4 ≤ 2 ^ (a + 1) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmul : s * ArithmeticFunction.sigma 1 m = (s + 1) * m := by
    have h : ArithmeticFunction.sigma 1 (2 ^ a * m) =
        ArithmeticFunction.sigma 1 (2 ^ a) * ArithmeticFunction.sigma 1 m :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hnm, hsig] at h
    have h2n : 2 * n = (s + 1) * m := by
      rw [← hnm, hs1, pow_succ]
      ring
    rw [← h2n]
    exact h.symm
  have hsdvd : s ∣ m := by
    have hcop2 : Nat.Coprime s (s + 1) := by
      simp [Nat.coprime_self_add_right]
    exact hcop2.dvd_of_dvd_mul_left ⟨ArithmeticFunction.sigma 1 m, hmul.symm⟩
  obtain ⟨t, ht⟩ := hsdvd
  have htpos : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    rw [this, Nat.mul_zero] at ht
    omega
  have hsig_m : ArithmeticFunction.sigma 1 m = m + t := by
    have h : s * ArithmeticFunction.sigma 1 m = s * (m + t) := by
      rw [hmul, ht]
      ring
    exact Nat.mul_left_cancel (by omega) h
  have hm1 : 1 < m := by
    by_contra h
    have hm_eq : m = 1 := by omega
    rw [hm_eq] at hsig_m
    have h1 : ArithmeticFunction.sigma 1 1 = 1 := ArithmeticFunction.sigma_one 1
    omega
  have ht1 : t = 1 := by
    by_contra htne
    have ht2 : 2 ≤ t := by omega
    have htm : t < m := by
      rw [ht]
      calc t = 1 * t := (Nat.one_mul t).symm
        _ < s * t := by
            exact (Nat.mul_lt_mul_right htpos).mpr (by omega)
    have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hd with rfl | rfl | rfl
      · exact one_dvd m
      · exact ⟨s, by rw [ht]; ring⟩
      · exact dvd_refl m
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => Nat.zero_le i)
    rw [ArithmeticFunction.sigma_one_apply] at hsig_m
    have hsum : ∑ d ∈ ({1, t, m} : Finset ℕ), d = 1 + t + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.sum_singleton]
      ring
    have hle2 : 1 + t + m ≤ m + t := by
      rw [← hsum, ← hsig_m]
      exact hle
    omega
  have hprime : m.Prime := by
    by_contra hp
    set p := m.minFac with hp_def
    have hpprime : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hple : p ≤ m := Nat.le_of_dvd hmpos hpdvd
    have hplt : p < m := by
      rcases lt_or_eq_of_le hple with h | h
      · exact h
      · exact absurd (h ▸ hpprime) hp
    have hsub : ({1, p, m} : Finset ℕ) ⊆ m.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hd with rfl | rfl | rfl
      · exact one_dvd m
      · exact hpdvd
      · exact dvd_refl m
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => Nat.zero_le i)
    rw [ArithmeticFunction.sigma_one_apply, ht1] at hsig_m
    have hp2 : 2 ≤ p := hpprime.two_le
    have hsum : ∑ d ∈ ({1, p, m} : Finset ℕ), d = 1 + p + m := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.sum_singleton]
      ring
    have hle2 : 1 + p + m ≤ m + 1 := by
      rw [← hsum, ← hsig_m]
      exact hle
    omega
  refine ⟨m, hprime, ?_⟩
  have hm2 : m ≠ 2 := by
    intro h
    apply h2m
    rw [h]
  have hfact2 : Nat.factorization 2 m = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      omega)
  have hfactm : m.factorization m = 1 :=
    Nat.Prime.factorization_self hprime
  rw [← hnm, Nat.factorization_mul (pow_ne_zero a (by norm_num)) (by omega),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    hfact2, hfactm]
  simp
