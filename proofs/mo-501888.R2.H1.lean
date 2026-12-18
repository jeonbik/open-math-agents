import OMAReductions.R_mo_501888_R2

-- MO 501888, reduction R2.H1: residue-class obstruction.
-- Proof copied verbatim from the reduction file (special_case and helpers).
-- Credit: @jeonbik

private lemma equation_zmod501888 (m N n : ℕ) (a : ℕ → ℕ)
    (heq : 5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i)) :
    (5 : ZMod m) ^ N - 1 = (n : ZMod m) ^ 2 *
      ∑ i ∈ Finset.Icc 1 N, (a i : ZMod m) * 5 ^ (N - i) := by
  have hp : 1 ≤ (5 : ℕ) ^ N := Nat.succ_le_of_lt (by positivity)
  have hc := congrArg (fun x : ℕ => (x : ZMod m)) heq
  simpa only [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_mul, Nat.cast_sum] using hc

private lemma square_residue501888 (n : ℕ) (h : (n : ZMod 5) ^ 2 * 4 = -1) :
    n % 5 = 1 ∨ n % 5 = 4 := by
  have hc : ((n % 5 : ℕ) : ZMod 5) = (n : ZMod 5) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simp)
  rw [← hc] at h
  have hr := Nat.mod_lt n (by decide : 0 < 5)
  generalize n % 5 = r at h hr ⊢
  interval_cases r <;> first | decide | exact False.elim (by revert h; decide)

private lemma length_residue501888 (N : ℕ) (h : (5 : ZMod 16) ^ N = 1) : N % 4 = 0 := by
  have hreduce : (5 : ZMod 16) ^ N = (5 : ZMod 16) ^ (N % 4) := by
    conv_lhs => rw [← Nat.mod_add_div N 4]
    rw [pow_add, pow_mul, show (5 : ZMod 16) ^ 4 = 1 by decide, one_pow, mul_one]
  rw [hreduce] at h
  have hr := Nat.mod_lt N (by decide : 0 < 4)
  generalize N % 4 = r at h hr ⊢
  interval_cases r <;> first | decide | exact False.elim (by revert h; decide)

theorem OMA.solution : OMA.R_mo_501888_R2.H1 := by
  intro N n a hN _ ha hbad heq
  have hlast : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hsum5 : (∑ i ∈ Finset.Icc 1 N, (a i : ZMod 5) * 5 ^ (N - i)) =
      (a N : ZMod 5) := by
    rw [Finset.sum_eq_single N]
    · simp
    · intro i hi hne
      have hi' := (Finset.mem_Icc.mp hi).2
      rw [show (5 : ZMod 5) = 0 by decide, zero_pow (by omega : N - i ≠ 0), mul_zero]
    · exact fun h => (h hlast).elim
  have h5 := equation_zmod501888 5 N n a heq
  rw [hsum5, show (5 : ZMod 5) = 0 by decide, zero_pow (by omega : N ≠ 0), zero_sub] at h5
  have haN : a N = 4 := by
    rcases ha N hlast with hzero | hfour
    · simp [hzero] at h5
      exact ((by decide : (1 : ZMod 5) ≠ 0) h5).elim
    · exact hfour
  have hsq : n % 5 = 1 ∨ n % 5 = 4 := by
    rw [haN] at h5
    exact square_residue501888 n h5.symm
  have heven : n % 2 = 0 → N % 4 = 0 := by
    intro h2
    have hd : 4 ∣ ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) := by
      apply Finset.dvd_sum
      intro i hi
      rcases ha i hi with h | h <;> simp [h]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
    obtain ⟨s, hs⟩ := hd
    have h16 : 16 ∣ (5 ^ N - 1 : ℕ) := by
      refine ⟨k ^ 2 * s, ?_⟩
      rw [heq, hk, hs]
      ring
    have hcast := (ZMod.natCast_eq_zero_iff _ _).2 h16
    have hp : 1 ≤ (5 : ℕ) ^ N := Nat.succ_le_of_lt (by positivity)
    apply length_residue501888 N
    apply sub_eq_zero.mp
    simpa only [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
  rcases hbad with h | h | h | ⟨h, hNbad⟩
  · omega
  · omega
  · omega
  · exact hNbad (heven h)

