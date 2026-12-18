import OMAReductions.R_mse_3587363_R3

-- MSE 3587363, reduction R3.H1: prime-witness case for n! + k = a^b.
-- Proof copied verbatim from the reduction file (prime_witness_case).
-- Credit: @jeonbik

theorem OMA.solution : OMA.R_mse_3587363_R3.H1 := by
  intro n k a b _ hb heq hex
  obtain ⟨p, hp, hpbound, hpk, hnot⟩ := hex
  by_contra hn
  have hfac : p ^ 2 ∣ n.factorial :=
    Nat.dvd_factorial (pow_pos hp.pos 2) (hpbound.trans (le_of_lt (lt_of_not_ge hn)))
  have hpp : p ∣ p ^ 2 := (dvd_refl p).pow (by decide)
  have ha : p ∣ a := hp.dvd_of_dvd_pow (heq ▸ dvd_add (hpp.trans hfac) hpk)
  have hpow : p ^ 2 ∣ a ^ b := pow_dvd_pow_of_dvd_of_le ha hb
  have hsum : p ^ 2 ∣ n.factorial + k := heq.symm ▸ hpow
  exact hnot (by simpa using Nat.dvd_sub hsum hfac)
