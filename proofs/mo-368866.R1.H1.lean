import OMAReductions.R_mo_368866_R1

-- MO 368866, reduction R1.H1: modular obstruction case for
-- x ^ 2 + y ^ 3 = z.factorial when y % 3 = 1 or y % 4 = 1.
-- Proof copied verbatim from the reduction file (h1_proof).
-- Credit: @jeonbik

theorem OMA.solution : OMA.R_mo_368866_R1.H1 := by
  intro x y z hz hy heq
  rcases hy with hy | hy
  · have hd : 3 ∣ z.factorial := Nat.dvd_factorial (by decide) (by omega)
    have hm := congrArg (fun n : ℕ => n % 3) heq
    change (x ^ 2 + y ^ 3) % 3 = z.factorial % 3 at hm
    have hc : y ^ 3 % 3 = (y % 3) ^ 3 % 3 := by apply Nat.pow_mod
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.add_mod, Nat.pow_mod, hc, hy] at hm
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hx with hx | hx | hx <;> norm_num [hx] at hm
  · have hd : 4 ∣ z.factorial := Nat.dvd_factorial (by decide) (by omega)
    have hm := congrArg (fun n : ℕ => n % 4) heq
    change (x ^ 2 + y ^ 3) % 4 = z.factorial % 4 at hm
    have hc : y ^ 3 % 4 = (y % 4) ^ 3 % 4 := by apply Nat.pow_mod
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.add_mod, Nat.pow_mod, hc, hy] at hm
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx with hx | hx | hx | hx <;> norm_num [hx] at hm
