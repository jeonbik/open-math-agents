import OMAReductions.R_Erdos243_erdos_243_R3

-- Erdos 243, reduction R3.H2: telescoping tail bound for Sylvester-type
-- sequences. Original proof: 1/a k <= 1/(a k - 1) - 1/(a (k+1) - 1).
-- Credit: @jeonbik

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_Erdos243_erdos_243_R3.H2 := by
  intro a N _ha0 hsumm hrec n hn
  have hshift : Summable (fun k => (1 : ℚ) / (a (n + k) : ℚ)) := by
    have h := (summable_nat_add_iff n).mpr hsumm
    simpa [Nat.add_comm] using h
  have hterm : ∀ k : ℕ, (1 : ℚ) / (a (n + k) : ℚ) ≤
      1 / ((a (n + k) : ℚ) - 1) - 1 / ((a (n + (k + 1)) : ℚ) - 1) := by
    intro k
    obtain ⟨h2, hle⟩ := hrec (n + k) (by omega)
    have hidx : n + (k + 1) = (n + k) + 1 := by ring
    rw [hidx]
    set x : ℚ := (a (n + k) : ℚ) with hx
    set y : ℚ := (a ((n + k) + 1) : ℚ) with hy
    have hx2 : (2 : ℚ) ≤ x := by rw [hx]; exact_mod_cast h2
    have hxy : x ^ 2 - x + 1 ≤ y := by
      have hcast : ((a (n + k) ^ 2 - a (n + k) + 1 : ℕ) : ℚ) ≤ y := by
        rw [hy]; exact_mod_cast hle
      have hle2 : a (n + k) ≤ a (n + k) ^ 2 := le_self_pow (by omega) (by norm_num)
      rw [Nat.cast_add, Nat.cast_sub hle2, Nat.cast_pow, Nat.cast_one] at hcast
      simpa [hx] using hcast
    have hy1 : x * (x - 1) ≤ y - 1 := by linarith [hxy]
    have hpos : (0 : ℚ) < x * (x - 1) := mul_pos (by linarith) (by linarith)
    have h1 : (1 : ℚ) / (y - 1) ≤ 1 / (x * (x - 1)) :=
      one_div_le_one_div_of_le hpos hy1
    have h2' : (1 : ℚ) / (x * (x - 1)) = 1 / (x - 1) - 1 / x := by
      have hx0 : x ≠ 0 := by linarith
      have hx1 : x - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [h2'] at h1
    linarith [h1]
  have htele : ∀ m : ℕ,
      (∑ k ∈ Finset.range m,
        (1 / ((a (n + k) : ℚ) - 1) - 1 / ((a (n + (k + 1)) : ℚ) - 1))) =
        1 / ((a n : ℚ) - 1) - 1 / ((a (n + m) : ℚ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hidx : n + (m + 1) = n + m + 1 := by ring
      rw [hidx]
      ring
  have hpart : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (1 : ℚ) / (a (n + k) : ℚ)) ≤ 1 / ((a n : ℚ) - 1) := by
    intro m
    calc (∑ k ∈ Finset.range m, (1 : ℚ) / (a (n + k) : ℚ))
        ≤ ∑ k ∈ Finset.range m,
            (1 / ((a (n + k) : ℚ) - 1) - 1 / ((a (n + (k + 1)) : ℚ) - 1)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = 1 / ((a n : ℚ) - 1) - 1 / ((a (n + m) : ℚ) - 1) := htele m
      _ ≤ 1 / ((a n : ℚ) - 1) := by
          have hnn : (0 : ℚ) ≤ 1 / ((a (n + m) : ℚ) - 1) := by
            apply div_nonneg zero_le_one
            obtain ⟨h2, -⟩ := hrec (n + m) (by omega)
            have h2q : (2 : ℚ) ≤ (a (n + m) : ℚ) := by exact_mod_cast h2
            linarith
          linarith
  exact le_of_tendsto hshift.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)
