import OMAStatements.S_mo_491242

open PowerSeries OMA.S_mo_491242
namespace OMA.Proof491242
theorem factor_eq (j : ℕ) :
    factor j = X * (geometric + C (j : ℤ)) := by
  have h := (invOneSubPow ℤ 1).inv_val
  change _ * geometric = 1 at h
  rw [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have hy : geometric = 1 + X * geometric := by
    rw [sub_mul, one_mul] at h
    exact (sub_eq_iff_eq_add.mp h)
  unfold factor
  rw [Nat.cast_add, Nat.cast_one, map_add, map_one, add_mul, one_mul, mul_add]
  conv_rhs => lhs; rw [hy, mul_add, mul_one]
  ring

theorem transfer (y : PowerSeries ℤ) (m k : ℕ) :
    (∑ j ∈ Finset.range (k+2), ((k+1).choose j : PowerSeries ℤ) *
      ((∏ i ∈ Finset.range m, (y + i)) * (y+m)^(j+1))) =
    (∏ i ∈ Finset.range (m+1), (y+i)) * (y+(m+1))^(k+1) := by
  rw [Finset.prod_range_succ, ← add_assoc, add_pow (y + (m : PowerSeries ℤ)) 1 (k+1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [one_pow, mul_one, pow_succ (y + (m : PowerSeries ℤ)) j]
  ring


noncomputable def term (m k : ℕ) : PowerSeries ℤ :=
  (∏ i ∈ Finset.range m, (geometric + i)) * (geometric + m) ^ (k + 1)

theorem geomPow (k : ℕ) : geometric ^ k = (invOneSubPow ℤ k).val := by
  induction k with
  | zero => simp [invOneSubPow_zero]
  | succ k ih => rw [pow_succ, ih, invOneSubPow_add]; rfl

theorem row (n k : ℕ) :
    (R n k : ℤ) = ∑ m ∈ Finset.range (n+1), coeff (n-m) (term m k) := by
  induction n generalizing k with
  | zero => have h : constantCoeff geometric = 1 := by
              rw [← coeff_zero_eq_constantCoeff_apply, geometric, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]; simp
            simp [R, term, h]
  | succ n ih =>
    simp only [R, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    simp_rw [ih]
    -- Split the right sum at zero. The zeroth summand is the forcing binomial.
    -- Commute the j and m sums and apply coeff (n-m) to transfer for each m.
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro m hm
      have h := congrArg (coeff (n-m) : PowerSeries ℤ → ℤ) (transfer geometric m k)
      have hc (u : ℕ) (v : PowerSeries ℤ) :
          coeff (n-m) ((u : PowerSeries ℤ)*v) = (u : ℤ)*coeff (n-m) v := by
        rw [← map_natCast (C : ℤ →+* PowerSeries ℤ) u, coeff_C_mul]
      simpa [term, hc] using h
    · simp [term, geomPow, invOneSubPow_val_succ_eq_mk_add_choose, Nat.add_comm]

end OMA.Proof491242

open OMA.Proof491242

theorem OMA.solution : type_of% @OMA.S_mo_491242.main := by
  intro n
  rw [row, a]
  conv_rhs => rw [Finset.sum_range_succ', map_add, map_sum]
  simp only [Finset.prod_range_zero, coeff_one, Nat.succ_ne_zero, if_false, add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  simp_rw [factor_eq]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_range, map_natCast]
  have hm' := Finset.mem_range.mp hm
  rw [coeff_X_pow_mul', if_pos (by omega)]
  simp [term, Finset.prod_range_succ, Nat.add_sub_add_right]
