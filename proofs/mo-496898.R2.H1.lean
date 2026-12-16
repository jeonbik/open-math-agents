import OMAReductions.R_mo_496898_R2

-- MO 496898, reduction R2.H1: a finite family of columns has an
-- arithmetic progression of composite tail rows with prescribed modulus
-- dividing the step. Proof copied from the checked composite_progression
-- theorem inside reductions/mo-496898.R2.lean.
-- Credit: @jeonbik

theorem OMA.solution : OMA.R_mo_496898_R2.H1 := by
  intro n x m b hm hb
  let P := ∏ j ∈ Finset.range n, (x + b j)
  have hP : 0 < P := Finset.prod_pos fun j hj =>
    lt_trans Nat.zero_lt_one (hb j (Finset.mem_range.mp hj))
  refine ⟨m * P, Nat.mul_pos hm hP, ⟨P, rfl⟩, ?_⟩
  intro t ht j hj
  have hdivP : (x + b j) ∣ P :=
    Finset.dvd_prod_of_mem (fun k => x + b k) (Finset.mem_range.mpr hj)
  have hdiv : (x + b j) ∣ t * (m * P) :=
    hdivP.trans ⟨t * m, by ac_rfl⟩
  have hproper : x + b j < (x + t * (m * P)) + b j := by
    have := Nat.mul_pos ht (Nat.mul_pos hm hP)
    omega
  refine ⟨(hb j hj).trans hproper, fun hp => ?_⟩
  have hsum : (x + b j) ∣ (x + t * (m * P)) + b j := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      dvd_add (dvd_refl (x + b j)) hdiv
  exact hproper.ne ((Nat.dvd_prime_two_le hp (hb j hj)).mp hsum)
