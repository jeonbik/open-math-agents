import OMAReductions.R_oeis_a263267_R1_H2_R4

-- OEIS A263267, reduction R1.H2.R4.H2: any two forced vertices are
-- comparable along the orbit relation.
-- Proof copied verbatim from the reduction file (forced_ordered).
-- Credit: @jeonbik

open OMA.S_oeis_a263267

private theorem iterate_le_self (x d : ℕ) : A049820^[d] x ≤ x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (Nat.sub_le _ _) ih

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R4.H2 := by
  intro z y Bz By hBz hBy
  let m : ℕ := max Bz By + 1
  have hmz : Bz < m := by omega
  have hmy : By < m := by omega
  obtain ⟨jz, hjzm, hjz⟩ := hBz m hmz
  obtain ⟨jy, hjym, hjy⟩ := hBy m hmy
  rcases le_total jz jy with hle | hle
  · let d : ℕ := jy - jz
    have hdj : d + jz = jy := by omega
    have hy_eq : A049820^[d] z = y := by
      calc A049820^[d] z = A049820^[d] (A049820^[jz] m) := by rw [hjz]
        _ = A049820^[d + jz] m := by rw [Function.iterate_add_apply]
        _ = A049820^[jy] m := by rw [hdj]
        _ = y := hjy
    have hyle : y ≤ z := by
      rw [← hy_eq]
      exact iterate_le_self z d
    exact Or.inr ⟨hyle, d, hy_eq⟩
  · let d : ℕ := jz - jy
    have hdj : d + jy = jz := by omega
    have hz_eq : A049820^[d] y = z := by
      calc A049820^[d] y = A049820^[d] (A049820^[jy] m) := by rw [hjy]
        _ = A049820^[d + jy] m := by rw [Function.iterate_add_apply]
        _ = A049820^[jz] m := by rw [hdj]
        _ = z := hjz
    have hzle : z ≤ y := by
      rw [← hz_eq]
      exact iterate_le_self y d
    exact Or.inl ⟨hzle, d, hz_eq⟩

