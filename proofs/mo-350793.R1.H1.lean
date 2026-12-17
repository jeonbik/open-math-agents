import OMAReductions.R_mo_350793_R1

-- MO 350793, reduction R1.H1: normalized Schwarz rigidity on the unit disk;
-- a biholomorphic self-map fixing 0 is a rotation.
-- Proof copied verbatim from the reduction file (normalized_disk_rotation).
-- Credit: @jeonbik

open scoped Manifold
open Set Metric Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_350793_R1.H1 := by
  intro g k hg hk mg mk g0 k0 inv
  have hn : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = ‖z‖ := by
    intro z hz
    have hg' := Complex.norm_le_norm_of_mapsTo_ball hg
      (fun x hx => ball_subset_closedBall (mg hx)) g0 (mem_ball_zero_iff.mp hz)
    have hk' := Complex.norm_le_norm_of_mapsTo_ball hk
      (fun x hx => ball_subset_closedBall (mk hx)) k0 (mem_ball_zero_iff.mp (mg hz))
    rw [inv z hz] at hk'
    exact le_antisymm hg' hk'
  have hb : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_two]
    norm_num
  have hm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    rw [g0]
    exact fun z hz => ball_subset_closedBall (mg hz)
  obtain ⟨c, hc, he⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hg hm (by
    refine ⟨1 / 2, hb, ?_⟩
    have hnz : (1 / 2 : ℂ) ≠ 0 := by norm_num
    rw [dslope_of_ne g hnz, slope_def_field, g0, sub_zero, sub_zero, norm_div, hn _ hb,
      div_self (norm_ne_zero_iff.mpr hnz), div_self one_ne_zero])
  refine ⟨c, by simpa using hc, ?_⟩
  simpa [g0, smul_eq_mul] using he
