import OMAReductions.R_mo_342881_R1

-- MO 342881, reduction R1.H1: local linear interpolation estimate.
-- Proof copied verbatim from the reduction file (linear_case).
-- Credit: @jeonbik

open Set
open OMA.S_mo_342881 (interval IsTypeIIInterpolant polyJet)

theorem OMA.solution : OMA.R_mo_342881_R1.H1 := by
  intro A a b D hAa hab hbD f hf p hp hpa hpb B hB hbound r hr t ht
  let s := Icc A D
  let J := Icc a b
  have hsub : J ⊆ s := Icc_subset_Icc hAa hbD
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (hAa.trans_lt (hab.trans_le hbD))
  let e : ℝ → ℝ := fun u => f u - p.eval u
  let e' : ℝ → ℝ := fun u => iteratedDerivWithin 1 f s u - p.derivative.eval u
  have hda : e a = 0 := sub_eq_zero.mpr hpa.symm
  have hdb : e b = 0 := sub_eq_zero.mpr hpb.symm
  have he : ∀ u ∈ J, HasDerivWithinAt e (e' u) J u := by
    intro u hu
    have hd : HasDerivWithinAt f (derivWithin f s u) s u :=
      (hf.differentiableOn (by norm_num) u (hsub hu)).hasDerivWithinAt
    rw [show e' u = derivWithin f s u - p.derivative.eval u by simp [e']]
    exact (hd.sub (p.hasDerivAt u).hasDerivWithinAt).mono hsub
  have hp2 : p.derivative.derivative = 0 := by
    simpa [Function.iterate_succ_apply'] using
      (Polynomial.iterate_derivative_eq_zero (p := p) (x := 2) (by omega))
  have he' : ∀ u ∈ J, HasDerivWithinAt e' (iteratedDerivWithin 2 f s u) J u := by
    intro u hu
    have hd : HasDerivWithinAt (iteratedDerivWithin 1 f s) (iteratedDerivWithin 2 f s u) s u := by
      rw [show iteratedDerivWithin 2 f s u = derivWithin (iteratedDerivWithin 1 f s) s u by
        rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ]]
      exact (hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs u
        (hsub hu)).hasDerivWithinAt
    have hdp : HasDerivWithinAt p.derivative.eval 0 s u := by
      simpa only [hp2, Polynomial.eval_zero] using (p.derivative.hasDerivAt u).hasDerivWithinAt
    rw [← sub_zero (iteratedDerivWithin 2 f s u)]
    exact (hd.sub hdp).mono hsub
  have hec : ContinuousOn e J := fun u hu => (he u hu).continuousWithinAt
  have hei : ∀ u ∈ Ioo a b, HasDerivAt e (e' u) u := by
    intro u hu
    exact (he u (Ioo_subset_Icc_self hu)).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self)
  obtain ⟨c, hc, hzc⟩ := exists_hasDerivAt_eq_slope e e' hab hec hei
  have hzero : e' c = 0 := by simpa [hda, hdb] using hzc
  have hfirst : ∀ u ∈ J, |e' u| ≤ B * (b - a) := by
    intro u hu
    have hcJ : c ∈ J := Ioo_subset_Icc_self hc
    have hd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le he'
      (fun v hv => by simpa [Real.norm_eq_abs] using hbound v hv) hcJ hu
    rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hu.1, hcJ.2], by linarith [hu.2, hcJ.1]⟩) hB)
  have hvalue : |e t| ≤ B * (b - a) ^ 2 := by
    have hd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le he
      (fun v hv => by simpa [Real.norm_eq_abs] using hfirst v hv)
      (left_mem_Icc.mpr hab.le) ht
    rw [hda, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hd
    calc
      |e t| ≤ B * (b - a) * |t - a| := hd
      _ ≤ B * (b - a) * (b - a) := mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
        (mul_nonneg hB (sub_nonneg.mpr hab.le))
      _ = B * (b - a) ^ 2 := by ring
  interval_cases r
  · simpa [e, polyJet] using hvalue
  · simpa [e', polyJet] using hfirst t ht
