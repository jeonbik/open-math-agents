import OMAReductions.R_mo_397058_R1

-- MO 397058, reduction R1.H1: uniformly continuous L^p representative is bounded.
-- Proof copied verbatim from the reduction file (uniformlyContinuous_special_case).
-- Credit: @jeonbik

open MeasureTheory
open scoped ENNReal
open OMA.S_mo_397058 (Space IsTest HasWeakGradient)

theorem OMA.solution : OMA.R_mo_397058_R1.H1 := by
  intro n p u hp hpt hu hrep
  obtain ⟨v, huv, huc⟩ := hrep
  have hv := hu.ae_eq huv
  suffices hvtop : MemLp v ⊤ volume from hvtop.ae_eq huv.symm
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
  let m : ℝ≥0∞ := volume (Metric.ball (0 : Space n) δ)
  have hmpos : 0 < m := Metric.measure_ball_pos volume 0 hδ
  have hmt : m ≠ ⊤ := measure_ball_lt_top.ne
  let w : ℝ≥0∞ := m ^ (1 / p.toReal)
  have hwp : 0 < w := ENNReal.rpow_pos hmpos hmt
  have hwt : w ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hmpos.ne' hmt
  have hwreal : 0 < w.toReal := ENNReal.toReal_pos hwp.ne' hwt
  apply memLp_top_of_bound hv.1 ((eLpNorm v p volume).toReal / w.toReal + 1)
  refine Filter.Eventually.of_forall ?_
  intro x
  let c : ℝ := max (‖v x‖ - 1) 0
  have hc : 0 ≤ c := le_max_right _ _
  have hcsub : ‖v x‖ - 1 ≤ c := le_max_left _ _
  let f : Space n → ℝ := (Metric.ball x δ).indicator (fun _ => c)
  have hmono : eLpNorm f p volume ≤ eLpNorm v p volume := by
    apply eLpNorm_mono_ae
    refine Filter.Eventually.of_forall ?_
    intro y
    by_cases hy : y ∈ Metric.ball x δ
    · have hdist := hclose (a := y) (b := x) (Metric.mem_ball.mp hy)
      have hnorm : ‖v x‖ ≤ dist (v y) (v x) + ‖v y‖ := by
        simpa [dist_zero_right, dist_comm] using dist_triangle (v x) (v y) (0 : ℝ)
      have hcy : c ≤ ‖v y‖ := max_le (by linarith) (norm_nonneg _)
      simpa [f, Set.indicator_of_mem hy, Real.norm_of_nonneg hc] using hcy
    · simp [f, Set.indicator_of_notMem hy]
  have hn : eLpNorm f p volume = ‖c‖ₑ * w := by
    dsimp [f, w, m]
    rw [eLpNorm_indicator_const Metric.isOpen_ball.measurableSet hp hpt,
      Measure.addHaar_ball_center volume x δ]
  rw [hn] at hmono
  have hreal := ENNReal.toReal_mono hv.2.ne hmono
  rw [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hc] at hreal
  have hdiv := (le_div_iff₀ hwreal).2 hreal
  linarith
