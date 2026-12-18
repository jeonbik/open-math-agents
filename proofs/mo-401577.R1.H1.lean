import OMAReductions.R_mo_401577_R1

-- MO 401577, reduction R1.H1: invertible strict derivative at every critical
-- point makes the critical set Hausdorff dimension zero.
-- Proof copied verbatim from the reduction file (nondegenerate_case).
-- Credit: @jeonbik

open OMA.S_mo_401577
open MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_401577_R1.H1 := by
  intro n Ω u h
  apply dimH_countable
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  obtain ⟨e, he⟩ := h x hx
  apply Filter.le_pure_iff.mpr
  have hInv := he.eventually_left_inverse
  have hInvX := hInv.self_of_nhds
  have hInvWithin := eventually_nhdsWithin_of_eventually_nhds
    (s := criticalSet Ω u) hInv
  have hCrit : ∀ᶠ y in 𝓝[criticalSet Ω u] x, y ∈ criticalSet Ω u :=
    self_mem_nhdsWithin
  filter_upwards [hInvWithin, hCrit] with y hy hyCrit
  exact Set.mem_singleton_iff.mpr (hy.symm.trans ((congrArg _
    (hyCrit.2.trans hx.2.symm)).trans hInvX))
