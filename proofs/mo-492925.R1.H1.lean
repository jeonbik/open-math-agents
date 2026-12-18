import OMAReductions.R_mo_492925_R1

-- MO 492925, reduction R1.H1: a disjoint chart subcover is already a C1 subatlas.
-- Proof copied verbatim from the reduction file (disjoint_subcover_case).
-- Credit: @jeonbik

open OMA.S_mo_492925 (Covers DifferentiableTransitions)

theorem OMA.solution : OMA.R_mo_492925_R1.H1 := by
  classical
  intro n M _ A hD
  obtain ⟨D, hDA, hcov, hdis⟩ := hD
  refine ⟨D, hDA, hcov, ?_⟩
  intro e he f hf
  by_cases hef : e = f
  · subst f
    refine contDiffOn_id.congr ?_
    intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    rw [OpenPartialHomeomorph.trans_apply]
    exact e.right_inv hx.1
  · have hEmpty : (e.symm.trans f).source = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact Set.disjoint_left.mp (hdis he hf hef) (e.symm.map_source hx.1) hx.2
    rw [hEmpty]
    exact contDiffOn_empty
