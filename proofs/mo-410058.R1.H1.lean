import OMAReductions.R_mo_410058_R1
import Mathlib

-- MO 410058, reduction R1.H1: abelian transitive topological group action
-- transports a topological group law to the compact Hausdorff space.
-- Proof copied verbatim from the reduction file (abelian_case).
-- Credit: @jeonbik

open scoped Manifold ContDiff

private lemma transport_law {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Group B] [IsTopologicalGroup B] (e : A ≃ₜ B) :
    letI := e.toEquiv.group
    IsTopologicalGroup A := by
  letI := e.toEquiv.group
  exact { continuous_mul := e.symm.continuous.comp
            ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
          continuous_inv := e.symm.continuous.comp e.continuous.inv }

theorem OMA.solution : OMA.R_mo_410058_R1.H1 := by
  intro M _ _ _ x G _ _ _ _ _ _ _ hc
  letI : IsMulCommutative G := hc
  let N := MulAction.stabilizer G x
  let f : G ⧸ N → M := MulAction.ofQuotientStabilizer G x
  have hf : Function.Bijective f := by
    refine ⟨MulAction.injective_ofQuotientStabilizer G x, ?_⟩
    intro y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x y
    exact ⟨QuotientGroup.mk a, ha⟩
  have hcont : Continuous f := by
    apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    exact continuous_id.smul continuous_const
  have hopen : IsOpenMap f := by
    intro U hU
    have he : f '' U = (fun a : G => a • x) '' ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' U) := by
      change f '' U = (f ∘ QuotientGroup.mk) '' _
      rw [Set.image_comp, Set.image_preimage_eq _ QuotientGroup.mk_surjective]
    rw [he]
    exact isOpenMap_smul_of_sigmaCompact x _ (hU.preimage (QuotientGroup.isQuotientMap_mk N).continuous)
  let e : (G ⧸ N) ≃ₜ M := (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hcont hopen
  -- Transport the group structure without changing the given topology.
  exact ⟨e.symm.toEquiv.group, transport_law e.symm⟩
