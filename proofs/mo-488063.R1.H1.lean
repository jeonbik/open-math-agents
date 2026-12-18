import OMAReductions.R_mo_488063_R1
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod

-- MO 488063, reduction R1.H1: a weakly terminal vertex with finite group
-- makes the presented colimit finite.
-- Proof copied verbatim from the reduction file (weaklyTerminal_finite).
-- Credit: @jeonbik

open CategoryTheory
open OMA.S_mo_488063 (diagramRelations evalWord)

theorem OMA.solution : OMA.R_mo_488063_R1.H1 := by
  intro I _ F t ht hfin
  let P := PresentedGroup (diagramRelations F)
  let gen : (Σ i : I, F.obj i) → P := PresentedGroup.of
  have hmul (x y : F.obj t) : gen ⟨t, x⟩ * gen ⟨t, y⟩ = gen ⟨t, x * y⟩ := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := diagramRelations F) (x := FreeGroup.of ⟨t, x⟩ * FreeGroup.of ⟨t, y⟩)
      (y := FreeGroup.of ⟨t, x * y⟩) (Or.inl ⟨t, x, y, rfl⟩)
    simpa only [map_mul, PresentedGroup.of, gen] using h
  let f : F.obj t →* P :=
    { toFun := fun x => gen ⟨t, x⟩
      map_mul' := fun x y => (hmul x y).symm
      map_one' := by
        have h := hmul 1 1
        rw [one_mul] at h
        exact mul_left_cancel (h.trans (mul_one _).symm) }
  have hgen : Set.range gen ⊆ f.range := by
    rintro _ ⟨⟨i, x⟩, rfl⟩
    obtain ⟨a⟩ := ht i
    refine ⟨F.map a x, ?_⟩
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := diagramRelations F)
      (x := FreeGroup.of ⟨i, x⟩) (y := FreeGroup.of ⟨t, F.map a x⟩)
      (Or.inr ⟨i, t, a, x, rfl⟩)).symm
  have htop : (⊤ : Subgroup P) ≤ f.range := by
    rw [← PresentedGroup.closure_range_of (diagramRelations F)]
    exact (Subgroup.closure_le _).mpr hgen
  exact Finite.of_surjective f (MonoidHom.range_eq_top.mp (top_le_iff.mp htop))
