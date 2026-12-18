import OMAReductions.R_mo_413326_R1

-- MO 413326, reduction R1.H1: torus case has a single globally injective
-- continuous map into Euclidean space.
-- Proof copied verbatim from the reduction file (torus_case).
-- Credit: @jeonbik

open Set

theorem OMA.solution : OMA.R_mo_413326_R1.H1 := by
  intro n X _ _ _ _ _ hX
  obtain ⟨e⟩ := hX
  let idx : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
  let g : (Fin n → Circle) → Fin (2 * n) → ℝ := fun z j ↦
    if (idx.symm j).1 = 0 then (z (idx.symm j).2 : ℂ).re else (z (idx.symm j).2 : ℂ).im
  have hg : Continuous g := by
    apply continuous_pi
    intro j
    have hc : Continuous (fun z : Fin n → Circle ↦ (z (idx.symm j).2 : ℂ)) :=
      continuous_subtype_val.comp (continuous_apply (idx.symm j).2)
    dsimp only [g]
    split
    · exact Complex.continuous_re.comp hc
    · exact Complex.continuous_im.comp hc
  have hi : Function.Injective g := by
    intro z w h
    funext i
    apply Circle.coe_injective
    apply Complex.ext
    · simpa [g] using congrFun h (idx (0, i))
    · simpa [g] using congrFun h (idx (1, i))
  let eucl := (PiLp.homeomorph 2 (fun _ : Fin (2 * n) ↦ ℝ)).symm
  exact ⟨⟨eucl ∘ g ∘ e, eucl.continuous.comp (hg.comp e.continuous)⟩,
    eucl.injective.comp (hi.comp e.injective)⟩
