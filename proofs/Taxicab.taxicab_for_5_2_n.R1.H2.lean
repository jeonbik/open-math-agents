import OMAReductions.R_Taxicab_taxicab_for_5_2_n_R1
import FormalConjectures.Wikipedia.Taxicab

open Taxicab

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_Taxicab_taxicab_for_5_2_n_R1.H2 := by
  intro h
  obtain ⟨x, hx⟩ := h
  exact ⟨2, le_rfl, x, hx⟩
