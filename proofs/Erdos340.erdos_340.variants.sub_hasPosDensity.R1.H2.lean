import OMAReductions.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

open Filter
open scoped Pointwise
open Erdos340

-- Credit: @jeonbik

private lemma hasPosDensity_of_cofinite {S : Set ℕ}
    (h : ∀ᶠ n in Filter.cofinite, n ∈ S) : S.HasPosDensity := by
  have hfin : Sᶜ.Finite := by
    have hm : {n : ℕ | n ∈ S} ∈ Filter.cofinite := h
    rw [Filter.mem_cofinite] at hm
    exact hm
  have hdens : S.HasDensity (1 : ℝ) := by
    rw [Set.HasDensity]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun b : ℕ => 1 - (Sᶜ.ncard : ℝ) / b) (h := fun _ : ℕ => (1 : ℝ))
    · have hlim : Filter.Tendsto (fun b : ℕ => (Sᶜ.ncard : ℝ) / b)
          Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      simpa using tendsto_const_nhds.sub hlim
    · exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with b hb1
      show 1 - (Sᶜ.ncard : ℝ) / b ≤ S.partialDensity Set.univ b
      have hb : b ≠ 0 := by omega
      have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
      have hcard : b ≤ (S ∩ Set.Iio b).ncard + Sᶜ.ncard := by
        have hsub : Set.Iio b ⊆ (S ∩ Set.Iio b) ∪ Sᶜ := by
          intro x hx
          by_cases hxS : x ∈ S
          · exact Or.inl ⟨hxS, hx⟩
          · exact Or.inr hxS
        calc b = (Set.Iio b).ncard := (Set.ncard_Iio_nat b).symm
          _ ≤ ((S ∩ Set.Iio b) ∪ Sᶜ).ncard :=
              Set.ncard_le_ncard hsub (((Set.finite_Iio b).inter_of_right S).union hfin)
          _ ≤ (S ∩ Set.Iio b).ncard + Sᶜ.ncard := Set.ncard_union_le _ _
      have hpd : S.partialDensity Set.univ b = ((S ∩ Set.Iio b).ncard : ℝ) / b := by
        simp [Set.partialDensity, Set.ncard_Iio]
      rw [hpd, le_div_iff₀ hbpos]
      have hcard' : (b : ℝ) ≤ (S ∩ Set.Iio b).ncard + Sᶜ.ncard := by
        exact_mod_cast hcard
      have hC : (Sᶜ.ncard : ℝ) / b * b = Sᶜ.ncard := by field_simp
      nlinarith [hcard', hC, hbpos]
    · exact Eventually.of_forall fun b => Set.partialDensity_le_one S Set.univ b

  exact ⟨(1 : ℝ), zero_lt_one, hdens⟩

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1.H2 := by
  intro h
  exact hasPosDensity_of_cofinite h
