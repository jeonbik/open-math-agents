import OMAReductions.R_mo_313007_R1

-- MO 313007, reduction R1.H1: hereditary case of minimal injective coresolution.
-- Proof copied verbatim from the reduction file (hereditary_case).
-- Credit: @jeonbik

open CategoryTheory OMA.S_mo_313007

theorem essential_eq_top_of_injective {A M : Type} [Ring A]
    [AddCommGroup M] [Module A M] (P : Submodule A M) (hP : IsEssential P)
    [Module.Injective A P] : P = ⊤ := by
  obtain ⟨r, hr⟩ := Module.Injective.extension_property A P P M P.subtype
    (fun _ _ h => Subtype.ext h) (LinearMap.id : P →ₗ[A] P)
  have hsplit : IsCompl P (LinearMap.ker r) :=
    LinearMap.isCompl_of_proj (fun x => LinearMap.congr_fun hr x)
  have hk : LinearMap.ker r = ⊥ := by
    by_contra hne
    exact hP _ hne hsplit.disjoint.symm.eq_bot
  simpa [hk] using hsplit.sup_eq_top

theorem subsingleton_of_essential_range_zero {A M N : Type} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (hf : IsEssential (LinearMap.range f)) (hz : f = 0) :
    Subsingleton N := by
  have ht : (⊤ : Submodule A N) = ⊥ := by
    by_contra h
    exact hf ⊤ h (by simp [hz])
  refine ⟨fun x y => ?_⟩
  have hz' (z : N) : z = 0 := by
    have hm : z ∈ (⊥ : Submodule A N) := ht ▸ Submodule.mem_top
    exact (Submodule.mem_bot (R := A)).mp hm
  exact (hz' x).trans (hz' y).symm

/-- Dimension shifting makes the first cosyzygy injective. Its essential inclusion
into the next term must then be onto, so every subsequent differential has zero range. -/
theorem OMA.solution : OMA.R_mo_313007_R1.H1 := by
  intro A _ h₂ I ι d h
  rcases h with ⟨hι, hιd, hex, hinj, _, hess⟩
  let P := LinearMap.range (d 0)
  have he : Function.Exact ι (d 0).rangeRestrict := by
    intro x
    change (d 0).rangeRestrict x = 0 ↔ x ∈ Set.range ι
    exact (show (d 0).rangeRestrict x = 0 ↔ d 0 x = 0 from
      ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩).trans (hιd x)
  let S : ShortComplex (ModuleCat.{0} A) :=
    ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom (d 0).rangeRestrict)
      (by exact ModuleCat.hom_ext he.linearMap_comp_eq_zero)
  have hs : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S he hι (d 0).surjective_rangeRestrict
  have hi₀ : Injective S.X₂ := (Module.injective_iff_injective_object A (I 0)).mp (hinj 0)
  have hdim : HasInjectiveDimensionLT S.X₁ 2 :=
    hasInjectiveDimensionLT_of_enoughProjectives S.X₁ 2 h₂
  have hi₁ : Injective S.X₃ := injective_iff_hasInjectiveDimensionLT_one.mpr
    ((hs.hasInjectiveDimensionLT_X₃_iff 0 hi₀).mpr hdim)
  let : Module.Injective A P := (Module.injective_iff_injective_object A P).mpr hi₁
  have hr : LinearMap.range (d 0) = ⊤ := essential_eq_top_of_injective P (hess 0)
  have hz (j : ℕ) : d (j + 1) = 0 := by
    induction j with
    | zero =>
      apply LinearMap.ker_eq_top.mp
      exact (hex 0).linearMap_ker_eq.trans hr
    | succ j ih =>
      have : Subsingleton (I (j + 1 + 1)) :=
        subsingleton_of_essential_range_zero (d (j + 1)) (hess (j + 1)) ih
      ext x
      change d (j + 1 + 1) x = 0
      rw [show x = 0 from Subsingleton.elim _ _, map_zero]
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 + 1 := ⟨i - 2, by omega⟩
  exact subsingleton_of_essential_range_zero (d (j + 1)) (hess (j + 1)) (hz j)
