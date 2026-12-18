import OMAReductions.R_mo_424581_R1

-- MO 424581, reduction R1.H1: uncountable compact metrizable case, via the
-- Borel isomorphism of uncountable Polish spaces.
-- Proof copied verbatim from the reduction file (h1_holds and its helpers).
-- Credit: @jeonbik

open MeasureTheory TopologicalSpace
open OMA.S_mo_424581 (Bidual arensMul bidualStar IsUniversallyMeasurable)

section MetrizableCase

private theorem polish_of_compact_metrizable (X : Type) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : PolishSpace X := by
  let := metrizableSpaceMetric X
  infer_instance

private theorem universal_preimage {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {f : Y → X} (hf : Measurable f)
    {M : Set X} (hM : IsUniversallyMeasurable M) : IsUniversallyMeasurable (f ⁻¹' M) := by
  intro μ hμ _
  have : IsFiniteMeasure μ := hμ
  have : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
  have hr : (μ.map f).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact (hM (μ.map f) inferInstance hr).preimage (hf.quasiMeasurePreserving μ)

/-- The Borel isomorphism and its inverse transport completed measurability
by pushing forward each finite measure into a space where it is regular. -/
theorem OMA.solution : OMA.R_mo_424581_R1.H1 := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ hX hY
  have : PolishSpace X := polish_of_compact_metrizable X
  have : PolishSpace Y := polish_of_compact_metrizable Y
  let e := PolishSpace.measurableEquivOfNotCountable hX hY
  refine ⟨e.toEquiv, fun M => ⟨?_, ?_⟩⟩
  · intro hM
    change IsUniversallyMeasurable (e '' M)
    rw [e.image_eq_preimage_symm]
    exact universal_preimage e.symm.measurable hM
  · intro hM
    have hp := universal_preimage e.measurable hM
    change IsUniversallyMeasurable (e.toEquiv ⁻¹' (e.toEquiv '' M)) at hp
    rwa [Set.preimage_image_eq _ e.toEquiv.injective] at hp

end MetrizableCase
