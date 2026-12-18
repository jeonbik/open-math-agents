import OMAReductions.R_mo_37380_R1
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Kuratowski

-- MO 37380, reduction R1.H1: convex model case, closed contractible
-- neighborhoods that are strongly locally contractible.
-- Proof copied verbatim from the reduction file (convex_case).
-- Credit: @jeonbik

open Topology Set Filter

private theorem contractible_ball_preimage {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : IsEmbedding f)
    (hc : Convex ℝ (range f)) (x : X) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace (f ⁻¹' Metric.closedBall (f x) r) := by
  let D := range f ∩ Metric.closedBall (f x) r
  have heq : f ⁻¹' D = f ⁻¹' Metric.closedBall (f x) r := by
    ext y
    exact ⟨fun hy => hy.2, fun hy => ⟨mem_range_self y, hy⟩⟩
  rw [← heq]
  exact (hf.homeomorphOfSubsetRange (s := D) inter_subset_left).contractibleSpace_iff.mpr
    ((hc.inter (convex_closedBall (f x) r)).contractibleSpace
      ⟨f x, mem_range_self x, Metric.mem_closedBall_self hr.le⟩)

private theorem slc_of_convex_range {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : IsEmbedding f)
    (hc : Convex ℝ (range f)) : StronglyLocallyContractibleSpace X := by
  refine StronglyLocallyContractibleSpace.of_bases
    (p := fun _ (r : ℝ) => 0 < r)
    (s := fun x r => f ⁻¹' Metric.closedBall (f x) r) ?_ ?_
  · intro x
    exact hf.isInducing.basis_nhds Metric.nhds_basis_closedBall
  · intro x r hr
    exact contractible_ball_preimage hf hc x hr

/-- Pull back closed convex ball sections and use the same construction within each section. -/
theorem OMA.solution : OMA.R_mo_37380_R1.H1 := by
  intro X _ hmodel x U hU
  obtain ⟨n, C, _, hC, ⟨e⟩⟩ := hmodel
  let f : X → EuclideanSpace ℝ (Fin n) := Subtype.val ∘ e
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hRange : range f = C := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hz
      obtain ⟨y, hy⟩ := e.surjective ⟨z, hz⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  have hConv : Convex ℝ (range f) := hRange.symm ▸ hC
  have hb : (𝓝 x).HasBasis (fun r : ℝ => 0 < r)
      (fun r => f ⁻¹' Metric.closedBall (f x) r) :=
    hf.isInducing.basis_nhds Metric.nhds_basis_closedBall
  obtain ⟨r, hr, hsub⟩ := hb.mem_iff.mp hU
  let V := f ⁻¹' Metric.closedBall (f x) r
  refine ⟨V, hb.mem_of_mem hr, hsub, Metric.isClosed_closedBall.preimage hf.continuous,
    contractible_ball_preimage hf hConv x hr, ?_⟩
  let g : V → EuclideanSpace ℝ (Fin n) := f ∘ Subtype.val
  have hg : IsEmbedding g := hf.comp IsEmbedding.subtypeVal
  have hgRange : range g = range f ∩ Metric.closedBall (f x) r := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨mem_range_self y.val, y.property⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  apply slc_of_convex_range hg
  rw [hgRange]
  exact hConv.inter (convex_closedBall (f x) r)

