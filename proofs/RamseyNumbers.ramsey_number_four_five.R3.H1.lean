import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Algebra.Group.Fin.Basic

open SimpleGraph

-- Ramsey R(4,5), reduction R3.H1: circulant graph on Fin 24 with jumps
-- 1, 2, 4, 8, 9 is K4-free and its complement is K5-free.
-- Proof copied verbatim from the reduction file (lower_witness + helper).
-- Credit: @jeonbik

private theorem cliqueFree_of_neighborhood_test
    {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {k : ℕ}
    (htrans : ∀ x y d, G.Adj (x + d) (y + d) ↔ G.Adj x y)
    (htest : (((Finset.univ.filter (G.Adj 0)).powersetCard k).filter
      (fun s : Finset (Fin 24) => G.IsClique (s : Set (Fin 24)))) = ∅) : G.CliqueFree (k + 1) := by
  intro s hs
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
  let f : Fin 24 ↪ Fin 24 := ⟨fun x => x + -a, fun _ _ h => add_right_cancel h⟩
  let t := s.map f
  have hzero : (0 : Fin 24) ∈ t := by
    exact Finset.mem_map.mpr ⟨a, ha, add_neg_cancel a⟩
  have ht : G.IsClique (t : Set (Fin 24)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact (htrans u v (-a)).2 (hs.isClique hu hv (ne_of_apply_ne f hxy))
  let r := t.erase 0
  have hcard : r.card = k := by
    have h := Finset.card_erase_add_one hzero
    change r.card + 1 = (s.map f).card at h
    rwa [Finset.card_map, hs.card_eq, Nat.add_right_cancel_iff] at h
  have hsub : r ⊆ Finset.univ.filter (G.Adj 0) := by
    intro x hx
    obtain ⟨hx0, hxt⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht hzero hxt (Ne.symm hx0)⟩
  have hr : G.IsClique (r : Set (Fin 24)) := ht.subset (Finset.erase_subset _ _)
  have hm : r ∈ ((Finset.univ.filter (G.Adj 0)).powersetCard k).filter
      (fun s : Finset (Fin 24) => G.IsClique (s : Set (Fin 24))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hr⟩
  rw [htest] at hm
  exact Finset.notMem_empty _ hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R3.H1 := by
  unfold H1
  constructor
  · apply cliqueFree_of_neighborhood_test (k := 3)
    · intro x y d
      exact circulantGraph_adj_translate
    · decide
  · apply cliqueFree_of_neighborhood_test (k := 4)
    · intro x y d
      have hne : x + d ≠ y + d ↔ x ≠ y :=
        ⟨fun h e => h (congrArg (· + d) e), fun h e => h (add_right_cancel e)⟩
      simp only [compl_adj, circulantGraph_adj_translate, hne]
    · decide
