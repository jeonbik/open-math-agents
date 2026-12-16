import OMAReductions.R_Erdos74_erdos_74_variants_sqrt_R2

-- Erdos 74 sqrt variant, reduction R2.H1: bridge from per-subgraph
-- Nat.sqrt n edge-deletion bounds to maxSubgraphEdgeDistToBipartite n
-- at most the real square root of n. The supremum over n-vertex
-- subgraphs is at most Nat.sqrt n, which is at most Real.sqrt n.
-- Credit: @jeonbik

theorem OMA.solution :
    OMA.R_Erdos74_erdos_74_variants_sqrt_R2.H1 := by
  intro V G hdel n
  have hnat : G.maxSubgraphEdgeDistToBipartite n ≤ Nat.sqrt n := by
    unfold SimpleGraph.maxSubgraphEdgeDistToBipartite
    by_cases hne : (SimpleGraph.subgraphEdgeDistsToBipartite G n).Nonempty
    · refine csSup_le hne ?_
      rintro m ⟨A, hcard, hfin, rfl⟩
      obtain ⟨E, hEsub, hEcard, hEbip⟩ := hdel n A hcard hfin
      exact le_trans (Nat.sInf_le ⟨E, hEsub, hEbip, rfl⟩) hEcard
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le _
  have hsqrt : (Nat.sqrt n : ℝ) ≤ (n : ℝ).sqrt := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' n
  exact le_trans (by exact_mod_cast hnat) hsqrt
