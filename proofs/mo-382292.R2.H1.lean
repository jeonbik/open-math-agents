import OMAReductions.R_mo_382292_R2

-- MO 382292, reduction R2.H1: closed segments on a common affine line have
-- a two-point transversal if no three are pairwise disjoint.
-- Proof copied verbatim from the reduction file (closed_segments, greedy_intervals).
-- Credit: @jeonbik

private theorem greedy_intervals {α : Type*} (s : Finset α) (l r : α → ℝ)
    (hlr : ∀ A ∈ s, l A ≤ r A)
    (h : ∀ A ∈ s, ∀ B ∈ s, ∀ C ∈ s, ¬ (r A < l B ∧ r B < l C)) :
    ∃ x y : ℝ, ∀ A ∈ s, x ∈ Set.Icc (l A) (r A) ∨ y ∈ Set.Icc (l A) (r A) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨A, hA, hmin⟩ := s.exists_min_image r hs
    let tail := s.filter (fun B => r A < l B)
    by_cases ht : tail.Nonempty
    · obtain ⟨B, hB, hmin'⟩ := tail.exists_min_image r ht
      have hBt : B ∈ s ∧ r A < l B := Finset.mem_filter.mp hB
      refine ⟨r A, r B, ?_⟩
      intro C hC
      by_cases hc : l C ≤ r A
      · exact Or.inl ⟨hc, hmin C hC⟩
      · have hCt : C ∈ tail := Finset.mem_filter.mpr ⟨hC, lt_of_not_ge hc⟩
        exact Or.inr ⟨le_of_not_gt (fun hBC => h A hA B hBt.1 C hC ⟨hBt.2, hBC⟩),
          hmin' C hCt⟩
    · refine ⟨r A, r A, ?_⟩
      intro C hC
      exact Or.inl ⟨le_of_not_gt (fun hc => ht ⟨C, Finset.mem_filter.mpr ⟨hC, hc⟩⟩),
        hmin C hC⟩
  · exact ⟨0, 0, fun A hA => (hs ⟨A, hA⟩).elim⟩


theorem OMA.solution : OMA.R_mo_382292_R2.H1 := by
  classical
  intro F hline hdisj
  obtain ⟨o, v, hv, hseg⟩ := hline
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => o + t • v
  have hf : Function.Injective f := by
    intro a b hab
    have he : a • v = b • v := add_left_cancel hab
    have hz : (a - b) • v = 0 := by rw [sub_smul, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)
  have hend : ∀ A : {A // A ∈ F}, ∃ l r : ℝ, l ≤ r ∧
      A.val = f '' Set.Icc l r := fun A => hseg A.val A.property
  choose l r hlr heq using hend
  have separated (A B : {A // A ∈ F}) (hab : r A < l B) : Disjoint A.val B.val := by
    rw [heq A, heq B, Set.disjoint_left]
    rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    have he : a = b := hf (hax.trans hbx.symm)
    exact (not_lt_of_ge (le_trans (he ▸ hb.1) ha.2)) hab
  have hchain : ∀ A ∈ F.attach, ∀ B ∈ F.attach, ∀ C ∈ F.attach,
      ¬ (r A < l B ∧ r B < l C) := by
    intro A _ B _ C _ h
    exact hdisj A.val A.property B.val B.property C.val C.property
      ⟨separated A B h.1, separated A C (lt_trans (lt_of_lt_of_le h.1 (hlr B)) h.2),
        separated B C h.2⟩
  obtain ⟨x, y, hxy⟩ := greedy_intervals F.attach l r (fun A _ => hlr A) hchain
  refine ⟨f x, f y, ?_⟩
  intro A hA
  let A' : {A // A ∈ F} := ⟨A, hA⟩
  change f x ∈ A'.val ∨ f y ∈ A'.val
  rw [heq A']
  rcases hxy A' (Finset.mem_attach F A') with hx | hy
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨y, hy, rfl⟩
