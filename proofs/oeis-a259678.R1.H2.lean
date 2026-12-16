import OMAReductions.R_oeis_a259678_R1

-- oeis-a259678, reduction R1.H2: level sets of (m, n) ↦ p(m)^2 + p(n)^2
-- are finite, where p is the partition function. The partition count
-- p(x) is at least x (the partitions (k+1) + 1 + ... + 1 for k < x
-- have distinct numbers of parts), so p(m)^2 + p(n)^2 = v forces
-- m ≤ v and n ≤ v.
-- Credit: @jeonbik

theorem OMA.solution : OMA.R_oeis_a259678_R1.H2 := by
  have hle : ∀ n : ℕ, n ≤ OMA.S_oeis_a259678.partitionCount n := by
    intro n
    show n ≤ Fintype.card (Nat.Partition n)
    nth_rewrite 1 [← Fintype.card_fin n]
    refine Fintype.card_le_of_injective
      (fun k : Fin n => Nat.Partition.ofSums n
        ((k.1 + 1) ::ₘ Multiset.replicate (n - k.1 - 1) 1)
        (by simp; omega)) ?_
    intro a b hab
    have hcard_eq : ∀ k : Fin n,
        ∀ h : ((k.1 + 1) ::ₘ Multiset.replicate (n - k.1 - 1) 1).sum = n,
        (Nat.Partition.ofSums n
          ((k.1 + 1) ::ₘ Multiset.replicate (n - k.1 - 1) 1) h).parts.card
          = n - k.1 := by
      intro k h
      show (Multiset.filter (· ≠ 0)
        ((k.1 + 1) ::ₘ Multiset.replicate (n - k.1 - 1) 1)).card = n - k.1
      rw [Multiset.filter_eq_self.mpr]
      · rw [Multiset.card_cons, Multiset.card_replicate]
        have hk := k.2
        omega
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.mem_replicate] at hx
        rcases hx with rfl | ⟨-, rfl⟩ <;> omega
    have hcard := congrArg (fun p : Nat.Partition n => p.parts.card) hab
    rw [hcard_eq a, hcard_eq b] at hcard
    apply Fin.ext
    have ha := a.2
    have hb := b.2
    omega
  intro v
  refine Set.Finite.subset
    (Finset.finite_toSet (Finset.range (v + 1) ×ˢ Finset.range (v + 1))) ?_
  rintro ⟨m, n⟩ hmn
  simp only [Set.mem_ofPred_eq] at hmn
  have hpos : ∀ x : ℕ, 1 ≤ OMA.S_oeis_a259678.partitionCount x := by
    intro x
    show 1 ≤ Fintype.card (Nat.Partition x)
    exact Fintype.card_pos
  have hm : m ≤ v := by
    have h1 : OMA.S_oeis_a259678.partitionCount m ≤
        OMA.S_oeis_a259678.partitionCount m ^ 2 :=
      le_self_pow₀ (hpos m) (by norm_num)
    have h2 := hle m
    omega
  have hn : n ≤ v := by
    have h1 : OMA.S_oeis_a259678.partitionCount n ≤
        OMA.S_oeis_a259678.partitionCount n ^ 2 :=
      le_self_pow₀ (hpos n) (by norm_num)
    have h2 := hle n
    omega
  simp [hm, hn]
