import OMAReductions.R_mo_208045_R1

-- MO 208045, reduction R1.H1: a nilpotent group has no nonidentity
-- element in its perfect radical. Proof copied verbatim from the
-- reduction file (nilpotent_has_trivial_perfect_radical and its
-- private helper perfect_le_lcs).
-- Credit: @jeonbik

open OMA.S_mo_208045

private theorem perfect_le_lcs {G : Type} [Group G] (K : Subgroup' G)
    (hK : IsPerfect K) (n : Nat) :
    ∀ x : G, K.mem x → (lowerCentralSeries G n).mem x := by
  induction n with
  | zero => intro x hx; trivial
  | succ n ih =>
    intro x hx
    have hx' := hK x hx
    clear hx
    change GenClosure (fun z : G => ∃ a b : G, K.mem a ∧ K.mem b ∧
      z = a * b * a⁻¹ * b⁻¹) x at hx'
    induction hx' with
    | of h =>
      rcases h with ⟨a, b, _, hb, rfl⟩
      exact GenClosure.of ⟨a, b, trivial, ih b hb, rfl⟩
    | one => exact (lowerCentralSeries G (n + 1)).one_mem
    | mul _ _ ha hb => exact (lowerCentralSeries G (n + 1)).mul_mem ha hb
    | inv _ ha => exact (lowerCentralSeries G (n + 1)).inv_mem ha

theorem OMA.solution : OMA.R_mo_208045_R1.H1 := by
  intro G _ hG x hx
  obtain ⟨c, hc⟩ := hG
  change GenClosure (fun z : G => ∃ K : Subgroup' G, IsPerfect K ∧ K.mem z) x at hx
  induction hx with
  | of h =>
    rcases h with ⟨K, hK, hxK⟩
    exact hc _ (perfect_le_lcs K hK c _ hxK)
  | one => rfl
  | mul _ _ ha hb => rw [ha, hb, one_mul]
  | inv _ ha => rw [ha, inv_one]
