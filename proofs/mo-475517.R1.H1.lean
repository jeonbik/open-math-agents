import OMAReductions.R_mo_475517_R1

-- MO 475517, reduction R1.H1: countable-witness selection. The selector
-- picks the first eligible output; its least-index cells are measurable in
-- any family closed under complements and countable unions.
-- Credit: @jeonbik

open OMA.S_mo_475517

private lemma predOr {α : Type} {M : (α → Prop) → Prop}
    (hUnion : ∀ F : ℕ → α → Prop, (∀ j, M (F j)) → M (fun x => ∃ j, F j x))
    {P Q : α → Prop} (hP : M P) (hQ : M Q) : M (fun x => P x ∨ Q x) := by
  classical
  have h : M (fun x => ∃ j : ℕ, (if j = 0 then P else Q) x) :=
    hUnion (fun j => if j = 0 then P else Q) (by
      intro j
      by_cases hj : j = 0 <;> simp [hj, hP, hQ])
  have he : (fun x => ∃ j : ℕ, (if j = 0 then P else Q) x) = (fun x => P x ∨ Q x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨j, hj⟩
      by_cases hj0 : j = 0
      · exact Or.inl (by simpa [hj0] using hj)
      · exact Or.inr (by simpa [hj0] using hj)
    · rintro (hp | hq)
      · exact ⟨0, by simpa using hp⟩
      · exact ⟨1, by simpa using hq⟩
  exact he ▸ h

private lemma predAnd {α : Type} {M : (α → Prop) → Prop}
    (hCompl : ∀ P : α → Prop, M P → M (fun x => ¬ P x))
    (hUnion : ∀ F : ℕ → α → Prop, (∀ j, M (F j)) → M (fun x => ∃ j, F j x))
    {P Q : α → Prop} (hP : M P) (hQ : M Q) : M (fun x => P x ∧ Q x) := by
  classical
  have h := hCompl _ (predOr hUnion (hCompl _ hP) (hCompl _ hQ))
  simpa only [not_or, not_not] using h


theorem OMA.solution : OMA.R_mo_475517_R1.H1 := by
  classical
  intro M hCompl hUnion R outputs hTests hHit
  let idx : (ℕ → Bool) → ℕ := fun X => Nat.find (hHit X)
  have hGood (X : ℕ → Bool) : R X (outputs (idx X)) := Nat.find_spec (hHit X)
  have hTrue : M (fun _ => True) := by
    have he : (fun X => ∃ j, R X (outputs j)) = (fun _ => True) :=
      funext (fun X => propext ⟨fun _ => trivial, fun _ => hHit X⟩)
    exact he ▸ hUnion _ hTests
  have hFalse : M (fun _ => False) := by simpa using hCompl _ hTrue
  have hCells (j : ℕ) : M (fun X => idx X = j) := by
    have hPrevious : M (fun X => ∃ i, i < j ∧ R X (outputs i)) := by
      apply hUnion
      intro i
      by_cases hi : i < j
      · simpa only [hi, true_and] using hTests i
      · simpa only [hi, false_and] using hFalse
    have he : (fun X => idx X = j) =
        (fun X => R X (outputs j) ∧ ¬ ∃ i, i < j ∧ R X (outputs i)) := by
      funext X
      apply propext
      constructor
      · intro h
        subst j
        exact ⟨hGood X, fun ⟨i, hi, hRi⟩ => Nat.find_min (hHit X) hi hRi⟩
      · rintro ⟨hj, hPrev⟩
        exact le_antisymm (Nat.find_min' (hHit X) hj)
          (le_of_not_gt (fun hi => hPrev ⟨idx X, hi, hGood X⟩))
    rw [he]
    exact predAnd hCompl hUnion (hTests j) (hCompl _ hPrevious)
  refine ⟨fun X => outputs (idx X), hGood, ?_⟩
  intro B
  have hu : M (fun X => ∃ j, idx X = j ∧ B (outputs j)) := by
    apply hUnion
    intro j
    by_cases hj : B (outputs j)
    · simpa only [hj, and_true] using hCells j
    · simpa only [hj, and_false] using hFalse
  have he : (fun X => ∃ j, idx X = j ∧ B (outputs j)) =
      (fun X => B (outputs (idx X))) := by
    funext X
    apply propext
    exact ⟨fun ⟨j, h, hj⟩ => h.symm ▸ hj, fun hx => ⟨idx X, rfl, hx⟩⟩
  exact he ▸ hu
