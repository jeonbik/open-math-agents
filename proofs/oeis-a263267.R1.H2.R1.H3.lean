import OMAReductions.R_oeis_a263267_R1_H2_R1

-- OEIS A263267, reduction R1.H2.R1.H3: a successful window
-- [r^2, (r+1)^2) propagates to the whole tail, given the divisor bound.
-- Original proof by strong induction: outside the window, A049820 m
-- is smaller than m and still at least r^2.
-- Credit: @jeonbik

open OMA.S_oeis_a263267

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H3 := by
  intro bound r z window m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hlt : m < (r + 1) ^ 2
    · exact window m hm hlt
    · have hge : r ^ 2 ≤ A049820 m := bound r m (by omega)
      have hpos : 0 < (r + 1) ^ 2 := by positivity
      have hmpos : 0 < m := by omega
      have hcard : 0 < (Nat.divisors m).card := by
        rw [Finset.card_pos]
        exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
      have hlt' : A049820 m < m := by
        unfold A049820
        omega
      obtain ⟨j, hj, heq⟩ := ih (A049820 m) hlt' hge
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, heq]
