import OMAReductions.R_oeis_a357433_R1

-- OEIS A357433, reduction R1.H1: every m with 1 ≤ m ≤ 20 occurs in the
-- greedy binary-concatenation permutation. All of 1, …, 20 occur among the
-- first 26 terms; the terms are pinned down one at a time by decidable
-- admissibility and minimality checks for the sInf defining `next`.
-- Credit: @jeonbik

open OMA.S_oeis_a357433

private theorem next_eq {l : List ℕ} {v : ℕ}
    (hv : 0 < v ∧ v ∉ l ∧
      List.IsInfix (bin (v + l.sum)) (l.reverse.map bin).flatten)
    (hmin : ∀ m ∈ Finset.range v, ¬ (0 < m ∧ m ∉ l ∧
      List.IsInfix (bin (m + l.sum)) (l.reverse.map bin).flatten)) :
    next l = v := by
  apply le_antisymm (Nat.sInf_le hv)
  by_contra h
  push_neg at h
  have hne : {m | 0 < m ∧ m ∉ l ∧
      List.IsInfix (bin (m + l.sum)) (l.reverse.map bin).flatten}.Nonempty :=
    ⟨v, hv⟩
  exact hmin _ (Finset.mem_range.mpr h) (Nat.sInf_mem hne)

theorem OMA.solution : OMA.R_oeis_a357433_R1.H1 := by
  intro m hm1 hm20
  have t0 : terms 0 = [2, 1] := rfl
  have t1 : terms 1 = [3, 2, 1] := by
    rw [show terms 1 = next (terms 0) :: terms 0 from rfl, t0]
    congr 1
    exact next_eq (by decide) (by decide)
  have t2 : terms 2 = [5, 3, 2, 1] := by
    rw [show terms 2 = next (terms 1) :: terms 1 from rfl, t1]
    congr 1
    exact next_eq (by decide) (by decide)
  have t3 : terms 3 = [12, 5, 3, 2, 1] := by
    rw [show terms 3 = next (terms 2) :: terms 2 from rfl, t2]
    congr 1
    exact next_eq (by decide) (by decide)
  have t4 : terms 4 = [4, 12, 5, 3, 2, 1] := by
    rw [show terms 4 = next (terms 3) :: terms 3 from rfl, t3]
    congr 1
    exact next_eq (by decide) (by decide)
  have t5 : terms 5 = [9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 5 = next (terms 4) :: terms 4 from rfl, t4]
    congr 1
    exact next_eq (by decide) (by decide)
  have t6 : terms 6 = [10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 6 = next (terms 5) :: terms 5 from rfl, t5]
    congr 1
    exact next_eq (by decide) (by decide)
  have t7 : terms 7 = [11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 7 = next (terms 6) :: terms 6 from rfl, t6]
    congr 1
    exact next_eq (by decide) (by decide)
  have t8 : terms 8 = [16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 8 = next (terms 7) :: terms 7 from rfl, t7]
    congr 1
    exact next_eq (by decide) (by decide)
  have t9 : terms 9 = [14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 9 = next (terms 8) :: terms 8 from rfl, t8]
    congr 1
    exact next_eq (by decide) (by decide)
  have t10 : terms 10 = [6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 10 = next (terms 9) :: terms 9 from rfl, t9]
    congr 1
    exact next_eq (by decide) (by decide)
  have t11 : terms 11 = [7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 11 = next (terms 10) :: terms 10 from rfl, t10]
    congr 1
    exact next_eq (by decide) (by decide)
  have t12 : terms 12 = [18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 12 = next (terms 11) :: terms 11 from rfl, t11]
    congr 1
    exact next_eq (by decide) (by decide)
  have t13 : terms 13 = [17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 13 = next (terms 12) :: terms 12 from rfl, t12]
    congr 1
    exact next_eq (by decide) (by decide)
  have t14 : terms 14 = [13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 14 = next (terms 13) :: terms 13 from rfl, t13]
    congr 1
    exact next_eq (by decide) (by decide)
  have t15 : terms 15 = [15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 15 = next (terms 14) :: terms 14 from rfl, t14]
    congr 1
    exact next_eq (by decide) (by decide)
  have t16 : terms 16 = [8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 16 = next (terms 15) :: terms 15 from rfl, t15]
    congr 1
    exact next_eq (by decide) (by decide)
  have t17 : terms 17 = [20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 17 = next (terms 16) :: terms 16 from rfl, t16]
    congr 1
    exact next_eq (by decide) (by decide)
  have t18 : terms 18 = [22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 18 = next (terms 17) :: terms 17 from rfl, t17]
    congr 1
    exact next_eq (by decide) (by decide)
  have t19 : terms 19 = [24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 19 = next (terms 18) :: terms 18 from rfl, t18]
    congr 1
    exact next_eq (by decide) (by decide)
  have t20 : terms 20 = [33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 20 = next (terms 19) :: terms 19 from rfl, t19]
    congr 1
    exact next_eq (by decide) (by decide)
  have t21 : terms 21 = [26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 21 = next (terms 20) :: terms 20 from rfl, t20]
    congr 1
    exact next_eq (by decide) (by decide)
  have t22 : terms 22 = [31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 22 = next (terms 21) :: terms 21 from rfl, t21]
    congr 1
    exact next_eq (by decide) (by decide)
  have t23 : terms 23 = [21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 23 = next (terms 22) :: terms 22 from rfl, t22]
    congr 1
    exact next_eq (by decide) (by decide)
  have t24 : terms 24 = [19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 24 = next (terms 23) :: terms 23 from rfl, t23]
    congr 1
    exact next_eq (by decide) (by decide)
  have t25 : terms 25 = [25, 19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 25 = next (terms 24) :: terms 24 from rfl, t24]
    congr 1
    exact next_eq (by decide) (by decide)
  have t26 : terms 26 = [35, 25, 19, 21, 31, 26, 33, 24, 22, 20, 8, 15, 13, 17, 18, 7, 6, 14, 16, 11, 10, 9, 4, 12, 5, 3, 2, 1] := by
    rw [show terms 26 = next (terms 25) :: terms 25 from rfl, t25]
    congr 1
    exact next_eq (by decide) (by decide)
  interval_cases m
  · exact ⟨1, by rw [OMA.R_oeis_a357433_R1.a_eq 1 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨2, by rw [OMA.R_oeis_a357433_R1.a_eq 2 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨3, by rw [OMA.R_oeis_a357433_R1.a_eq 3 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨6, by rw [OMA.R_oeis_a357433_R1.a_eq 6 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨4, by rw [OMA.R_oeis_a357433_R1.a_eq 4 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨12, by rw [OMA.R_oeis_a357433_R1.a_eq 12 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨13, by rw [OMA.R_oeis_a357433_R1.a_eq 13 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨18, by rw [OMA.R_oeis_a357433_R1.a_eq 18 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨7, by rw [OMA.R_oeis_a357433_R1.a_eq 7 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨8, by rw [OMA.R_oeis_a357433_R1.a_eq 8 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨9, by rw [OMA.R_oeis_a357433_R1.a_eq 9 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨5, by rw [OMA.R_oeis_a357433_R1.a_eq 5 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨16, by rw [OMA.R_oeis_a357433_R1.a_eq 16 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨11, by rw [OMA.R_oeis_a357433_R1.a_eq 11 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨17, by rw [OMA.R_oeis_a357433_R1.a_eq 17 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨10, by rw [OMA.R_oeis_a357433_R1.a_eq 10 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨15, by rw [OMA.R_oeis_a357433_R1.a_eq 15 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨14, by rw [OMA.R_oeis_a357433_R1.a_eq 14 24 (by norm_num) (by norm_num), t24]; decide⟩
  · exact ⟨26, by rw [OMA.R_oeis_a357433_R1.a_eq 26 26 (by norm_num) (by norm_num), t26]; decide⟩
  · exact ⟨19, by rw [OMA.R_oeis_a357433_R1.a_eq 19 24 (by norm_num) (by norm_num), t24]; decide⟩
