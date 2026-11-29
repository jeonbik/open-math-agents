import Std
namespace OMA.S_oeis_a074636
def b (n : Nat) : Nat → Int
  | 0 => n
  | 1 => n
  | k+2 => b n (k+1) - Int.fdiv (k+1) (b n (k+1))
theorem initial (n k : Nat) (h : k ≤ n) : b n k = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [b, ih (by omega)]
      have hz : ((k : Int)+1).fdiv n = 0 := by
        rw [Int.fdiv_eq_ediv_of_nonneg (a := (k : Int)+1) (b := (n : Int)) (by omega)]
        apply Int.ediv_eq_zero_of_lt <;> omega
      omega
#print axioms initial
theorem descent (n j : Nat) (hn : 0 < n) (bound : 3*j < n+3) :
    b n (n+j) = (n : Int)-j := by
  induction j with
  | zero => simpa using initial n n (Nat.le_refl n)
  | succ j ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have step : b (m+1) (m+1+(j+1)) =
        b (m+1) (m+1+j) - ((m : Int)+1+j).fdiv (b (m+1) (m+1+j)) := by
      rw [show m+1+(j+1)=m+j+2 by omega, b]
      simp [Nat.add_assoc, Nat.add_comm, Int.add_assoc, Int.add_comm]
    rw [step, ih (by omega)]
    have hd : (0 : Int) < (m+1 : Nat)- (j : Int) := by omega
    rw [Int.fdiv_eq_ediv_of_nonneg (a := (m : Int)+1+j) (b := ((m+1 : Nat) : Int)-j) (by omega)]
    have hq : ((m : Int)+1+j) / (((m+1 : Nat) : Int)-j) = 1 := by
      apply (Int.ediv_eq_iff_of_pos hd).mpr
      simp only [Int.one_mul]; omega
    omega
#print axioms descent

theorem step_eq (n k : Nat) (hk : 0 < k) :
    b n (k+1) = b n k - (k : Int).fdiv (b n k) := by
  cases k with
  | zero => omega
  | succ k => simp [b, -Int.reduceFDiv]

theorem leaves_negative (n k : Nat) (hk : 0 < k) :
    ∃ t, 0 ≤ b n (k+t) := by
  apply Classical.byContradiction
  intro h
  have hneg (t : Nat) : b n (k+t) < 0 := by
    apply Int.lt_of_not_ge
    intro hp
    exact h ⟨t, hp⟩
  have bound (t : Nat) : b n k + t ≤ b n (k+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, step_eq _ _ (by omega)]
      have hq := Int.fdiv_neg_of_neg_of_pos (a := -((k+t : Nat) : Int))
        (b := -(b n (k+t))) (by omega) (by have := hneg t; omega)
      rw [Int.neg_fdiv_neg] at hq
      omega
  have hb := bound ((-b n k).toNat)
  have he := hneg ((-b n k).toNat)
  omega

theorem leaves_positive (n k : Nat) (hk : 0 < k) :
    ∃ t, b n (k+t) ≤ 0 := by
  apply Classical.byContradiction
  intro h
  have hp (t : Nat) : 0 < b n (k+t) := by
    apply Int.lt_of_not_ge
    intro hn
    exact h ⟨t, hn⟩
  have bound (t : Nat) : b n (k+t) ≤ b n k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, step_eq _ _ (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by have := hp t; omega)]
      have := Int.ediv_nonneg (a := ((k+t : Nat) : Int)) (b := b n (k+t)) (by omega) (by have := hp t; omega)
      omega
  let start := (b n k).toNat
  have decay (t : Nat) : b n (k+(start+t)) + t ≤ b n k := by
    induction t with
    | zero => simpa using bound start
    | succ t ih =>
      have hindex : k + (start + (t+1)) = (k+(start+t))+1 := by omega
      rw [hindex, step_eq _ _ (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by have := hp (start+t); omega)]
      have hq : 1 ≤ (((k+(start+t) : Nat) : Int) / b n (k+(start+t))) := by
        apply (Int.le_ediv_iff_mul_le (hp (start+t))).mpr
        rw [Int.one_mul]
        have := bound (start+t)
        dsimp [start] at *
        omega
      omega
  have hb := decay start
  have he := hp (start+start)
  dsimp [start] at *
  omega

#print axioms leaves_negative
#print axioms leaves_positive

theorem crosses_if_no_zero (n : Nat) (hz : ∀ k, 1 ≤ k → b n k ≠ 0) :
    ∀ k : Nat, 1 ≤ k → ∃ i j, k ≤ i ∧ i < j ∧ b n i < 0 ∧ 0 < b n j := by
  intro k hk
  obtain ⟨t, ht⟩ := leaves_positive n k hk
  have hi : b n (k+t) < 0 := by have := hz (k+t) (by omega); omega
  obtain ⟨u, hu⟩ := leaves_negative n (k+t+1) (by omega)
  have hj : 0 < b n (k+t+1+u) := by have := hz (k+t+1+u) (by omega); omega
  exact ⟨k+t, k+t+1+u, by omega, by omega, hi, hj⟩

#print axioms crosses_if_no_zero

-- Remaining goal: rule out an orbit that crosses zero infinitely often without landing on it.
theorem main : ∀ n : Nat, 1 ≤ n → ∃ k : Nat, 1 ≤ k ∧ b n k = 0 := by
  intro n hn
  apply Classical.byContradiction
  intro h
  have hz : ∀ k, 1 ≤ k → b n k ≠ 0 := fun k hk e => h ⟨k, hk, e⟩
  have crossings := crosses_if_no_zero n hz
  exact?
end OMA.S_oeis_a074636
