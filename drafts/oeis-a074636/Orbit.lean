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
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm]
    rw [step, ih (by omega)]
    have hd : (0 : Int) < (m+1 : Nat)- (j : Int) := by omega
    rw [Int.fdiv_eq_ediv_of_nonneg (a := (m : Int)+1+j) (b := ((m+1 : Nat) : Int)-j) (by omega)]
    have hq : ((m : Int)+1+j) / (((m+1 : Nat) : Int)-j) = 1 := by
      apply (Int.ediv_eq_iff_of_pos hd).mpr
      simp only [Int.one_mul]; omega
    omega
#print axioms descent
-- Remaining goal: prove an orbit hits zero after the initial descent.
theorem main : ∀ n : Nat, 1 ≤ n → ∃ k : Nat, 1 ≤ k ∧ b n k = 0 := by
  intro n hn
  exact?
end OMA.S_oeis_a074636
