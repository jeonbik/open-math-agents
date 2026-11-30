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

/-- Indices at which the current nonzero value steps exactly to zero. -/
def capture (k : Nat) (x : Int) : Prop :=
  (0 < x ∧ x*x ≤ k ∧ (k : Int) < x*x+x) ∨
  (x < 0 ∧ x*x+x < k ∧ (k : Int) ≤ x*x)

theorem capture_iff (n k : Nat) (hk : 0 < k) (hne : b n k ≠ 0) :
    b n (k+1) = 0 ↔ capture k (b n k) := by
  rw [step_eq n k hk]
  generalize hx : b n k = x at *
  have hsub : x - (k : Int).fdiv x = 0 ↔ (k : Int).fdiv x = x := by omega
  rw [hsub]
  unfold capture
  by_cases hp : 0 < x
  · rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.ediv_eq_iff_of_pos hp]
    omega
  · have hneg : 0 < -x := by omega
    rw [← Int.neg_fdiv_neg (k : Int) x, Int.fdiv_eq_ediv_of_nonneg _ (by omega),
      Int.ediv_eq_iff_of_pos hneg, Int.mul_neg]
    omega

theorem reaches_iff_capture (n : Nat) (hn : 0 < n) :
    (∃ k : Nat, 1 ≤ k ∧ b n k = 0) ↔
    ∃ k : Nat, 1 ≤ k ∧ capture k (b n k) := by
  constructor
  · rintro ⟨j, hj, he⟩
    suffices aux : ∀ t, ∀ v ≤ t, 1 ≤ v → b n v = 0 →
        ∃ k : Nat, 1 ≤ k ∧ capture k (b n k) from aux j j (by omega) hj he
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro v hv hv1 hv0
      by_cases hvt : v ≤ t
      · exact ih v hvt hv1 hv0
      · have ev : v = t+1 := by omega
        subst v
        by_cases ht : t = 0
        · subst t; change (n : Int) = 0 at hv0; omega
        · by_cases hzero : b n t = 0
          · exact ih t (by omega) (by omega) hzero
          · exact ⟨t, by omega, (capture_iff n t (by omega) hzero).mp hv0⟩
  · rintro ⟨k,hk,hcap⟩
    have hnz : b n k ≠ 0 := by unfold capture at hcap; omega
    exact ⟨k+1,by omega,(capture_iff n k hk hnz).mpr hcap⟩

#print axioms reaches_iff_capture

private theorem abs_remainder_lt (a x : Int) (hx : x ≠ 0) :
    (a.fmod x).natAbs < x.natAbs := by
  by_cases hp : 0 < x
  · have := Int.fmod_nonneg_of_pos a hp
    have := Int.fmod_lt_of_pos a hp
    omega
  · have hm : 0 < -x := by omega
    have lo := Int.fmod_nonneg_of_pos (-a) hm
    have hi := Int.fmod_lt_of_pos (-a) hm
    rw [Int.neg_fmod_neg] at lo hi
    omega

/-- A late pair of small values forces the first value to be zero. -/
theorem zero_of_small_pair (n k M : Nat) (hk : 0 < k)
    (hlarge : (M+M)*M+M ≤ k) (h₀ : (b n k).natAbs ≤ M)
    (h₁ : (b n (k+1)).natAbs ≤ M) : b n k = 0 := by
  apply Classical.byContradiction
  intro hx
  let x := b n k
  let q := (k : Int).fdiv x
  have hstep : b n (k+1) = x - q := step_eq n k hk
  have he : q = x - b n (k+1) := by omega
  have hq : q.natAbs ≤ M+M := by
    rw [he]
    exact Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add h₀ h₁)
  have hm := Nat.mul_le_mul hq h₀
  have hr := abs_remainder_lt (k : Int) x hx
  have hu := Int.natAbs_add_le (q*x) ((k : Int).fmod x)
  rw [Int.fdiv_mul_add_fmod, Int.natAbs_mul] at hu
  change k ≤ q.natAbs * x.natAbs + _ at hu
  change q.natAbs * x.natAbs ≤ _ at hm
  change x.natAbs ≤ M at h₀
  omega

theorem zero_persists (n k : Nat) (hk : 0 < k) (hz : b n k = 0) (t : Nat) :
    b n (k+t) = 0 := by
  induction t with
  | zero => simpa using hz
  | succ t ih => rw [← Nat.add_assoc, step_eq _ _ (by omega), ih]; simp

theorem reaches_iff_small_pair (n : Nat) :
    (∃ k : Nat, 1 ≤ k ∧ b n k = 0) ↔
    ∃ M k : Nat, 1 ≤ k ∧ (M+M)*M+M ≤ k ∧
      (b n k).natAbs ≤ M ∧ (b n (k+1)).natAbs ≤ M := by
  constructor
  · rintro ⟨k,hk,hz⟩
    refine ⟨0,k,hk,by simp,by simp [hz],?_⟩
    simp [zero_persists n k hk hz 1]
  · rintro ⟨M,k,hk,hi,h₀,h₁⟩
    exact ⟨k,hk,zero_of_small_pair n k M hk hi h₀ h₁⟩

#print axioms reaches_iff_small_pair

-- Remaining goal: find a pair below the displayed bound on every orbit.
theorem main : ∀ n : Nat, 1 ≤ n → ∃ k : Nat, 1 ≤ k ∧ b n k = 0 := by
  intro n hn
  apply (reaches_iff_small_pair n).mpr
  exact?
end OMA.S_oeis_a074636
