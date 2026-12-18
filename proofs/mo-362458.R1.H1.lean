import OMAReductions.R_mo_362458_R1

open Filter BigOperators

open OMA.S_mo_362458 (HashTable Finishes AlignedFinish eventProbability periodMixture)

-- MO 362458, reduction R1.H1: exact fixed-period conditional probability
-- for a constant word of prime length.
-- Original proof: count accepting phases; the walk reads min n (accepting
-- steps), finishes iff some phase accepts, and is aligned iff phase 0 is
-- the unique accepting phase. Counting hash tables gives the ratio.
-- Credit: @jeonbik

private def mo362458acc (r : ℕ) (hr : 0 < r) (b : Bool)
    (hash : HashTable r) (u : ℕ) : ℕ :=
  if hash ⟨(u + 1) % r, Nat.mod_lt _ hr⟩ b then 1 else 0

private def mo362458cnt (r : ℕ) (hr : 0 < r) (b : Bool)
    (hash : HashTable r) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, mo362458acc r hr b hash u

private lemma mo362458acc_le_one (r : ℕ) (hr : 0 < r) (b : Bool)
    (hash : HashTable r) (u : ℕ) : mo362458acc r hr b hash u ≤ 1 := by
  unfold mo362458acc
  split <;> simp

private lemma mo362458numRead_eq (n r : ℕ) (hr : 0 < r) (b : Bool)
    (hash : HashTable r) (t : ℕ) :
    OMA.S_mo_362458.numRead ((fun _ => b) : Fin n → Bool) hr hash t =
      min n (mo362458cnt r hr b hash t) := by
  induction t with
  | zero => simp [mo362458cnt, OMA.S_mo_362458.numRead]
  | succ t ih =>
    have hstep : OMA.S_mo_362458.numRead ((fun _ => b) : Fin n → Bool) hr hash (t + 1) =
        if OMA.S_mo_362458.numRead ((fun _ => b) : Fin n → Bool) hr hash t < n then
          OMA.S_mo_362458.numRead ((fun _ => b) : Fin n → Bool) hr hash t +
            mo362458acc r hr b hash t
        else OMA.S_mo_362458.numRead ((fun _ => b) : Fin n → Bool) hr hash t := by
      by_cases hlt : OMA.S_mo_362458.numRead ((fun _ => b) : Fin n → Bool) hr hash t < n <;>
        by_cases hacc : hash ⟨(t + 1) % r, Nat.mod_lt _ hr⟩ b = true <;>
        simp [OMA.S_mo_362458.numRead, hlt, hacc, mo362458acc]
    rw [hstep, ih]
    have hcnt : mo362458cnt r hr b hash (t + 1) =
        mo362458cnt r hr b hash t + mo362458acc r hr b hash t :=
      Finset.sum_range_succ _ _
    rw [hcnt]
    have hle := mo362458acc_le_one r hr b hash t
    by_cases hlt : min n (mo362458cnt r hr b hash t) < n <;> simp [hlt] <;> omega

private lemma mo362458cnt_cycles (r : ℕ) (hr : 0 < r) (b : Bool)
    (hash : HashTable r) (m : ℕ) :
    mo362458cnt r hr b hash (m * r) = m * mo362458cnt r hr b hash r := by
  induction m with
  | zero => simp [mo362458cnt]
  | succ m ih =>
    have hper : ∀ u : ℕ, mo362458acc r hr b hash (m * r + u) =
        mo362458acc r hr b hash u := by
      intro u
      unfold mo362458acc
      have hphase : (⟨(m * r + u + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) =
          ⟨(u + 1) % r, Nat.mod_lt _ hr⟩ := by
        apply Fin.ext
        show (m * r + u + 1) % r = (u + 1) % r
        have he : m * r + u + 1 = (u + 1) + r * m := by ring
        rw [he, Nat.add_mul_mod_self_left]
      rw [hphase]
    have hsum : mo362458cnt r hr b hash ((m + 1) * r) =
        mo362458cnt r hr b hash (m * r) + mo362458cnt r hr b hash r := by
      have he : (m + 1) * r = m * r + r := by ring
      rw [he]
      show (∑ u ∈ Finset.range (m * r + r), mo362458acc r hr b hash u) = _
      rw [Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl fun u _ => hper u
    rw [hsum, ih]
    ring

private lemma mo362458cnt_pos (r : ℕ) (hr : 0 < r) (b : Bool)
    (hash : HashTable r) (i : Fin r) (hi : hash i b = true) :
    0 < mo362458cnt r hr b hash r := by
  by_cases hi0 : i.val = 0
  · have hacc : mo362458acc r hr b hash (r - 1) = 1 := by
      unfold mo362458acc
      have hphase : (⟨(r - 1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = i := by
        apply Fin.ext
        show (r - 1 + 1) % r = i.val
        rw [Nat.sub_add_cancel hr, Nat.mod_self, hi0]
      rw [hphase, hi]
      simp
    have hle : mo362458acc r hr b hash (r - 1) ≤ mo362458cnt r hr b hash r :=
      Finset.single_le_sum (fun u _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.sub_lt hr (by norm_num)))
    omega
  · have hacc : mo362458acc r hr b hash (i.val - 1) = 1 := by
      unfold mo362458acc
      have hphase : (⟨(i.val - 1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = i := by
        apply Fin.ext
        show (i.val - 1 + 1) % r = i.val
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), Nat.mod_eq_of_lt i.isLt]
      rw [hphase, hi]
      simp
    have hle : mo362458acc r hr b hash (i.val - 1) ≤ mo362458cnt r hr b hash r :=
      Finset.single_le_sum (fun u _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by have hlt := i.isLt; omega))
    omega

theorem OMA.solution : OMA.R_mo_362458_R1.H1 := by
  classical
  intro n r hr b hn hrn
  dsimp only
  have hn0 : 0 < n := hn.pos
  have hfin : ∀ hash : HashTable r,
      Finishes ((fun _ => b) : Fin n → Bool) hr hash ↔ (fun i => hash i b) ≠ fun _ => false := by
    intro hash
    constructor
    · intro hfin ha0
      obtain ⟨t, ht⟩ := hfin
      rw [mo362458numRead_eq] at ht
      have hcnt : mo362458cnt r hr b hash t = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        unfold mo362458acc
        have h := congrFun ha0 ⟨(u + 1) % r, Nat.mod_lt _ hr⟩
        rw [h]
        simp
      simp [hcnt] at ht
      omega
    · intro hne
      obtain ⟨i, hi⟩ : ∃ i : Fin r, hash i b = true := by
        by_contra hcon
        push_neg at hcon
        apply hne
        funext i
        have h := hcon i
        cases hbi : hash i b <;> simp_all
      have hk : 0 < mo362458cnt r hr b hash r := mo362458cnt_pos r hr b hash i hi
      refine ⟨n * r, ?_⟩
      rw [mo362458numRead_eq, mo362458cnt_cycles]
      have hle : n ≤ n * mo362458cnt r hr b hash r := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * mo362458cnt r hr b hash r := Nat.mul_le_mul_left n hk
      exact min_eq_left hle
  have halign : ∀ hash : HashTable r,
      AlignedFinish ((fun _ => b) : Fin n → Bool) hr hash ↔
        (fun i => hash i b) = fun i => decide (i = (⟨0, hr⟩ : Fin r)) := by
    intro hash
    constructor
    · rintro ⟨t, htlt, hteq, hdvd⟩
      obtain ⟨m, hm⟩ := hdvd
      have hT : t + 1 = m * r := by rw [hm]; ring
      have hcntT : mo362458cnt r hr b hash (t + 1) = n := by
        have h1 : n ≤ mo362458cnt r hr b hash (t + 1) := by
          rw [mo362458numRead_eq] at hteq
          omega
        have h2 : mo362458cnt r hr b hash t < n := by
          rw [mo362458numRead_eq] at htlt
          omega
        have h3 : mo362458cnt r hr b hash (t + 1) =
            mo362458cnt r hr b hash t + mo362458acc r hr b hash t :=
          Finset.sum_range_succ _ _
        have h4 := mo362458acc_le_one r hr b hash t
        omega
      have hk_eq : m * mo362458cnt r hr b hash r = n := by
        rw [← mo362458cnt_cycles, ← hT]
        exact hcntT
      have hk_le : mo362458cnt r hr b hash r ≤ r := by
        calc mo362458cnt r hr b hash r
            ≤ ∑ _u ∈ Finset.range r, 1 :=
              Finset.sum_le_sum fun u _ => mo362458acc_le_one r hr b hash u
          _ = r := by simp
      have hk_pos : 0 < mo362458cnt r hr b hash r := by
        by_contra hcon
        push_neg at hcon
        have h0 : mo362458cnt r hr b hash r = 0 := Nat.eq_zero_of_le_zero hcon
        simp [h0] at hk_eq
        omega
      have hk_one : mo362458cnt r hr b hash r = 1 := by
        have hdvd2 : mo362458cnt r hr b hash r ∣ n := ⟨m, by rw [mul_comm]; exact hk_eq.symm⟩
        rcases (Nat.Prime.eq_one_or_self_of_dvd hn _ hdvd2) with h | h
        · exact h
        · omega
      have hzero : hash ⟨0, hr⟩ b = true := by
        by_contra hcon
        have hacc : mo362458acc r hr b hash t = 0 := by
          unfold mo362458acc
          have hphase : (⟨(t + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0, hr⟩ := by
            apply Fin.ext
            show (t + 1) % r = 0
            rw [hT]
            exact Nat.mul_mod_left m r
          rw [hphase]
          cases hbi : hash ⟨0, hr⟩ b <;> simp_all
        have h2 : mo362458cnt r hr b hash t < n := by
          rw [mo362458numRead_eq] at htlt
          omega
        have h3 : mo362458cnt r hr b hash (t + 1) =
            mo362458cnt r hr b hash t + mo362458acc r hr b hash t :=
          Finset.sum_range_succ _ _
        omega
      funext i
      by_cases hi0 : i = ⟨0, hr⟩
      · rw [hi0, hzero]
        simp
      · have hi_pos : 0 < i.val := by
          by_contra hcon
          push_neg at hcon
          have h0 : i.val = 0 := Nat.eq_zero_of_le_zero hcon
          exact hi0 (Fin.ext h0)
        have hfalse : hash i b = false := by
          by_contra hcon
          have hi_true : hash i b = true := by
            cases hbi : hash i b <;> simp_all
          have hacc1 : mo362458acc r hr b hash (r - 1) = 1 := by
            unfold mo362458acc
            have hphase : (⟨(r - 1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0, hr⟩ := by
              apply Fin.ext
              show (r - 1 + 1) % r = 0
              rw [Nat.sub_add_cancel hr, Nat.mod_self]
            rw [hphase, hzero]
            simp
          have hacc2 : mo362458acc r hr b hash (i.val - 1) = 1 := by
            unfold mo362458acc
            have hphase : (⟨(i.val - 1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = i := by
              apply Fin.ext
              show (i.val - 1 + 1) % r = i.val
              rw [Nat.sub_add_cancel hi_pos, Nat.mod_eq_of_lt i.isLt]
            rw [hphase, hi_true]
            simp
          have hne2 : r - 1 ≠ i.val - 1 := by
            have : i.val ≤ r - 1 := Nat.le_pred_of_lt i.isLt
            omega
          have hle : mo362458acc r hr b hash (r - 1) +
                mo362458acc r hr b hash (i.val - 1) ≤
              mo362458cnt r hr b hash r := by
            have hsub : ({r - 1, i.val - 1} : Finset ℕ) ⊆ Finset.range r := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_range.mpr (Nat.sub_lt hr (by norm_num))
              · exact Finset.mem_range.mpr
                  (by have hlt := i.isLt; omega)
            calc mo362458acc r hr b hash (r - 1) +
                    mo362458acc r hr b hash (i.val - 1)
                = ∑ u ∈ ({r - 1, i.val - 1} : Finset ℕ), mo362458acc r hr b hash u := by
                  rw [Finset.sum_pair hne2]
              _ ≤ mo362458cnt r hr b hash r :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub
                    (fun u _ _ => Nat.zero_le _)
          omega
        rw [hfalse]
        simp [hi0]
    · intro ha
      have hk_one : mo362458cnt r hr b hash r = 1 := by
        show (∑ u ∈ Finset.range r, mo362458acc r hr b hash u) = 1
        rw [Finset.sum_eq_single (r - 1)]
        · unfold mo362458acc
          have hphase : (⟨(r - 1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0, hr⟩ := by
            apply Fin.ext
            show (r - 1 + 1) % r = 0
            rw [Nat.sub_add_cancel hr, Nat.mod_self]
          have h := congrFun ha ⟨0, hr⟩
          simp only [] at h
          rw [hphase, h]
          simp
        · intro u hu hne
          rw [Finset.mem_range] at hu
          unfold mo362458acc
          have hphase_ne : (⟨(u + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) ≠ ⟨0, hr⟩ := by
            intro heq
            apply hne
            have hmod : (u + 1) % r = 0 := congrArg Fin.val heq
            have hle : u + 1 ≤ r := hu
            have hpos : 0 < u + 1 := Nat.succ_pos u
            have : u + 1 = r := by
              by_contra hlt
              have : u + 1 < r := lt_of_le_of_ne hle hlt
              rw [Nat.mod_eq_of_lt this] at hmod
              omega
            omega
          have h := congrFun ha ⟨(u + 1) % r, Nat.mod_lt _ hr⟩
          rw [h]
          simp [hphase_ne]
        · intro hnot
          rw [Finset.mem_range] at hnot
          exact absurd (Nat.sub_lt hr (by norm_num)) hnot
      refine ⟨n * r - 1, ?_, ?_, ?_⟩
      · have hcnt : mo362458cnt r hr b hash (n * r - 1) = n - 1 := by
          have hsucc : mo362458cnt r hr b hash (n * r) =
              mo362458cnt r hr b hash (n * r - 1) +
                mo362458acc r hr b hash (n * r - 1) := by
            have he : n * r = (n * r - 1) + 1 := by
              have : 0 < n * r := Nat.mul_pos hn0 hr
              omega
            conv_lhs => rw [he]
            exact Finset.sum_range_succ _ _
          have hacc : mo362458acc r hr b hash (n * r - 1) = 1 := by
            unfold mo362458acc
            have hphase : (⟨(n * r - 1 + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) =
                ⟨0, hr⟩ := by
              apply Fin.ext
              show (n * r - 1 + 1) % r = 0
              have he : n * r - 1 + 1 = n * r := by
                have : 0 < n * r := Nat.mul_pos hn0 hr
                omega
              rw [he]
              exact Nat.mul_mod_left n r
            have h := congrFun ha ⟨0, hr⟩
            simp only [] at h
            rw [hphase, h]
            simp
          rw [mo362458cnt_cycles, hk_one, Nat.mul_one, hacc] at hsucc
          omega
        rw [mo362458numRead_eq, hcnt]
        omega
      · have he : n * r - 1 + 1 = n * r := by
          have : 0 < n * r := Nat.mul_pos hn0 hr
          omega
        rw [he, mo362458numRead_eq, mo362458cnt_cycles, hk_one, Nat.mul_one]
        exact min_eq_left le_rfl
      · have he : n * r - 1 + 1 = n * r := by
          have : 0 < n * r := Nat.mul_pos hn0 hr
          omega
        rw [he]
        exact dvd_mul_left r n
  have hcard_fin : (Finset.univ.filter (Finishes ((fun _ => b) : Fin n → Bool) hr)).card =
      (2 ^ r - 1) * 2 ^ r := by
    rw [← Fintype.card_subtype]
    have hequiv : {h : HashTable r // Finishes ((fun _ => b) : Fin n → Bool) hr h} ≃
        {a : Fin r → Bool // a ≠ fun _ => false} × (Fin r → Bool) :=
      { toFun := fun h => (⟨fun i => h.1 i b, (hfin h.1).mp h.2⟩, fun i => h.1 i (!b))
        invFun := fun p => ⟨fun i x => if x = b then p.1.1 i else p.2 i,
          (hfin _).mpr (by simpa using p.1.2)⟩
        left_inv := fun h => by
          apply Subtype.ext
          funext i x
          by_cases hxb : x = b
          · show (if x = b then h.1 i b else h.1 i (!b)) = h.1 i x
            rw [if_pos hxb, hxb]
          · have hx2 : x = !b := Bool.eq_not_iff.mpr hxb
            show (if x = b then h.1 i b else h.1 i (!b)) = h.1 i x
            rw [if_neg hxb, hx2]
        right_inv := fun p => by
          apply Prod.ext
          · apply Subtype.ext
            funext i
            simp
          · funext i
            show (if (!b) = b then p.1.1 i else p.2 i) = p.2 i
            rw [if_neg (Bool.not_ne_self b)] }
    rw [Fintype.card_congr hequiv, Fintype.card_prod]
    congr 1
    · have h := Fintype.card_subtype_compl (fun a : Fin r → Bool => a = fun _ => false)
      rw [h]
      simp
    · simp
  have hcard_al : (Finset.univ.filter (AlignedFinish ((fun _ => b) : Fin n → Bool) hr)).card =
      2 ^ r := by
    rw [← Fintype.card_subtype]
    have hequiv : {h : HashTable r // AlignedFinish ((fun _ => b) : Fin n → Bool) hr h} ≃
        (Fin r → Bool) :=
      { toFun := fun h => fun i => h.1 i (!b)
        invFun := fun c => ⟨fun i x => if x = b then decide (i = (⟨0, hr⟩ : Fin r)) else c i,
          (halign _).mpr (by funext i; simp)⟩
        left_inv := fun h => by
          apply Subtype.ext
          funext i x
          have ha := congrFun ((halign h.1).mp h.2) i
          by_cases hxb : x = b
          · show (if x = b then decide (i = (⟨0, hr⟩ : Fin r)) else h.1 i (!b)) =
              h.1 i x
            rw [if_pos hxb, hxb, ha]
          · have hx2 : x = !b := Bool.eq_not_iff.mpr hxb
            show (if x = b then decide (i = (⟨0, hr⟩ : Fin r)) else h.1 i (!b)) =
              h.1 i x
            rw [if_neg hxb, hx2]
        right_inv := fun c => by
          funext i
          show (if (!b) = b then decide (i = (⟨0, hr⟩ : Fin r)) else c i) = c i
          rw [if_neg (Bool.not_ne_self b)] }
    rw [Fintype.card_congr hequiv]
    simp
  have htotal : Fintype.card (HashTable r) = (2 ^ r) ^ 2 := by
    simp only [HashTable, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [show (2 ^ 2) ^ r = (2 ^ r) ^ 2 from by rw [← pow_mul, ← pow_mul, mul_comm]]
  have hp_eq : eventProbability (Finishes ((fun _ => b) : Fin n → Bool) hr) =
      (((2 ^ r - 1) * 2 ^ r : ℕ) : ℝ) / ((2 ^ r) ^ 2 : ℕ) := by
    unfold eventProbability
    rw [hcard_fin, htotal]
  have hq_eq : eventProbability (AlignedFinish ((fun _ => b) : Fin n → Bool) hr) =
      ((2 ^ r : ℕ) : ℝ) / ((2 ^ r) ^ 2 : ℕ) := by
    unfold eventProbability
    rw [hcard_al, htotal]
  rw [hp_eq, hq_eq]
  have hX : (1 : ℝ) < 2 ^ r := one_lt_pow₀ (by norm_num) hr.ne'
  have hX0 : (0 : ℝ) < 2 ^ r := by linarith
  constructor
  · apply div_pos
    · have : (1 : ℝ) ≤ 2 ^ r := hX.le
      have hcast : (((2 ^ r - 1) * 2 ^ r : ℕ) : ℝ) =
          ((2 : ℝ) ^ r - 1) * (2 : ℝ) ^ r := by
        push_cast
        rw [Nat.cast_sub (by
          have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
          exact this)]
        push_cast
        ring
      rw [hcast]
      exact mul_pos (by linarith) hX0
    · exact_mod_cast pow_pos (pow_pos (by norm_num : 0 < 2) r) 2
  · have hcast1 : (((2 ^ r - 1) * 2 ^ r : ℕ) : ℝ) =
        ((2 : ℝ) ^ r - 1) * (2 : ℝ) ^ r := by
      push_cast
      rw [Nat.cast_sub (Nat.one_le_pow r 2 (by norm_num))]
      push_cast
      ring
    have hcast2 : (((2 ^ r) ^ 2 : ℕ) : ℝ) = ((2 : ℝ) ^ r) ^ 2 := by push_cast; ring
    have hcast3 : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; ring
    rw [hcast1, hcast2, hcast3]
    field_simp <;> ring
