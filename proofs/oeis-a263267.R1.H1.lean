import OMAReductions.R_oeis_a263267_R1

-- OEIS A263267, reduction R1.H1: if (r + 1) ^ 2 ≤ m then r ^ 2 ≤ A049820 m,
-- where A049820 m = m - d(m). Equivalently d(m) ≤ m - r ^ 2. Split the
-- divisors of m at a threshold t: at most t of them are ≤ t, and the rest
-- inject via d ↦ m / d into [1, u] whenever m < (t + 1) * (u + 1), so
-- d(m) ≤ t + u. For m < (r + 2) ^ 2 take t = u = r + 1 (and u = r in the
-- tight case m = (r + 1) ^ 2); for larger m take t = u = sqrt m ≥ r + 2.
-- Credit: @jeonbik

open OMA.S_oeis_a263267

private theorem card_divisors_le_of_lt_mul {m t u : ℕ} (hm : 0 < m)
    (h : m < (t + 1) * (u + 1)) : (Nat.divisors m).card ≤ t + u := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Nat.divisors m) (fun d => d ≤ t)
  have hA : ((Nat.divisors m).filter (fun d => d ≤ t)).card ≤ t := by
    calc ((Nat.divisors m).filter (fun d => d ≤ t)).card
        ≤ (Finset.Icc 1 t).card := Finset.card_le_card (by
            intro d hd
            simp only [Finset.mem_filter] at hd
            exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩)
      _ = t := by simp [Nat.card_Icc]
  have hB : ((Nat.divisors m).filter (fun a => ¬ a ≤ t)).card ≤ u := by
    calc ((Nat.divisors m).filter (fun a => ¬ a ≤ t)).card
        ≤ (Finset.Icc 1 u).card := by
            apply Finset.card_le_card_of_injOn (fun d => m / d)
            · intro d hd
              simp only [Finset.mem_coe, Finset.mem_filter] at hd
              obtain ⟨hdD, hdt⟩ := hd
              have hdvd : d ∣ m := (Nat.mem_divisors.mp hdD).1
              have hdpos : 0 < d := Nat.pos_of_mem_divisors hdD
              have hdle : d ≤ m := Nat.le_of_dvd hm hdvd
              simp only [Finset.mem_coe, Finset.mem_Icc]
              refine ⟨Nat.div_pos hdle hdpos, ?_⟩
              by_contra hgt
              push_neg at hgt
              have hgt' : u + 1 ≤ m / d := hgt
              rw [Nat.le_div_iff_mul_le hdpos] at hgt'
              have h2 : (t + 1) * (u + 1) ≤ (u + 1) * d := by
                rw [Nat.mul_comm (t + 1) (u + 1)]
                exact Nat.mul_le_mul_left _ (by omega)
              omega
            · intro d₁ hd₁ d₂ hd₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
              have hdvd₁ : d₁ ∣ m := (Nat.mem_divisors.mp hd₁.1).1
              have hdvd₂ : d₂ ∣ m := (Nat.mem_divisors.mp hd₂.1).1
              have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hdvd₁
              have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hdvd₂
              have hpos : 0 < m / d₁ :=
                Nat.div_pos (Nat.le_of_dvd hm hdvd₁)
                  (Nat.pos_of_mem_divisors hd₁.1)
              have heq' : m / d₁ = m / d₂ := heq
              rw [heq'] at h1 hpos
              exact Nat.mul_right_cancel hpos (h1.trans h2.symm)
      _ = u := by simp [Nat.card_Icc]
  omega

theorem OMA.solution : OMA.R_oeis_a263267_R1.H1 := by
  intro r m hm
  have hmpos : 0 < m := by
    have h1 : 0 < (r + 1) ^ 2 := by positivity
    omega
  have hcard : (Nat.divisors m).card + r ^ 2 ≤ m := by
    by_cases hsmall : m < (r + 2) ^ 2
    · by_cases heq : m = (r + 1) ^ 2
      · have h := card_divisors_le_of_lt_mul hmpos (t := r + 1) (u := r) (by
          rw [heq]; nlinarith [sq_nonneg r])
        nlinarith [h, heq]
      · have h := card_divisors_le_of_lt_mul hmpos (t := r + 1) (u := r + 1) (by
          nlinarith [hsmall])
        have e1 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
        omega
    · push_neg at hsmall
      have hsge : r + 2 ≤ Nat.sqrt m := Nat.le_sqrt'.mpr hsmall
      have h := card_divisors_le_of_lt_mul hmpos
        (t := Nat.sqrt m) (u := Nat.sqrt m) (by
          have hlt := Nat.lt_succ_sqrt' m
          rw [Nat.succ_eq_add_one] at hlt
          nlinarith [hlt])
      have hsq : (Nat.sqrt m) ^ 2 ≤ m := Nat.sqrt_le' m
      have p1 : r * r ≤ r * Nat.sqrt m :=
        Nat.mul_le_mul_left r (by omega)
      have p2 : (r + 2) * Nat.sqrt m ≤ Nat.sqrt m * Nat.sqrt m :=
        Nat.mul_le_mul_right _ hsge
      nlinarith [h, hsq, p1, p2]
  unfold A049820
  omega
