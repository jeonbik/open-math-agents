import OMAReductions.R_mse_4769164_R1

open OMA.S_mse_4769164

-- mse-4769164, reduction R1.H1: centrally symmetric unit circle is not a triangle.
-- Verbatim in-file proof from the reduction.
-- Credit: @jeonbik

-- Each oriented edge determines a half-plane containing the whole boundary.
private lemma half_plane (a b c p : ℝ × ℝ)
    (hp : p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :
    0 ≤ ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) *
      ((b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)) := by
  let f : ℝ × ℝ → ℝ := fun z => (b.1-a.1)*(z.2-a.2)-(b.2-a.2)*(z.1-a.1)
  have aux (u v : ℝ × ℝ) (hu : 0 ≤ f c * f u) (hv : 0 ≤ f c * f v)
      (h : p ∈ segment ℝ u v) : 0 ≤ f c * f p := by
    obtain ⟨s,t,hs,ht,hst,rfl⟩ := h
    have he : f (s • u + t • v) = s * f u + t * f v := by
      rw [show s = 1 - t by linarith]
      simp [f]
      ring
    rw [he, mul_add, mul_left_comm (f c) s, mul_left_comm (f c) t]
    exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)
  have ha : 0 ≤ f c * f a := by simp [f]
  have hb : 0 ≤ f c * f b := by rw [show f b = 0 by unfold f; ring, mul_zero]
  have hc := mul_self_nonneg (f c)
  rcases hp with (h | h) | h
  · exact aux a b ha hb h
  · exact aux b c hb hc h
  · exact aux c a hc ha h

-- Reflecting each vertex forces each of the three barycentric coordinates
-- of the center to be at least 1/2, although they sum to 1.
theorem OMA.solution : OMA.R_mse_4769164_R1.H1 := by
  intro d _ x hs ht
  obtain ⟨a,b,c,hn,he⟩ := ht
  have hr (p : ℝ × ℝ) (hp : p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :
      x + x - p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
    rw [← he] at hp ⊢
    exact hs p hp
  have ha := hr a (Or.inl (Or.inl (left_mem_segment ℝ a b)))
  have hb := hr b (Or.inl (Or.inr (left_mem_segment ℝ b c)))
  have hc := hr c (Or.inr (left_mem_segment ℝ c a))
  have h₁ := half_plane a b c _ hc
  have h₂ := half_plane b c a (x + x - a) (by
    rw [Set.union_comm _ (segment ℝ a b), ← Set.union_assoc]
    exact ha)
  have h₃ := half_plane c a b (x + x - b) (by
    rw [Set.union_assoc, Set.union_comm (segment ℝ c a)]
    exact hb)
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h₁ h₂ h₃
  have hpos := sq_pos_of_ne_zero hn
  linarith only [hpos, h₁, h₂, h₃]
