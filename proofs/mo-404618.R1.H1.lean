import OMAReductions.R_mo_404618_R1

-- MO 404618, reduction R1.H1: horizontally adjacent ants have least
-- positive return time 28, by translation invariance and a finite check
-- of the two normalized configurations.
-- Credit: @jeonbik

open OMA.S_mo_404618

private def emb404618 (c : Cell) : Cell ↪ Cell :=
  ⟨(· + c), by
    intro a b h
    simpa using congrArg (· - c) h⟩

private def shiftAnt404618 (c : Cell) (a : Ant) : Ant :=
  ⟨a.position + c, a.direction⟩

private def shiftConfig404618 (c : Cell) (s : Configuration) : Configuration :=
  ⟨s.black.map (emb404618 c), shiftAnt404618 c s.first, shiftAnt404618 c s.second⟩

private theorem toggle_map404618 (c : Cell) (black : Finset Cell) (p : Cell) :
    (toggle black p).map (emb404618 c) = toggle (black.map (emb404618 c)) (p + c) := by
  have hmem : (p + c ∈ black.map (emb404618 c)) ↔ p ∈ black :=
    Finset.mem_map' (emb404618 c) (a := p) (s := black)
  have hemb : emb404618 c p = p + c := rfl
  unfold toggle
  by_cases hp : p ∈ black
  · simp [hp, hmem, Finset.map_erase, hemb]
  · simp [hp, hmem, Finset.map_insert, hemb]

private theorem moveAnt_shift404618 (c : Cell) (black : Finset Cell) (a : Ant) :
    moveAnt (black.map (emb404618 c)) (shiftAnt404618 c a) =
      shiftAnt404618 c (moveAnt black a) := by
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  obtain ⟨cx, cy⟩ := c
  unfold moveAnt shiftAnt404618
  have hmem : ((x + cx, y + cy) ∈ black.map (emb404618 (cx, cy))) ↔
      (x, y) ∈ black :=
    Finset.mem_map' (emb404618 (cx, cy)) (a := (x, y)) (s := black)
  simp only [Prod.mk_add_mk, hmem]
  split_ifs <;> simp [Prod.ext_iff] <;> omega

private theorem step_shift404618 (c : Cell) (s : Configuration) :
    shiftConfig404618 c (step s) = step (shiftConfig404618 c s) := by
  show (⟨(toggle (toggle s.black s.first.position) s.second.position).map
        (emb404618 c),
      shiftAnt404618 c (moveAnt s.black s.first),
      shiftAnt404618 c (moveAnt s.black s.second)⟩ : Configuration) =
    ⟨toggle (toggle (s.black.map (emb404618 c)) (s.first.position + c))
        (s.second.position + c),
      moveAnt (s.black.map (emb404618 c)) (shiftAnt404618 c s.first),
      moveAnt (s.black.map (emb404618 c)) (shiftAnt404618 c s.second)⟩
  rw [toggle_map404618, toggle_map404618, moveAnt_shift404618,
    moveAnt_shift404618]

private theorem iterate_shift404618 (c : Cell) (t : ℕ) (s : Configuration) :
    shiftConfig404618 c ((step^[t]) s) = (step^[t]) (shiftConfig404618 c s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        step_shift404618]

private theorem initial_shift404618 (c p q : Cell) :
    shiftConfig404618 c (initial p q) = initial (p + c) (q + c) := by
  simp [initial, shiftConfig404618, shiftAnt404618]

private theorem returns_shift404618 (c p q : Cell) (t : ℕ) :
    Returns p q t → Returns (p + c) (q + c) t := by
  intro h
  obtain ⟨hb, hants⟩ := h
  constructor
  · show ((step^[t]) (initial (p + c) (q + c))).black = (initial (p + c) (q + c)).black
    rw [← initial_shift404618, ← iterate_shift404618]
    simp [shiftConfig404618, hb]
  · show ((step^[t]) (initial (p + c) (q + c))).first = (initial (p + c) (q + c)).first ∧
        ((step^[t]) (initial (p + c) (q + c))).second = (initial (p + c) (q + c)).second ∨
      ((step^[t]) (initial (p + c) (q + c))).first = (initial (p + c) (q + c)).second ∧
        ((step^[t]) (initial (p + c) (q + c))).second = (initial (p + c) (q + c)).first
    rw [← initial_shift404618, ← iterate_shift404618]
    simp only [shiftConfig404618]
    rcases hants with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp [h1, h2]
    · right
      simp [h1, h2]

private instance (p q : Cell) (t : ℕ) : Decidable (Returns p q t) := by
  unfold Returns
  dsimp only
  infer_instance

theorem OMA.solution : OMA.R_mo_404618_R1.H1 := by
  intro p q hdx hy
  have hcase : q = p + (1, 0) ∨ q = p + (-1, 0) := by
    have h1 : p.1 - q.1 = 1 ∨ p.1 - q.1 = -1 := by omega
    rcases h1 with h1 | h1
    · right
      ext <;> simp <;> omega
    · left
      ext <;> simp <;> omega
  have hret1 : Returns (0, 0) (1, 0) 28 := by decide +kernel
  have hret2 : Returns (0, 0) (-1, 0) 28 := by decide +kernel
  have hno1 : ∀ t ∈ Finset.range 28, 0 < t → ¬ Returns (0, 0) (1, 0) t := by decide +kernel
  have hno2 : ∀ t ∈ Finset.range 28, 0 < t → ¬ Returns (0, 0) (-1, 0) t := by decide +kernel
  constructor
  · refine ⟨by norm_num, ?_⟩
    rcases hcase with rfl | rfl
    · have h := returns_shift404618 p (0, 0) (1, 0) 28 hret1
      have e1 : (0, 0) + p = p := zero_add p
      have e2 : (1, 0) + p = p + (1, 0) := add_comm _ _
      rwa [e1, e2] at h
    · have h := returns_shift404618 p (0, 0) (-1, 0) 28 hret2
      have e1 : (0, 0) + p = p := zero_add p
      have e2 : (-1, 0) + p = p + (-1, 0) := add_comm _ _
      rwa [e1, e2] at h
  · intro t ht
    by_contra hlt
    push_neg at hlt
    have hnorm := returns_shift404618 (-p) p q t ht.2
    rcases hcase with hq | hq
    · apply hno1 t (Finset.mem_range.mpr hlt) ht.1
      have e1 : p + -p = (0, 0) := by ext <;> simp
      have e2 : q + -p = (1, 0) := by rw [hq]; simp [add_assoc]
      rwa [e1, e2] at hnorm
    · apply hno2 t (Finset.mem_range.mpr hlt) ht.1
      have e1 : p + -p = (0, 0) := by ext <;> simp
      have e2 : q + -p = (-1, 0) := by rw [hq]; simp [add_assoc]
      rwa [e1, e2] at hnorm
