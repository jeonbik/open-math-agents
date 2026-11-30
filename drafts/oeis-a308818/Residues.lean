import Std

namespace OMA.S_oeis_a308818
variable (a : Nat → Nat) (h0 : a 0 = 2) (h1 : a 1 = 3)
variable (rec : ∀ n, 2 ≤ n → a n = a (a (n-1) % n) + a (a (n-2) % n))

include h0 h1 rec
theorem lower (n : Nat) : 2 ≤ a n ∧ (2 ≤ n → 4 ≤ a n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    if hn : n < 2 then
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> omega
    else
      have hpos : 0 < n := by omega
      have x := (ih _ (Nat.mod_lt (a (n-1)) hpos)).1
      have y := (ih _ (Nat.mod_lt (a (n-2)) hpos)).1
      have eq := rec n (by omega)
      omega

theorem equals_two (n : Nat) : a n = 2 ↔ n = 0 := by
  have := lower a h0 h1 rec n
  constructor
  · intro h
    by_cases hn : n = 1
    · subst n; omega
    · omega
  · rintro rfl; exact h0

theorem four_iff (n : Nat) (hn : 2 ≤ n) :
    a n = 4 ↔ n ∣ a (n-1) ∧ n ∣ a (n-2) := by
  rw [rec n hn]
  constructor
  · intro h
    have x := (lower a h0 h1 rec (a (n-1) % n)).1
    have y := (lower a h0 h1 rec (a (n-2) % n)).1
    exact ⟨Nat.dvd_of_mod_eq_zero ((equals_two a h0 h1 rec _).mp (by omega)),
      Nat.dvd_of_mod_eq_zero ((equals_two a h0 h1 rec _).mp (by omega))⟩
  · rintro ⟨h,h'⟩
    rw [Nat.mod_eq_zero_of_dvd h, Nat.mod_eq_zero_of_dvd h', h0]

def termsBefore : Nat → Array Nat
  | 0 => #[]
  | n+1 =>
    let xs := termsBefore n
    let atIndex := fun i : Nat => xs[i]?.getD 0
    let v := if n = 0 then 2 else if n = 1 then 3 else
      atIndex (atIndex (n-1) % n) + atIndex (atIndex (n-2) % n)
    xs.push v

omit h0 h1 rec in
theorem prefix_size (n : Nat) : (termsBefore n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [termsBefore, ih]

theorem prefix_correct (n : Nat) :
    ∀ i, i < n → (termsBefore n)[i]?.getD 0 = a i := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    by_cases h : i < n
    · simpa [termsBefore, Array.getElem?_push, prefix_size, h, Nat.ne_of_lt h] using ih i h
    · have : i = n := by omega
      subst i
      simp only [termsBefore, Array.getElem?_push, prefix_size, ↓reduceIte,
        Option.getD_some]
      split
      · rename_i hz; subst n; omega
      · split
        · rename_i ho; subst n; omega
        · have h2 : 2 ≤ n := by omega
          rw [rec n h2, ih (n-1) (by omega), ih (n-2) (by omega),
            ih _ (Nat.mod_lt _ (by omega)), ih _ (Nat.mod_lt _ (by omega))]

omit h0 h1 rec in
theorem prefix_check : (termsBefore 128).contains 4 = false := by decide +kernel

theorem four_tail (n : Nat) (he : a n = 4) : 128 ≤ n := by
  apply Classical.byContradiction
  intro h
  have hn : n < 128 := by omega
  have eq := prefix_correct a h0 h1 rec 128 n hn
  have bound : n < (termsBefore 128).size := by simpa [prefix_size] using hn
  rw [Array.getElem?_eq_getElem bound, Option.getD_some, he] at eq
  have mem := Array.getElem_mem (xs := termsBefore 128) (i := n) bound
  rw [eq] at mem
  have hc : (termsBefore 128).contains 4 = true := Array.contains_iff_mem.mpr mem
  rw [prefix_check] at hc
  exact Bool.noConfusion hc

#print axioms four_tail


omit h0 h1 rec in
theorem main : ∀ a : Nat → Nat, a 0 = 2 → a 1 = 3 →
    (∀ n : Nat, 2 ≤ n → a n = a (a (n - 1) % n) + a (a (n - 2) % n)) →
    ∃ m : Nat, 1 < m ∧ ∀ n : Nat, a n ≠ m := by
  intro a h0 h1 rec
  refine ⟨4, by decide, ?_⟩
  intro n he
  have hn : 2 ≤ n := by
    apply Classical.byContradiction
    intro h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have tail := four_tail a h0 h1 rec n he
  have hd := (four_iff a h0 h1 rec n hn).mp he
  -- Remaining goal: rule out a pair of consecutive terms both divisible by n.
  exact?
end OMA.S_oeis_a308818
