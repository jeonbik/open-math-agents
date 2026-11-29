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

#print axioms four_iff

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
  have hd := (four_iff a h0 h1 rec n hn).mp he
  -- Remaining goal: rule out a pair of consecutive terms both divisible by n.
  exact?
end OMA.S_oeis_a308818
