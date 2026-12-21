import CircularRun

namespace Andreev.Direct

theorem sorted_halves {n : ℕ} (hn : 0 < n) (P : ℕ → Prop)
    (up : ∀ i j, i ≤ j → j < n → P i → P j)
    (down : ∀ i j, n ≤ i → i ≤ j → j < 2*n → P j → P i) :
    Circular (2*n) P := by
  classical
  have ha : ∃ i, i = n ∨ (i < n ∧ P i) := ⟨n, Or.inl rfl⟩
  have hb : ∃ i, i = 2*n ∨ (n ≤ i ∧ i < 2*n ∧ ¬ P i) := ⟨2*n, Or.inl rfl⟩
  let a := Nat.find ha
  let b := Nat.find hb
  have ha_spec : a = n ∨ (a < n ∧ P a) := Nat.find_spec ha
  have hb_spec : b = 2*n ∨ (n ≤ b ∧ b < 2*n ∧ ¬ P b) := Nat.find_spec hb
  have ha_le : a ≤ n := by
    rcases ha_spec with h | ⟨h, _⟩ <;> omega
  have hb_bounds : n ≤ b ∧ b ≤ 2*n := by
    rcases hb_spec with h | ⟨h₁, h₂, _⟩ <;> omega
  have first (i : ℕ) (hi : i < n) : P i ↔ a ≤ i := by
    constructor
    · intro h
      exact Nat.find_min' ha (Or.inr ⟨hi, h⟩)
    · intro h
      rcases ha_spec with heq | ⟨_, hp⟩
      · omega
      · exact up a i h hi hp
  have second (i : ℕ) (hi : n ≤ i) (hi' : i < 2*n) : P i ↔ i < b := by
    constructor
    · intro hp
      by_contra h
      have hbi : b ≤ i := by omega
      rcases hb_spec with heq | ⟨hnb, _, hnp⟩
      · omega
      · exact hnp (down b i hnb hbi hi' hp)
    · intro hib
      by_contra hp
      have hbi : b ≤ i := Nat.find_min' hb (Or.inr ⟨hi, hi', hp⟩)
      omega
  refine ⟨a, b, by omega, by omega, by omega, ?_⟩
  intro i hi
  have run : InRun (2*n) a b i ↔ a ≤ i ∧ i < b := by
    unfold InRun
    omega
  rw [run]
  by_cases hin : i < n
  · rw [first i hin]
    omega
  · rw [second i (by omega) hi]
    omega

#print axioms Andreev.Direct.sorted_halves

end Andreev.Direct
