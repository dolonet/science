import WideBudget

namespace Andreev.Bit

noncomputable def fixedMargin (p h k : ℕ) : ℝ :=
  min (k : ℝ) (min ((p^((h-1)/2) : ℕ) : ℝ)
    ((((p^h : ℕ) : ℝ) - k) / ((h*p : ℕ) : ℝ)))

theorem fixed_root {p h : ℕ} (hp : 2 ≤ p) :
    ((p^((h-1)/2) : ℕ) : ℝ) ≤ Real.sqrt ((p^h : ℕ) : ℝ) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  have bound : (p^((h-1)/2))^2 ≤ p^h := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast bound

theorem fixed_room {p h k : ℕ} (hp : 2 ≤ p) :
    fixedMargin p h k ≤ min (k : ℝ) (Real.sqrt ((p^h : ℕ) : ℝ)) :=
  min_le_min le_rfl ((min_le_left _ _).trans (fixed_root hp))

#print axioms fixed_root
#print axioms fixed_room

end Andreev.Bit
