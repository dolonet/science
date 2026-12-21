import ShiftOrbit

namespace Andreev.Direct

open scoped Classical

variable {d : ℕ}

theorem shift_swap (f : Equiv.Perm (Bits d)) (good : ∀ x, Shift x (f x))
    (x y : Bits d) (edge : Shift x (f y)) :
    ∀ z, Shift z (((Equiv.swap x y).trans f) z) := by
  intro z
  change Shift z (f (Equiv.swap x y z))
  by_cases hx : z = x
  · rw [hx, Equiv.swap_apply_left]
    exact edge
  by_cases hy : z = y
  · rw [hy, Equiv.swap_apply_right]
    intro i j step
    exact (good x i j step).trans ((edge i j step).symm.trans (good y i j step))
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  exact good z

noncomputable def visited {V : Type} [Fintype V] (f : Equiv.Perm V) (a : V) :=
  Finset.univ.filter (Visits f a)

theorem visited_lt {V : Type} [Fintype V] {f g : Equiv.Perm V} {a y : V}
    (outside : ¬ Visits f a y) (inside : Visits g a y)
    (inc : ∀ z, Visits f a z → Visits g a z) :
    (visited f a).card < (visited g a).card := by
  apply Finset.card_lt_card
  have mem (p : Equiv.Perm V) (z : V) : z ∈ visited p a ↔ Visits p a z := by
    simp [visited]
  exact ⟨fun z hz => (mem g z).mpr (inc z ((mem f z).mp hz)),
    fun h => outside ((mem f y).mp (h ((mem g y).mpr inside)))⟩

#print axioms shift_swap
#print axioms visited_lt

end Andreev.Direct
