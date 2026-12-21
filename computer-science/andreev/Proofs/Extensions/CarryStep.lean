import LaneChildSite
import ExtraSites

namespace Andreev.OddPack

theorem carry_step {H T v j : ℕ} (hH : 0 < H) (hT : 0 < T) (hv : v < H*T) (hj : j < 2) :
    let k := (2*(v%H)+j)/H
    let u := (2*v+j)/(H*T)
    let w := (2*v+j)%(H*T)
    k < 2 ∧ u < 2 ∧ w%H + H*k = 2*(v%H)+j ∧ w/H + T*u = 2*(v/H)+k := by
  dsimp only
  set a := 2 * (v % H) + j
  set y := 2 * v + j
  set w := y % (H * T)
  have hy : y = a + H * (2 * (v / H)) := by
    calc
      y = 2 * (v % H + H * (v / H)) + j := by rw [Nat.mod_add_div]
      _ = a + H * (2 * (v / H)) := by dsimp [a]; ring
  have hw : w + H * (T * (y / (H * T))) = y := by
    rw [← Nat.mul_assoc]
    exact Nat.mod_add_div y (H * T)
  refine ⟨(Nat.div_lt_iff_lt_mul hH).2 ?_, (Nat.div_lt_iff_lt_mul (Nat.mul_pos hH hT)).2 ?_, ?_, ?_⟩
  · have := Nat.mod_lt v hH
    dsimp [a]
    omega
  · dsimp [y]
    omega
  · calc
      w % H + H * (a / H) = y % H + H * (a / H) := by
        rw [show w % H = y % H from Nat.mod_mod_of_dvd y (Nat.dvd_mul_right H T)]
      _ = a % H + H * (a / H) := by
        rw [show y % H = a % H by rw [hy, Nat.add_mul_mod_self_left]]
      _ = a := Nat.mod_add_div a H
  · calc
      w / H + T * (y / (H * T)) = y / H := by
        conv_rhs => rw [← hw]
        exact (Nat.add_mul_div_left _ _ hH).symm
      _ = 2 * (v / H) + a / H := by rw [hy, Nat.add_mul_div_left _ _ hH, Nat.add_comm]

#print axioms Andreev.OddPack.carry_step

end Andreev.OddPack
