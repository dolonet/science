import OrbitPool

namespace Andreev.Subfield

theorem orbit_room {P r n : ℕ} (pos : 1 ≤ n) (hr : 2 ≤ r) (fit : r * n^2 ≤ P) :
    P^(r-1) + (P+1)*(n-1) + (r*n^2-r) < P^r := by
  have hn : n ≤ n^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right n pos
  have hsize := (Nat.mul_le_mul hr hn).trans fit
  have hP : 2 ≤ P := by omega
  have hpow : P ≤ P^(r-1) := by
    simpa using Nat.pow_le_pow_right (show 0 < P by omega) (show 1 ≤ r-1 by omega)
  have hpenalty : (P+1)*(n-1) ≤ P*(P-2) := calc
    (P+1)*(n-1) ≤ (P*2)*(n-1) := Nat.mul_le_mul_right _ (by omega)
    _ = P*(2*(n-1)) := Nat.mul_assoc _ _ _
    _ ≤ P*(P-2) := Nat.mul_le_mul_left _ (by omega)
  have hused : r*n^2-r < P := by omega
  have hstep : P*(P-2) + P = P*(P-1) := calc
    _ = P*((P-2)+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by congr 1; omega
  have hextra : (P+1)*(n-1) + (r*n^2-r) < P*(P-1) := by omega
  have hsplit : P^r = P^(r-1) + P^(r-1)*(P-1) := by
    calc
      P^r = P^(r-1+1) := by congr 1; omega
      _ = P^(r-1) * P := pow_succ _ _
      _ = P^(r-1) * (1+(P-1)) := by congr 1; omega
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  rw [hsplit, Nat.add_assoc]
  exact Nat.add_lt_add_left (hextra.trans_le (Nat.mul_le_mul_right _ hpow)) _

theorem determinant_room {P r n : ℕ} (pos : 1 ≤ n) (hr : 2 ≤ r)
    (fit : r*n^2 ≤ P) : 2*(P^(r-1)-1)*n^2 < P^r - 1 := by
  have hfit : 2*n^2 ≤ P := (Nat.mul_le_mul_right _ hr).trans fit
  have hn : 1 ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul pos pos
  have hP : 2 ≤ P := (by omega : 2 ≤ 2*n^2).trans hfit
  have hpow : 0 < P^(r-1) := pow_pos (by omega) _
  have hsplit : P^r = P^(r-1)*P := by
    calc
      P^r = P^(r-1+1) := by congr 1; omega
      _ = _ := pow_succ _ _
  have hfull : P ≤ P^r := by
    rw [hsplit]
    simpa using Nat.mul_le_mul_right P hpow
  calc
    2*(P^(r-1)-1)*n^2 = (P^(r-1)-1)*(2*n^2) := by ac_rfl
    _ ≤ (P^(r-1)-1)*P := Nat.mul_le_mul_left _ hfit
    _ < P^r - 1 := by rw [Nat.mul_sub_right_distrib, Nat.one_mul, ← hsplit]; omega

#print axioms Andreev.Subfield.orbit_room
#print axioms Andreev.Subfield.determinant_room

end Andreev.Subfield
