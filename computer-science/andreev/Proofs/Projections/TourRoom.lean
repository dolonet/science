import TourReadLength

namespace Andreev.Direct

theorem tour_room {M d m : ℕ} (hm : 2 ≤ M) (hd : 0 < d) (width : 2^d ≤ 2*M)
    (expo : m ≤ 25*d) (lower : 2^40*M^2*d^5 ≤ 4^m) :
    4 * readLength d ≤ 2^m ∧ 8*m*(readLength d)^2 < 4^m := by
  have steps : d^2+1 ≤ 2*d^2 := by
    have : 0 < d^2 := by positivity
    omega
  have length : readLength d ≤ 1488*M*d^2 := by
    unfold readLength
    calc
      _ ≤ 372 * (2*d^2) * (2*M) := by gcongr
      _ = _ := by ring
  have bound : 200*d*(readLength d)^2 < 4^m := by
    calc
      _ ≤ 200*d*(1488*M*d^2)^2 := by gcongr
      _ = 442828800 * M^2 * d^5 := by ring
      _ < 2^40*M^2*d^5 := by gcongr; norm_num
      _ ≤ _ := lower
  constructor
  · have square : (4 * readLength d)^2 < (2^m)^2 := by
      calc
        _ = 16 * (readLength d)^2 := by ring
        _ ≤ 200*d*(readLength d)^2 := Nat.mul_le_mul_right _ (by omega)
        _ < 4^m := bound
        _ = (2^m)^2 := by rw [← pow_mul,Nat.mul_comm m, pow_mul]; rfl
    by_contra! h
    exact (not_le_of_gt square) (Nat.pow_le_pow_left h.le _)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bound

#print axioms tour_room

end Andreev.Direct
