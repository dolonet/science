import TourScale
import TourRoom
import TourSpace
import TourCap

namespace Andreev.Direct

open DG285.Plane

theorem tour_parameters {M : ℕ} (hm : 2 ≤ M) :
    let d := Nat.clog 2 M
    0 < d ∧ M ≤ 2^d ∧ ∃ m r : ℕ, d^2+1 ≤ 2^r ∧ d+r+1+3 < m ∧
      4 * readLength d ≤ 2^m ∧ readLength d ≤ johnson (4^m) ∧
      johnson (4^m) + readLength d + 1 ≤ 4^m ∧ 4^m ≤ 2^42*M^2*d^5 := by
  let d := Nat.clog 2 M
  have two : 1 < (2 : ℕ) := by decide
  have hd : 0 < d := Nat.clog_pos two hm
  have width : M ≤ 2^d := Nat.le_pow_clog two M
  have short : 2^d ≤ 2*M := by
    calc
      _ = 2 * 2^(d-1) := by rw [← pow_succ',Nat.sub_add_cancel hd]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self two hm).le
  obtain ⟨m,pos,expo,lower,upper⟩ := tour_scale hm hd width
  obtain ⟨room,strict⟩ := tour_room hm hd short expo lower
  obtain ⟨r,size,marker⟩ := tour_space hd room
  obtain ⟨low,high⟩ := tour_cap pos strict
  exact ⟨hd,width,m,r,size,marker,room,low,high,upper⟩

#print axioms tour_parameters

end Andreev.Direct
