import Cutoff

namespace DG285.Plane

/-- An admissible binary base size, with a bound on the fourth-power field size.
Taking `r` to be the least exponent with `s ≤ 2^r` bounds that size by
`O(s^4 (log s)^2)`. -/
theorem binary_size {s r : ℕ} (hs : 2 ≤ s) (hr : s ≤ 2^r) :
    ∃ m : ℕ, 8*(s-1) < 2^m ∧ 16*m*(s-1)^2 < (2^m)^2 ∧
      (2^m)^4 ≤ 1048576 * s^4 * (r+1)^2 := by
  let admissible (m : ℕ) := 8*(s-1) < 2^m ∧ 16*m*(s-1)^2 < (2^m)^2
  have hlin : r + 1 ≤ 2^r := by
    clear hr
    induction r with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      omega
  have hbase : 2 ≤ 2^r := hs.trans hr
  have hs₁ : s - 1 ≤ s := Nat.sub_le _ _
  have hsq : (s-1)^2 ≤ (2^r)^2 := Nat.pow_le_pow_left (hs₁.trans hr) 2
  -- The coarse exponent suffices to make the admissible set nonempty.
  have hcoarse : admissible (2*r+6) := by
    have hexp : (2 : ℕ)^(2*r+6) = 64*(2^r)^2 := by
      rw [pow_add, Nat.mul_comm 2 r, pow_mul]
      norm_num
      ring
    have hprod : 2 * 2^r ≤ (2^r)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ hbase
    have hfactor : 16*(2*r+6) ≤ 64*(2^r)^2 := by omega
    have hsmall : (s-1)^2 < 64*(2^r)^2 := by omega
    dsimp [admissible]
    rw [hexp]
    constructor
    · omega
    · exact (Nat.mul_le_mul_right _ hfactor).trans_lt
        (by simpa only [pow_two (64 * (2^r)^2)] using
          Nat.mul_lt_mul_of_pos_left hsmall (by omega : 0 < 64*(2^r)^2))
  have hex : ∃ m, admissible m := ⟨_, hcoarse⟩
  -- The predecessor of the least admissible exponent fails one of the conditions.
  let m := Nat.find hex
  have hm : admissible m := Nat.find_spec hex
  have hb : m ≤ 2*r+6 := Nat.find_min' hex hcoarse
  have hmpos : 0 < m := by
    by_contra! h
    have hmzero : m = 0 := by omega
    have hfirst := hm.1
    rw [hmzero, pow_zero] at hfirst
    omega
  let j := m-1
  have hj : j < m := by dsimp [j]; omega
  have hsucc : m = j+1 := by dsimp [j]; omega
  have hfail : ¬ admissible j := Nat.find_min hex hj
  have hdouble : (2 : ℕ)^m = 2^j * 2 := by rw [hsucc, pow_succ]
  have hbudget : j ≤ 6*(r+1) := by omega
  have hu : (2^m)^2 ≤ 1024 * s^2 * (r+1) := by
    by_cases hfirst : 8*(s-1) < 2^j
    · have hsecond : (2^j)^2 ≤ 16*j*(s-1)^2 :=
        le_of_not_gt (fun h => hfail ⟨hfirst, h⟩)
      have hd : (s-1)^2 ≤ s^2 := Nat.pow_le_pow_left hs₁ 2
      calc
        (2^m)^2 = 4*(2^j)^2 := by rw [hdouble]; ring
        _ ≤ 4*(16*j*(s-1)^2) := Nat.mul_le_mul_left _ hsecond
        _ ≤ 4*(16*(6*(r+1))*s^2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbudget) hd)
        _ = 384 * s^2 * (r+1) := by ring
        _ ≤ _ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 384 ≤ 1024))
    · have hp : (2 : ℕ)^m ≤ 16*s := by rw [hdouble]; omega
      calc
        (2^m)^2 ≤ (16*s)^2 := Nat.pow_le_pow_left hp 2
        _ = (256 * s^2) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 256 ≤ 1024)) (by omega)
  refine ⟨m, hm.1, hm.2, ?_⟩
  calc
    (2^m)^4 = ((2^m)^2)^2 := by ring
    _ ≤ (1024 * s^2 * (r+1))^2 := Nat.pow_le_pow_left hu 2
    _ = _ := by ring

#print axioms binary_size

end DG285.Plane
