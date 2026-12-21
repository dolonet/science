import WideChain

namespace DG29.Wide
open DG29.NW
noncomputable section

def near (q : ℕ) := q - ⌈(q : ℝ)^((1:ℝ)/3)⌉₊

theorem near_lt {q : ℕ} (h : 2 ≤ q) : near q < q :=
  Nat.sub_lt (by omega) (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))

theorem near_at_cube (a : ℕ) : near (a^3) = a^3-a := by
  have he : (((a^3 : ℕ) : ℝ)^((1:ℝ)/3)) = a := by
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity) 3 ((1:ℝ)/3)]
    norm_num
  rw [near,he,Nat.ceil_natCast]

variable (p : ℕ) [hp : Fact p.Prime]

theorem near_margin : Margin p near 0 3 := by
  intro m hm
  let a := (p^m)^2
  have h : 2 ≤ a := Nat.one_lt_pow (by decide : 2 ≠ 0) (Nat.one_lt_pow hm hp.out.one_lt)
  have he : p^(m*(2*3)) = a^3 := by rw [pow_mul p m,pow_mul]
  have h2 : a+a ≤ a^3 := by
    have := Nat.mul_le_mul_right a h
    rw [two_mul] at this
    exact this.trans (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
  dsimp only
  rw [he,near_at_cube]
  change 0 ≤ a^3 → a ≤ min (a^3-a+1) (a^3-(a^3-a))
  omega

theorem near_result (R : Type) [Field R] :
    FormulaVNP R (fun j => extIndex p j × extIndex p j) (ExtNW p R near) ∧
    PProjection (ExtNW p R near) (HC R) := by
  refine ⟨?_,projection p near 0 3 (by decide) (near_margin p) R⟩
  apply extension_vnp p R (fun j => near (Fintype.card (extIndex p j)))
  intro j
  rw [← extIndex_card]
  exact near_lt Fintype.one_lt_card

#print axioms near_at_cube
#print axioms near_margin
#print axioms near_result
end
end DG29.Wide
