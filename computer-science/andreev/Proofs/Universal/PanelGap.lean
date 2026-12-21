import PanelRoom

namespace Andreev.Bit

theorem trace_gap {D s k m : ℕ} (hd : 1 ≤ D) (hs : 2 ≤ s)
    (wide : 2^41*(D+1)*s ≤ 2^m) (low : 2^41*(D+1)*s ≤ k)
    (high : 2^41*(D+1)*s*(Nat.log 2 s + 1) ≤ 4^m - k) :
    2^40*s ≤ 2^m ∧ 2^40*s ≤ k ∧
    (2^40*s*m ≤ 4^m-k ∨
      (D*(s*(Nat.log 2 s+1)) ≤ 2^m ∧ D*(s*(Nat.log 2 s+1)) ≤ k ∧
       D*(s*(Nat.log 2 s+1)) ≤ 4^m-k)) := by
  let L := Nat.log 2 s + 1
  let C := 2^40 * s
  let P := 2^m
  have hscale : 2 * C ≤ 2^41 * (D + 1) * s := by
    calc
      2 * C = 2^41 * s := by simp [C, ← Nat.mul_assoc]
      _ ≤ 2^41 * (D + 1) * s :=
        Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by omega))
  have hwide : 2 * C ≤ P := hscale.trans wide
  refine ⟨le_trans (by omega : C ≤ 2 * C) hwide,
    le_trans (by omega : C ≤ 2 * C) (hscale.trans low), ?_⟩
  change C * m ≤ 4^m - k ∨ _
  by_cases padded : C * m ≤ 4^m - k
  · exact Or.inl padded
  right
  have hlarge : 2 * (D + 1) * L < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := C)
    calc
      C * (2 * (D + 1) * L) = 2^41 * (D + 1) * s * L := by
        dsimp only [C]
        rw [show (2^41 : ℕ) = 2^40 * 2 by decide]
        ac_rfl
      _ ≤ 4^m - k := high
      _ < C * m := Nat.lt_of_not_ge padded
  have hsize : D * (s * L) ≤ P := by
    calc
      D * (s * L) = (D * L) * s := by ac_rfl
      _ ≤ 2^(D * L) * 2^L :=
        Nat.mul_le_mul (Nat.lt_two_pow _).le
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
      _ = 2^(D * L + L) := (pow_add _ _ _).symm
      _ ≤ P := Nat.pow_le_pow_of_le_right (by decide) (by
        rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at hlarge
        omega)
  have hq : P * P = 4^m := by
    change 2^m * 2^m = 4^m
    rw [← mul_pow]
    rfl
  have htwotail : 2 * (4^m - k) ≤ 4^m := by
    calc
      2 * (4^m - k) ≤ 2 * (C * m) := Nat.mul_le_mul_left 2 (Nat.lt_of_not_ge padded).le
      _ = (2 * C) * m := (Nat.mul_assoc _ _ _).symm
      _ ≤ P * P := Nat.mul_le_mul hwide (Nat.lt_two_pow m).le
      _ = 4^m := hq
  have htwoP : 2 * P ≤ 4^m := by
    have hC : 2 ≤ C := le_trans hs (Nat.le_mul_of_pos_left _ (by decide))
    rw [← hq]
    exact Nat.mul_le_mul_right _ (hC.trans (le_trans (by omega : C ≤ 2 * C) hwide))
  have hP : P ≤ k := by omega
  have ht : D * (s * L) ≤ 4^m - k := by
    calc
      D * (s * L) = D * s * L := by rw [Nat.mul_assoc]
      _ ≤ 2^41 * (D + 1) * s * L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (le_trans (by omega : D ≤ D + 1) (Nat.le_mul_of_pos_left _ (by decide))))
      _ ≤ 4^m - k := high
  exact ⟨hsize, hsize.trans hP, ht⟩

end Andreev.Bit

#print axioms Andreev.Bit.trace_gap
