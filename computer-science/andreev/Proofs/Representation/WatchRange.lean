import SmallRoom

namespace Andreev.Bit

theorem watch_range {p h k B m : ℕ} (hp : 2 ≤ p) (hh : 2 ≤ h) (hb : 1 ≤ B)
    (h1 : p * (4*B) ≤ k) (h2 : 4*B ≤ p^((h-1)/2))
    (h3 : h*p*(4*B) + k ≤ p^h) (hm : 6*m ≤ B) :
    B^2 ≤ p^h ∧ 2 < h ∧ 7*m ≤ p^((h-1)/2) ∧ (p-1)*(7*m) ≤ k+1 ∧
      h*((p-1)*(7*m)) + m + k ≤ p^h := by
  have hh' : 2 < h := by
    by_contra hn
    have he : h = 2 := by omega
    simp [he] at h2
    omega
  have hB : B^2 ≤ p^h := calc
    B^2 ≤ (p^((h-1)/2))^2 := Nat.pow_le_pow_left (by omega) _
    _ = p^(((h-1)/2)*2) := (pow_mul _ _ _).symm
    _ ≤ p^h := Nat.pow_le_pow_right (by omega) (by omega)
  have hw : (p-1)*(7*m) ≤ p*(7*m) :=
    Nat.mul_le_mul_right _ (by omega)
  have hcost : (p-1)*(7*m) + m ≤ p*(4*B) := calc
    _ ≤ p*(7*m) + p*m :=
      Nat.add_le_add hw (by simpa using Nat.mul_le_mul_right m (show 1 ≤ p by omega))
    _ = p*(8*m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left p (by omega)
  refine ⟨hB, hh', by omega, by omega, ?_⟩
  have hmul : m ≤ h*m := by
    simpa using Nat.mul_le_mul_right m (show 1 ≤ h by omega)
  calc
    _ ≤ h*((p-1)*(7*m) + m) + k := by rw [Nat.mul_add]; omega
    _ ≤ h*(p*(4*B)) + k := Nat.add_le_add_right (Nat.mul_le_mul_left h hcost) k
    _ ≤ p^h := by simpa only [Nat.mul_assoc] using h3

theorem watch_small {p h k B m : ℕ} (hp : 2 ≤ p) (small : p ≤ 3) (hm : 0 < m)
    (hs : (200 : ℝ) * (↑(6*m : ℕ) : ℝ) ≤ Real.sqrt (p^h : ℕ))
    (le : 6*m ≤ B) (h1 : 4*B ≤ k) (h2 : k ≤ p^h/3) :
    2 < h ∧ 7*m ≤ p^((h-1)/2) ∧ (p-1)*(7*m) ≤ k+1 ∧
      h*((p-1)*(7*m)) + m + k ≤ p^h :=
  Andreev.Trace.small_room hp small hm hs (by omega) h2

#print axioms Andreev.Bit.watch_range
#print axioms Andreev.Bit.watch_small

end Andreev.Bit
