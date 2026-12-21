import PriceProgram

namespace Andreev.VNP

def fullPrice (s : ℕ) :=
  price (3 * s) s + refreshCost (3 * s) s (lookupCost s) + s + 200

theorem full_bound (s : ℕ) : fullPrice s ≤ 100000 * (s + 1)^6 := by
  unfold fullPrice price stepPrice refreshCost lookupCost stampCost inputCost coefficientCost
    splitCost
  ring_nf
  omega

theorem family_price (c d : ℕ) :
    ∃ B t : ℕ, ∀ i : ℕ, fullPrice (c * (i + 1)^d) ≤ B * (i + 1)^t := by
  refine ⟨100000 * (c + 1)^6, d * 6, fun i => ?_⟩
  have hpow : 1 ≤ (i + 1)^d := by
    show 0 < (i + 1)^d
    positivity
  have hbase : c * (i + 1)^d + 1 ≤ (c + 1) * (i + 1)^d := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left hpow _
  calc
    fullPrice (c * (i + 1)^d) ≤ 100000 * (c * (i + 1)^d + 1)^6 := full_bound _
    _ ≤ 100000 * ((c + 1) * (i + 1)^d)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]

end Andreev.VNP

#print axioms Andreev.VNP.full_bound
#print axioms Andreev.VNP.family_price
