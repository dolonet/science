import ReadDemand

namespace Andreev.VNP

variable {V A R : Type} [Field R] {n s D : ℕ}

def inputCost (D : ℕ) := 1 + D*(2*(1+(D+1)*(1+3))+8+1)+30*(D+1)
def coefficientCost (D : ℕ) := 1 + ((D+1)*(D+1))*(2*3+8+1)
def splitCost (D : ℕ) := D+1 + (1+(D+1)*(1+(D+1)*3+1)) + 1
def stepPrice (n D : ℕ) :=
  refreshCost n D (lookupCost D) + lookupCost D + inputCost D +
    coefficientCost D + splitCost D + 16

theorem stepPrice_mono {m : ℕ} (hm : n ≤ m) : stepPrice n D ≤ stepPrice m D := by
  unfold stepPrice refreshCost stampCost
  gcongr

theorem Priced.start (x : Fin 0 → MvPolynomial (V ⊕ A) R) : Priced x D 1 := by
  intro Y I u w d e _ _ _
  refine HasSum.one.congr (fun y => ?_)
  simp [quoteDemand, demand]

theorem Priced.zero {x : Fin n → MvPolynomial (V ⊕ A) R} (h : Priced x D s) :
    Priced (Fin.cons 0 x) D (s+stepPrice n D) := by
  intro Y I u w d e hw hd he
  have hh := h (e := fun y i => e y i.succ) hw hd (fun i => he i.succ)
  refine ((hh.guard (he 0 0)).mono ?_).congr (fun y => ?_)
  · unfold stepPrice
    omega
  · simp only [quoteDemand,demand_head]
    by_cases h0 : e y 0 = 0
    · simp [h0]
    · have hp : (e y 0).val ≠ 0 := fun h => h0 (Fin.ext h)
      simp [h0,zero_pow hp,low]

#print axioms stepPrice_mono
#print axioms Priced.start
#print axioms Priced.zero

end Andreev.VNP
