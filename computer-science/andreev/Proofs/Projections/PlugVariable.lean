import DemandState

namespace Andreev.VNP

open DG29.NW MvPolynomial
open scoped Classical

variable {V A R : Type} [Field R] {n D : ℕ} {Y I : Type}
  {u : Y → I → Bool} {w : Y → A → Bool}

theorem plug_factor (v : V ⊕ A) {m : Y → PowerSlot D}
    (hw : ∀ i, Checks u 1 (fun y => w y i = true)) (hm : Reads u 1 m) :
    HasSum u (1 + D*(2*(1+(D+1)*(1+3))+8+1)+30*(D+1))
      (fun y => plug (w y) (X v ^ (m y).val : MvPolynomial (V ⊕ A) R)) := by
  cases v with
  | inl v =>
      have power := hm.power (Or.inr ⟨v, rfl⟩ : Atom (X v : MvPolynomial V R))
      refine (power.mono (Nat.le_add_right _ _)).congr ?_
      intro y
      simp [map_pow, plug, eval₂Hom_X']
  | inr i =>
      have select := HasSum.select ((hm 0).or (hw i))
        (Atom.one : Atom (1 : MvPolynomial V R))
        (Or.inl ⟨0, by simp⟩ : Atom (0 : MvPolynomial V R))
      have bound : 2 * (1 + 1 + 1) + 8 ≤
          1 + D*(2*(1+(D+1)*(1+3))+8+1)+30*(D+1) := by
        calc
          _ ≤ 30*(D+1) := by omega
          _ ≤ _ := Nat.le_add_left _ _
      refine (select.mono bound).congr ?_
      intro y
      cases hbit : w y i <;>
        simp [map_pow, plug, eval₂Hom_X', hbit, zero_pow_eq, Fin.ext_iff]

theorem demand_input (v : V ⊕ A) (x : Fin n → MvPolynomial (V ⊕ A) R)
    (b : A → Bool) (d : ℕ) (e : Fin (n+1) → ℕ) :
    quoteDemand (Fin.cons (X v) x) b d e =
      if e 0 ≤ d then plug b (X v ^ e 0 : MvPolynomial (V ⊕ A) R) *
        quoteDemand x b (d-e 0) (fun i => e i.succ) else 0 := by
  rw [quoteDemand, demand_head]
  by_cases h : e 0 ≤ d
  · rw [if_pos h, low_variable _ _ h, map_mul, quoteDemand]
  · rw [if_neg h, low_overflow _ _ (constantCoeff_X R v) (Nat.lt_of_not_ge h), map_zero]

#print axioms Andreev.VNP.plug_factor
#print axioms Andreev.VNP.demand_input

end Andreev.VNP
