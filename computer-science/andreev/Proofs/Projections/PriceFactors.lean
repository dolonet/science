import DemandUpdate
import PlugVariable

namespace Andreev.VNP

open DG29.NW MvPolynomial
open scoped Classical

variable {V A R : Type} [Field R] {n D s : ℕ} {x : Fin n → MvPolynomial (V ⊕ A) R}

theorem Priced.input (h : Priced x D s) (px : Positive (V ⊕ A) R x) (v : V ⊕ A) :
    Priced (Fin.cons (X v) x) D (s+stepPrice n D) := by
  intro Y I u w d e hw hd he
  have hh := h.update px (e := fun y i => (e y i.succ).val) hw (reads_sub hd (he 0))
    (fun i => ((he i.succ).asNat le_rfl).mono (by exact Nat.le_add_right _ _))
  have vv := plug_factor (R := R) v hw (he 0)
  refine (((vv.mul hh).guard (checks_le hd (he 0))).mono ?_).congr (fun y => ?_)
  · unfold stepPrice inputCost
    omega
  · rw [demand_input]
    by_cases hm : (e y 0).val ≤ (d y).val <;> simp [shortSlot,hm]

theorem Priced.mul (h : Priced x D s) (px : Positive (V ⊕ A) R x) (i j : Fin n) :
    Priced (Fin.cons (x i * x j) x) D (s+stepPrice n D) := by
  intro Y I u w d e hw hd he
  have hh := h.update px hw (hd.mono (show 1 ≤ lookupCost D by exact Nat.le_add_right _ _))
    (reads_raise (e := fun y k => e y k.succ) (fun k => he k.succ) (he 0) (he 0)
      i j (fun m _ => m) (fun m _ => m))
  refine (hh.mono ?_).congr (fun y => ?_)
  · unfold stepPrice
    omega
  · simp only [quoteDemand, demand_raise, demand_head, mul_pow]

#print axioms Priced.input
#print axioms Priced.mul

end Andreev.VNP
