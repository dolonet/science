import DemandUpdate

namespace Andreev.VNP

open DG29.NW MvPolynomial
open scoped Classical

variable {V A R : Type} [Field R] {n D s : ℕ} {x : Fin n → MvPolynomial (V ⊕ A) R}

theorem Priced.linear (h : Priced x D s) (px : Positive (V ⊕ A) R x)
    (i j : Fin n) (a b : R) :
    Priced (Fin.cons (C a * x i + C b * x j) x) D (s+stepPrice n D) := by
  intro Y I u w d e hw hd he
  let v := joinRead u (mark (A := PowerSlot D))
  have em (k : Fin (n+1)) : Reads v 1 (fun z => e z.1 k) :=
    (he k).pull Prod.fst Sum.inl (fun _ _ => rfl)
  have er : Reads v 1 Prod.snd := mark_read.mono (by decide)
  have upd := reads_raise (e := fun z k => e z.1 k.succ) (fun k => em k.succ)
    (em 0) er i j (fun _ r => r) (fun m r => m-r)
  have deg : Reads v (lookupCost D) (fun z => d z.1) :=
    (hd.pull Prod.fst Sum.inl (fun _ _ => rfl)).mono (Nat.le_add_right _ _)
  have hh := h.update px (w := w ∘ Prod.fst)
    (fun k => (hw k).pull Prod.fst Sum.inl (fun _ _ => rfl)) deg upd
  have hc : HasSum v (coefficientCost D)
      (fun z => (C (splitWeight a b (e z.1 0).val z.2.val) : MvPolynomial V R)) := by
    have hc' := ((em 0).pair er).scalar (V := V) (fun p => splitWeight a b p.1.val p.2.val)
    simp only [Fintype.card_prod, PowerSlot, Fintype.card_fin] at hc'
    exact hc'
  have all := (hc.mul hh).choice
  refine (all.mono ?_).congr (fun y => ?_)
  · simp only [PowerSlot, Fintype.card_fin]
    unfold stepPrice splitCost
    omega
  · simp only [quoteDemand, demand_head, demand_linear x _ i j a b (e y 0), map_sum, map_mul]
    refine Finset.sum_congr (by ext; simp) ?_
    intro z _
    simp [plug]

#print axioms Priced.linear

end Andreev.VNP
