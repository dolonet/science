import DemandRefresh
import DegreeRefresh
import DemandPrice

namespace Andreev.VNP

variable {V A R : Type} [Field R] {n D s L : ℕ} {Y I : Type}
  {u : Y → I → Bool} {w : Y → A → Bool}

theorem Priced.update {x : Fin n → MvPolynomial (V ⊕ A) R} (h : Priced x D s)
    (px : Positive (V ⊕ A) R x) {d : Y → PowerSlot D} {e : Y → Fin n → ℕ}
    (hw : ∀ i, Checks u 1 (fun y => w y i = true))
    (hd : Reads u L d) (he : ∀ i, Reads u L (fun y => e y i)) :
    HasSum u (s + refreshCost n D L)
      (fun y => quoteDemand x (w y) (d y).val (e y)) := by
  let v := joinRead u (mark (A := PowerSlot D))
  have hr : Reads v 1 Prod.snd := mark_read.mono (by decide)
  have ho := h.refresh (u := v) (w := w ∘ Prod.fst) (e := e ∘ Prod.fst) px
    (fun i => (hw i).pull Prod.fst Sum.inl (fun _ _ => rfl)) hr
    (fun i => (he i).pull Prod.fst Sum.inl (fun _ _ => rfl))
  refine (ho.degree hd).mono ?_
  unfold refreshCost
  omega

#print axioms Priced.update

end Andreev.VNP
