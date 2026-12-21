import DemandState

namespace Andreev.VNP

open DG29.NW MvPolynomial
open scoped Classical

variable {V A R : Type} [Field R] {n D s L : ℕ} {Y I : Type}
  {u : Y → I → Bool} {w : Y → A → Bool}

theorem Priced.refresh {x : Fin n → MvPolynomial (V ⊕ A) R} (h : Priced x D s)
    (px : Positive (V ⊕ A) R x) {d : Y → PowerSlot D} {e : Y → Fin n → ℕ}
    (hw : ∀ i, Checks u 1 (fun y => w y i = true))
    (hd : Reads u 1 d) (he : ∀ i, Reads u L (fun y => e y i)) :
    HasSum u (s + (1 + n*(1+(D+1)*(L+2)+1)) + 1 + n*(D+1) + stampCost n (D+1) + 1)
      (fun y => quoteDemand x (w y) (d y).val (e y)) := by
  let v := joinRead u (stamps (A := Fin n) (B := PowerSlot D))
  have base : HasSum v s (fun p =>
      quoteDemand x (w p.1) (d p.1).val (fun i => (p.2 i).val)) :=
    h (fun i => (hw i).pull Prod.fst Sum.inl (fun _ _ => rfl))
      (hd.pull Prod.fst Sum.inl (fun _ _ => rfl))
      (fun i => (stamps_read i).mono (Nat.zero_le 1))
  have matchSlot (i : Fin n) (j : PowerSlot D) :
      Checks v (L + 0 + 1) (fun p => e p.1 i = j.val ∧ p.2 i = j) :=
    ((he i j.val).pull Prod.fst Sum.inl (fun _ _ => rfl)).and (stamps_read i j)
  have matchEntry (i : Fin n) :
      Checks v (1 + (D+1)*(L+2)) (fun p => (p.2 i).val = e p.1 i) := by
    have entry_iff (p : Y × (Fin n → PowerSlot D)) :
        (∃ j : PowerSlot D, e p.1 i = j.val ∧ p.2 i = j) ↔ (p.2 i).val = e p.1 i := by
      constructor
      · rintro ⟨j, hj, hz⟩
        exact (congrArg Fin.val hz).trans hj.symm
      · intro hp
        exact ⟨p.2 i, hp.symm, rfl⟩
    simpa only [Fintype.card_fin, Nat.add_zero, Nat.add_assoc] using
      (Checks.any (matchSlot i)).congr entry_iff
  have matchVector : Checks v (1 + n*(1+(D+1)*(L+2)+1))
      (fun p => ∀ i, (p.2 i).val = e p.1 i) := by
    simpa only [Fintype.card_fin] using Checks.all matchEntry
  have summed := (base.guard matchVector).vectors
  apply HasSum.congr (by simpa only [Fintype.card_fin] using summed)
  intro y
  unfold quoteDemand
  rw [demand_limit px (e y) (Nat.le_of_lt_succ (d y).isLt), map_sum]
  refine Finset.sum_congr (by ext; simp) ?_
  intro z _
  split <;> simp_all

#print axioms Andreev.VNP.Priced.refresh

end Andreev.VNP
