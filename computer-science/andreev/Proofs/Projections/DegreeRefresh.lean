import DemandState

namespace Andreev.VNP

open scoped Classical BigOperators

variable {V R : Type} [Field R] {D s L : ℕ} {Y I : Type} {u : Y → I → Bool}

theorem HasSum.degree {g : Y × PowerSlot D → MvPolynomial V R} {d : Y → PowerSlot D}
    (h : HasSum (joinRead u mark) s g) (hd : Reads u L d) :
    HasSum u (s + (1+(D+1)*(L+2)) + 1 + (D+1) + (1+(D+1)*(1+(D+1)*3+1)) + 1)
      (fun y => g (y, d y)) := by
  have hd' : Reads (joinRead u (mark : PowerSlot D → PowerSlot D → Bool)) L
      (fun p => d p.1) := hd.pull Prod.fst Sum.inl (fun _ _ => rfl)
  have hc := Checks.any (fun j : PowerSlot D => (hd' j).and (mark_read j))
  simpa only [Fintype.card_fin, Nat.add_zero] using
    (h.guard hc).choice.congr (fun y => by
      rw [Finset.sum_eq_single (d y)]
      · simp
      · intro j _ hj
        apply if_neg
        rintro ⟨k, hk, hjk⟩
        exact hj (hjk.trans hk.symm)
      · simp)

theorem Reads.asNat {d : Y → PowerSlot D} (h : Reads u L d) (hl : 1 ≤ L) :
    Reads u L (fun y => (d y).val) := by
  intro j
  by_cases hj : j ≤ D
  · let slot : PowerSlot D := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (h slot).congr (fun y => ⟨congrArg Fin.val, fun he => Fin.ext he⟩)
  · refine ((Checks.const False).mono hl).congr (fun y => ?_)
    exact ⟨False.elim, fun he => hj (he ▸ Nat.le_of_lt_succ (d y).isLt)⟩

#print axioms Andreev.VNP.HasSum.degree
#print axioms Andreev.VNP.Reads.asNat

end Andreev.VNP
