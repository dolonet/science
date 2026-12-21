import DemandState

namespace Andreev.VNP

variable {Y I : Type} {n D : ℕ} {u : Y → I → Bool}

theorem reads_raise {e : Y → Fin n → PowerSlot D} {m r : Y → PowerSlot D}
    (he : ∀ i, Reads u 1 (fun y => e y i)) (hm : Reads u 1 m) (hr : Reads u 1 r)
    (i j : Fin n) (a b : ℕ → ℕ → ℕ) (k : Fin n) :
    Reads u (lookupCost D) (fun y => raisePair (fun l => (e y l).val) i j
      (a (m y).val (r y).val) (b (m y).val (r y).val) k) := by
  let f (z : (PowerSlot D × PowerSlot D) × PowerSlot D) :=
    z.1.1.val + (if k = i then a z.1.2.val z.2.val else 0) +
      (if k = j then b z.1.2.val z.2.val else 0)
  have h := (((he k).pair hm).pair hr).map f
  simp only [Fintype.card_prod, PowerSlot, Fintype.card_fin] at h
  exact h

def shortSlot (x y : PowerSlot D) : PowerSlot D :=
  ⟨x.val-y.val, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩

theorem reads_sub {d m : Y → PowerSlot D} (hd : Reads u 1 d) (hm : Reads u 1 m) :
    Reads u (lookupCost D) (fun y => shortSlot (d y) (m y)) := by
  have h := (hd.pair hm).map (fun p => shortSlot p.1 p.2)
  simp only [Fintype.card_prod, PowerSlot, Fintype.card_fin] at h
  refine h.mono ?_
  unfold lookupCost
  ring_nf
  omega

theorem checks_le {d m : Y → PowerSlot D} (hd : Reads u 1 d) (hm : Reads u 1 m) :
    Checks u (lookupCost D) (fun y => (m y).val ≤ (d y).val) := by
  have h := (hd.pair hm).test (fun p => p.2.val ≤ p.1.val)
  simp only [Fintype.card_prod, PowerSlot, Fintype.card_fin] at h
  refine h.mono ?_
  unfold lookupCost
  ring_nf
  omega

#print axioms reads_raise
#print axioms reads_sub
#print axioms checks_le

end Andreev.VNP
