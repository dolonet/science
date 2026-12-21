import GateDepth

namespace Andreev.Modular

variable {p t d : ℕ} [Fact p.Prime] {I L G : Type} [DecidableEq I] [Fintype I] [Fintype G]

/-- Every gate is charged once, using its true input distribution. -/
theorem approximate (c : Net p L G) (hd : c.depth ≤ d) (ht : 0 < t)
    (b : L → Finset I → Bool) (hb : ∀ j, Deg I (ZMod p) 1 (fun x => flag p (b j x))) :
    ∃ (E : Finset (Finset I)) (P : Finset I → ZMod p),
      p^t * E.card ≤ Fintype.card G * 2^Fintype.card I ∧
      Deg I (ZMod p) (factor p t ^ d) P ∧
      ∀ x, x ∉ E → P x = flag p (c.actual (fun j => b j x) c.output) := by
  classical
  have pick (g : G) := fits_gate ht (c.kind g)
    (fun i (x : Finset I) => c.actual (fun j => b j x) (c.pred g i))
  unfold Fits at pick
  choose e F he hF deg using pick
  refine ⟨Finset.univ.biUnion e, c.poly b F d c.output, ?_, c.poly_degree b F ht hb deg _ _, ?_⟩
  · calc
      _ ≤ p^t * ∑ g, (e g).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ g, p^t * (e g).card := Finset.mul_sum ..
      _ ≤ ∑ _g : G, 2^Fintype.card I := Finset.sum_le_sum (fun g _ => he g)
      _ = _ := by simp
  · intro x hx
    apply c.poly_agrees b F x _ d c.output hd
    intro g
    rw [c.actual_gate]
    exact hF g x (fun h => hx (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _,h⟩))

#print axioms approximate

end Andreev.Modular
