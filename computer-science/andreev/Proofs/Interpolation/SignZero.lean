import PassSample

namespace Andreev.Signs

open Andreev.Digits Andreev.PowerTest Polynomial

variable {K E : Type} [Field K] [Field E] [Fintype K]

/-- More than `D` passing rows suffice when the reference polynomial is zero. -/
theorem sign_zero (ι : K →+* E) (g : Eˣ) (e : K) (U : Finset K)
    (D : ℕ) (Z : K[X]) (size : D < U.card) (h : Pass ι 0 e g U D Z) :
    Pass ι 0 e g Finset.univ D Z := by
  obtain ⟨hDegree, hAnchor, hRows⟩ := h
  have hZero : Z = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Z U ?_ (hDegree.trans_lt size)
    intro x hx
    obtain ⟨u, _, hu⟩ := hRows x hx
    apply ι.injective
    simpa only [eval_zero, map_zero, zero_mul] using hu
  obtain ⟨x, hx⟩ := Finset.card_pos.mp ((Nat.zero_le D).trans_lt size)
  obtain ⟨u, hu, _⟩ := hRows x hx
  refine ⟨hDegree, hAnchor, fun y _ => ⟨u, hu, ?_⟩⟩
  simp only [hZero, eval_zero, map_zero, zero_mul]

end Andreev.Signs

#print axioms Andreev.Signs.sign_zero
