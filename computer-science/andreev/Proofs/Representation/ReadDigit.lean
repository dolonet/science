import WordPower
import DigitProjection

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {p d j : I → ℕ} [∀ t, Fact (p t).Prime]

/-- Recover any coefficient of the published representative. Outside the
degree range the large power with exponent j is never needed. -/
theorem WordTime.representativeCoeff (a : ∀ t, Fin (p t ^ d t))
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (d t)))
    (order : WordTime x (fun t => marks (p t ^ d t)))
    (num : WordTime x (fun t => marks (a t).val))
    (idx : WordTime x (fun t => marks (j t))) :
    WordTime x (fun t =>
      marks ((representative (DG285.Membership.FieldInput.digits (p t) (d t) (a t))).coeff (j t)).val) := by
  obtain ⟨q,hq⟩ := order.size
  simp only [marks_length] at hq
  have pos (t : I) := (Fact.out : (p t).Prime).pos
  refine (idx.lt degree).cases ?_ ?_
  · let yes := fun i : {t // decide (j t < d t) = true} => i.val
    have div := WordTime.powBounded q (base.reindex yes) (idx.reindex yes)
      (fun i => pos i.val) (fun i => (Nat.pow_le_pow_right (pos i.val)
        (le_of_lt (of_decide_eq_true i.property))).trans (hq _))
    refine (((num.reindex yes).div div).mod (base.reindex yes)).congr (fun _ => rfl) ?_
    intro i
    rw [coefficient_value, if_pos (of_decide_eq_true i.property)]
  · refine (WordTime.fixed _ (marks 0)).congr (fun _ => rfl) ?_
    intro i
    rw [coefficient_value, if_neg (of_decide_eq_false i.property)]

#print axioms WordTime.representativeCoeff

end Andreev.Bit
