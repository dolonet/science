import TestColumns

namespace Andreev.Bit

open scoped BigOperators

theorem FieldTime.traceSum {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {K : I → Type} [∀ i, Field (K i)]
    {z : ∀ i, Numbering (K i)} {p h : I → ℕ}
    (field : FieldTime x z) (hp : WordTime x (fun i => marks (p i)))
    (hh : WordTime x (fun i => marks (h i))) (hq : ∀ i, (z i).size = (p i) ^ (h i))
    (pos : ∀ i, 0 < p i) {a : ∀ i, K i} (arg : ValueTime x z a) :
    ValueTime x z (fun i => Andreev.Trace.tr (p i) (h i) (a i)) := by
  refine (field.sumFin hh (fun i j => a i ^ (p i ^ j.val)) ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s j env idx
    have localField := field.pull s env
    have base := env.trans (hp.reindex s)
    have exponent : WordTime y (fun t => marks (p (s t) ^ (j t).val)) := by
      refine (base.cappedPow idx localField.size).congr (fun _ => rfl) ?_
      intro t
      have bound : p (s t) ^ (j t).val ≤ (z (s t)).size := by
        rw [hq]
        exact Nat.pow_le_pow_right (pos (s t)) (j t).isLt.le
      rw [min_eq_right (bound.trans (Nat.le_succ _))]
    exact localField.pow (arg.pull s env) exponent
  · intro i
    change marks ((z i).rank (∑ j : Fin (h i), a i ^ (p i ^ j.val))).val =
      marks ((z i).rank (Andreev.Trace.tr (p i) (h i) (a i))).val
    rw [Andreev.Trace.tr, Fin.sum_univ_eq_sum_range (fun j => a i ^ (p i ^ j))]

#print axioms FieldTime.traceSum

end Andreev.Bit
