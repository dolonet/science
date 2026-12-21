import JumpPair

namespace Andreev.Trace.Nine

open Polynomial

/-- A quadratic perturbation preserves the two readings and the forced zeros. -/
theorem extra_without_checks {K : Type} [Field K] (x y : K) (P : K[X])
    (hd : P.natDegree ≤ 15) (Z : Finset K) (hZ : Z.card = 3) :
    let Q := P + (X - C x) * (X - C y)
    Q.natDegree ≤ 15 ∧ rootProduct Z * Q ≠ rootProduct Z * P ∧
      (rootProduct Z * Q).natDegree ≤ 18 ∧
      (∀ t ∈ Z, (rootProduct Z * Q).eval t = 0) ∧
      (∀ t ∈ ({x, y} : Set K), (rootProduct Z * Q).eval t = (rootProduct Z * P).eval t) := by
  let A : K[X] := (X - C x) * (X - C y)
  let Q := P + A
  change Q.natDegree ≤ 15 ∧ _
  have hA : A.natDegree ≤ 2 := by
    calc
      A.natDegree ≤ (X - C x).natDegree + (X - C y).natDegree := natDegree_mul_le
      _ = 2 := by rw [natDegree_X_sub_C, natDegree_X_sub_C]
  have hQ : Q.natDegree ≤ 15 :=
    (natDegree_add_le P A).trans (max_le hd (hA.trans (by decide)))
  refine ⟨hQ, ?_, ?_, ?_, ?_⟩
  · intro h
    have hAP : P + A = P + 0 := by
      simpa only [add_zero] using mul_left_cancel₀ (rootProduct_ne_zero Z) h
    exact (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)) (add_left_cancel hAP)
  · calc
      (rootProduct Z * Q).natDegree ≤ (rootProduct Z).natDegree + Q.natDegree :=
        natDegree_mul_le
      _ = 3 + Q.natDegree := by rw [natDegree_rootProduct, hZ]
      _ ≤ 18 := Nat.add_le_add_left hQ 3
  · intro t ht
    rw [eval_mul, (eval_rootProduct_eq_zero_iff Z t).mpr ht, zero_mul]
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · simp [Q, A]
    · rcases Set.mem_singleton_iff.mp ht with rfl
      simp [Q, A]

end Andreev.Trace.Nine

#print axioms Andreev.Trace.Nine.extra_without_checks
