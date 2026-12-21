import PickRows

namespace Andreev.Bit

open Matrix

variable {K : Type} [Field K] {n : ℕ}

private theorem mix_succ (A B M : Matrix (Fin n) (Fin n) K)
    (i : Fin n) (s t : Fin n → Prop) (r : Fin n → K)
    (hrow : ∀ j, mixRows A B M (i.val + 1) t i j = r j)
    (hagree : ∀ a, a ≠ i → t a = s a) :
    mixRows A B M (i.val + 1) t = (mixRows A B M i.val s).updateRow i r := by
  ext a j
  by_cases ha : a = i
  · subst a
    simpa only [Matrix.updateRow_self] using hrow j
  · rw [Matrix.updateRow_ne ha]
    have hne : a.val ≠ i.val := fun h => ha (Fin.ext h)
    have hlt : a.val < i.val + 1 ↔ a.val < i.val := by omega
    have ht : t a ↔ s a := Iff.of_eq (hagree a ha)
    by_cases hs : s a
    · simp only [mixRows, hlt, if_pos hs, if_pos (ht.mpr hs)]
    · simp only [mixRows, hlt, if_neg hs, if_neg (mt ht.mp hs)]

private theorem pick_invariant (A B M : Matrix (Fin n) (Fin n) K)
    (c d : Fin n → K) (hrow : ∀ i j, M i j = c i * A i j + d i * B i j)
    (hM : M.det ≠ 0) (k : ℕ) (hk : k ≤ n) :
    (mixRows A B M k (pickRows A B M k)).det ≠ 0 ∧
      ∀ i, k ≤ i.val → ¬pickRows A B M k i := by
  induction k with
  | zero =>
    exact ⟨by simpa [mixRows] using hM, by simp [pickRows]⟩
  | succ k ih =>
    have hk' : k < n := by omega
    let i : Fin n := ⟨k, hk'⟩
    obtain ⟨hdet, hfuture⟩ := ih (Nat.le_of_lt hk')
    let N := mixRows A B M k (pickRows A B M k)
    let T := mixRows A B M (k + 1) (pickRows A B M k)
    have hi : i.val < k + 1 := Nat.lt_succ_self k
    have htest : pickRows A B M (k + 1) i = (T.det = 0) := by
      simp [pickRows, i, T]
    have hagree (a : Fin n) (ha : a ≠ i) :
        pickRows A B M (k + 1) a = pickRows A B M k a := by
      have hne : a.val ≠ k := fun h => ha (Fin.ext h)
      simp [pickRows, hne]
    have hA : T = N.updateRow i (A i) := by
      refine mix_succ A B M i _ _ _ ?_ ?_
      · intro j
        simp [mixRows, i, hfuture i (le_refl k)]
      · intro a _
        rfl
    refine ⟨?_, ?_⟩
    · by_cases hz : T.det = 0
      · have hB : mixRows A B M (k + 1) (pickRows A B M (k + 1)) =
            N.updateRow i (B i) := by
          refine mix_succ A B M i _ _ _ ?_ hagree
          · intro j
            simp [mixRows, hi, htest, hz]
        have hNi : N i = c i • A i + d i • B i := by
          funext j
          simpa [N, mixRows, show ¬i.val < k from Nat.lt_irrefl k] using hrow i j
        have hsplit := congrArg Matrix.det (Matrix.updateRow_eq_self N i)
        rw [hNi, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
          Matrix.det_updateRow_smul, ← hA, hz, mul_zero, zero_add] at hsplit
        rw [hB]
        intro hzero
        rw [hzero, mul_zero] at hsplit
        exact hdet hsplit.symm
      · have hkeep : mixRows A B M (k + 1) (pickRows A B M (k + 1)) =
            N.updateRow i (A i) := by
          refine mix_succ A B M i _ _ _ ?_ hagree
          · intro j
            simp [mixRows, hi, htest, hz]
        simpa only [hkeep, ← hA] using hz
    · intro a ha
      have hne : a ≠ i := by
        intro he
        subst a
        exact Nat.not_succ_le_self k ha
      rw [hagree a hne]
      exact hfuture a (by omega)

/-- The greedy row choices preserve a nonzero determinant. -/
theorem pick_correct (A B M : Matrix (Fin n) (Fin n) K)
    (c d : Fin n → K) (hrow : ∀ i j, M i j = c i * A i j + d i * B i j)
    (hM : M.det ≠ 0) : (mixRows A B M n (pickRows A B M n)).det ≠ 0 :=
  (pick_invariant A B M c d hrow hM n le_rfl).1

end Andreev.Bit

#print axioms Andreev.Bit.pick_correct
