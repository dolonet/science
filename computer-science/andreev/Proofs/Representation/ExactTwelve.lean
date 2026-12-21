import ExactSpec

namespace Andreev.ExactRoute

open scoped BigOperators

variable {X : Type} [DecidableEq X]

def fiber (T : Finset X) (f : X → X) (t : X) : Finset X :=
  T.filter fun z => f z = t

private def saturated (C T : Finset X) (f : X → X) : Finset X :=
  C.filter fun t => 12 ≤ (fiber T f t).card

private theorem saturated_card (C T : Finset X) (f : X → X) :
    12 * (saturated C T f).card ≤ T.card := by
  let B := saturated C T f
  calc
    12 * B.card = ∑ _t ∈ B, (12 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ B, (fiber T f t).card :=
      Finset.sum_le_sum fun _ ht => (Finset.mem_filter.mp ht).2
    _ = (T.filter fun z => f z ∈ B).card :=
      Finset.sum_card_fiberwise_eq_card_filter T B f
    _ ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)

-- Count earlier neighbors together with the edge being inserted.
theorem earlier_card_lt (S T : Finset X) (p : X) (w : X → ℕ) (d : ℕ)
    (hsub : insert p T ⊆ S) (hp : p ∉ T)
    (hw : ∀ z ∈ insert p T, 0 < w z ∧ w z ≤ d)
    (hs : ∑ z ∈ S, (↑(w z) : ℝ)⁻¹ ≤ 6) :
    T.card < 6 * d := by
  have hw' : ∀ z ∈ insert p T, (1 : ℝ) ≤ (d : ℝ) * (↑(w z) : ℝ)⁻¹ := by
    intro z hz
    obtain ⟨hpos, hle⟩ := hw z hz
    have hpos' : (0 : ℝ) < (w z : ℝ) := by exact_mod_cast hpos
    rw [← div_eq_mul_inv, le_div_iff hpos', one_mul]
    exact_mod_cast hle
  have hcard : ((insert p T).card : ℝ) ≤ 6 * (d : ℝ) := calc
    ((insert p T).card : ℝ) = ∑ _z ∈ insert p T, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ insert p T, (d : ℝ) * (↑(w z) : ℝ)⁻¹ := Finset.sum_le_sum hw'
    _ = (d : ℝ) * ∑ z ∈ insert p T, (↑(w z) : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) * 6 := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun z _ _ => inv_nonneg.mpr (Nat.cast_nonneg (w z))).trans hs)
      (Nat.cast_nonneg d)
    _ = 6 * (d : ℝ) := mul_comm _ _
  have hn : (insert p T).card ≤ 6 * d := by exact_mod_cast hcard
  rw [Finset.card_insert_of_not_mem hp] at hn
  omega

theorem choose_meet (C T U : Finset X) (f g : X → X)
    (hT : T.card < 6 * C.card) (hU : U.card < 6 * C.card) :
    ∃ t ∈ C, (fiber T f t).card < 12 ∧ (fiber U g t).card < 12 := by
  let A := saturated C T f
  let B := saturated C U g
  have hA : 12 * A.card ≤ T.card := saturated_card C T f
  have hB : 12 * B.card ≤ U.card := saturated_card C U g
  have hUnion := Finset.card_union_le A B
  have hlt : (A ∪ B).card < C.card := by omega
  have h : ¬ C ⊆ A ∪ B := fun hsub => (not_le_of_gt hlt) (Finset.card_le_card hsub)
  obtain ⟨t, ht, ht'⟩ := Finset.not_subset.mp h
  refine ⟨t, ht, lt_of_not_ge ?_, lt_of_not_ge ?_⟩
  · intro hn
    exact ht' (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht, hn⟩)))
  · intro hn
    exact ht' (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht, hn⟩)))

#print axioms earlier_card_lt
#print axioms choose_meet

end Andreev.ExactRoute
