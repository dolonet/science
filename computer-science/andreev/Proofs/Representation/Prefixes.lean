import Turns

namespace Andreev.Word

noncomputable section

open scoped Classical

variable {K : Type} [Field K] {u : K} {m : ℕ}

def repeatedBlock : ℕ → List Bool
  | 0 => []
  | n + 1 => [false, true, true] ++ repeatedBlock n

theorem repeatedBlock_length (n : ℕ) : (repeatedBlock n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatedBlock, ih, Nat.mul_succ]

theorem repeatedBlock_fixes_zero (hu : u ≠ 0) (n : ℕ) :
    walk u⁻¹ (repeatedBlock n) (some 0) = some 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatedBlock, walk_append, ih]
    have hv : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
    simpa [point, rise] using walk_rise hu hv

private theorem point_chart_injective :
    Function.Injective (fun y : K => point (1, y)) := by
  intro x y h
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all [point, one_div]

private theorem walk_block_chart (hu : u ≠ 0) (y : K) :
    walk u⁻¹ [false, true, true] (point (1, y)) =
      point (1, (y + (u ^ 2 - u)) / u ^ 2) := by
  have hv : ((1, y) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  rw [walk_rise hu hv]
  simp only [rise, Prod.fst, Prod.snd, mul_one]
  by_cases hy : y + (u ^ 2 - u) = 0
  · simp [point, hy]
  have hdiv := div_ne_zero hy (pow_ne_zero 2 hu)
  simp only [point, Prod.fst, Prod.snd, if_neg hy, if_neg hdiv, Option.some.injEq]
  rw [div_div_eq_mul_div, one_mul]

-- The reciprocal chart turns each block into an affine map of slope (u ^ 2)⁻¹.
private theorem repeatedBlock_chart (hu : u ≠ 0) (n : ℕ) :
    ∃ d : K, ∀ y : K, walk u⁻¹ (repeatedBlock n) (point (1, y)) =
      point (1, (u ^ 2)⁻¹ ^ n * y + d) := by
  induction n with
  | zero => exact ⟨0, fun y => by simp [repeatedBlock, walk]⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨(d + (u ^ 2 - u)) / u ^ 2, fun y => ?_⟩
    rw [repeatedBlock, walk_append, hd, walk_block_chart hu, pow_succ]
    congr 2
    simp only [div_eq_mul_inv]
    ring

private theorem block_slopes_ne (hu : u ≠ 0)
    (hpow : ∀ i, 0 < i → i < m → u ^ (2 * i) ≠ 1)
    {i j : ℕ} (hij : i < j) (hjm : j < m) :
    (u ^ 2)⁻¹ ^ i ≠ (u ^ 2)⁻¹ ^ j := by
  intro h
  have hp : (u ^ 2) ^ i = (u ^ 2) ^ j := by
    simpa only [inv_pow, inv_inj] using h
  apply hpow (j - i) (Nat.sub_pos_of_lt hij) (lt_of_le_of_lt (Nat.sub_le j i) hjm)
  rw [pow_mul, pow_sub₀ _ (pow_ne_zero 2 hu) hij.le, ← hp]
  exact mul_inv_cancel (pow_ne_zero _ (pow_ne_zero 2 hu))

theorem repeatedBlock_injective (hu : u ≠ 0)
    (hpow : ∀ i, 0 < i → i < m → u ^ (2 * i) ≠ 1) :
    Function.Injective (fun i : Fin m => walk u⁻¹ (repeatedBlock i)) := by
  intro i j h
  obtain ⟨di, hi⟩ := repeatedBlock_chart hu i
  obtain ⟨dj, hj⟩ := repeatedBlock_chart hu j
  have hchart (y : K) :
      (u ^ 2)⁻¹ ^ (i : ℕ) * y + di = (u ^ 2)⁻¹ ^ (j : ℕ) * y + dj := by
    apply point_chart_injective
    have hxy : walk u⁻¹ (repeatedBlock i) (point (1, y)) =
        walk u⁻¹ (repeatedBlock j) (point (1, y)) := congrFun h _
    simpa only [hi, hj] using hxy
  have hd : di = dj := by simpa using hchart 0
  have hs : (u ^ 2)⁻¹ ^ (i : ℕ) = (u ^ 2)⁻¹ ^ (j : ℕ) := by
    simpa [hd] using hchart 1
  apply Fin.ext
  have hij : ¬ (i : ℕ) < (j : ℕ) := fun hlt => block_slopes_ne hu hpow hlt j.isLt hs
  have hji : ¬ (j : ℕ) < (i : ℕ) := fun hlt => block_slopes_ne hu hpow hlt i.isLt hs.symm
  exact le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)

theorem prefixes (hu : u ≠ 0)
    (hpow : ∀ i, 0 < i → i < m → u ^ (2 * i) ≠ 1) :
    ∃ t : Fin m → List Bool, (∀ i, (t i).length ≤ 3 * m) ∧
      (∀ i, walk u⁻¹ (t i) (some 0) = some 0) ∧
      Function.Injective (fun i => walk u⁻¹ (t i)) := by
  refine ⟨fun i => repeatedBlock i, ?_, fun i => repeatedBlock_fixes_zero hu i,
    repeatedBlock_injective hu hpow⟩
  intro i
  rw [repeatedBlock_length]
  exact Nat.mul_le_mul_left 3 i.isLt.le

theorem encode_length (w : List Bool) : (encode w).length ≤ 4 * w.length := by
  induction w with
  | nil => simp [encode]
  | cons b w ih => cases b <;> simp [encode] <;> omega

#print axioms repeatedBlock
#print axioms repeatedBlock_length
#print axioms repeatedBlock_fixes_zero
#print axioms repeatedBlock_injective
#print axioms prefixes
#print axioms encode_length

end

end Andreev.Word
