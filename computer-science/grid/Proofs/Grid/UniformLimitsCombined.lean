import Grid.UniformLimitsCubeProbabilities

/-! The three mass statements of Corollary 14 along one sequence, including
sequences that alternate between binary cubes and taller rectangles. -/
namespace Grid.Estimates

private def mixedK : ℚ := tallCountK+tallMovableK+356724

private theorem mixedK_pos : 0 < mixedK := by norm_num [mixedK,tallCountK,tallMovableK]

theorem mixed_mass_bound {d : ℕ} {n : Fin d → ℤ}
    (hn : ∀ i, 2 ≤ n i) (l : Fin d) (hl : ∀ i, n i ≤ n l) (ht : 2 ≤ area n l) :
    let t := area n l
    let S := faceSum (area n) (1/3)
    let B := 2*faceSum (area n) beta
    |(counts n).g-gx n-S| ≤ mixedK*spanRate^(t/4)*S ∧
    |(counts n).r-gx n-mu (volume n)-B| ≤ mixedK*spanRate^(t/4)*B ∧
    |(counts n).r-1+mu (volume n)-2*rho (volume n)-S| ≤ mixedK*spanRate^(t/4)*S := by
  let S := faceSum (area n) (1/3)
  let B := 2*faceSum (area n) beta
  let R := spanRate^(area n l/4)
  have hS : 0 ≤ S := (pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) (area n l)).trans
    (face_sum_at_axis l (by norm_num))
  have hB : 0 ≤ B := mul_nonneg (by norm_num)
    ((pow_nonneg betaPos.le (area n l)).trans (face_sum_at_axis l betaPos.le))
  have hR : 0 ≤ R := pow_nonneg spanRate_pos.le _
  have enlarge {K A : ℚ} (hK : K ≤ mixedK) (hA : 0 ≤ A) :
      K*R*A ≤ mixedK*R*A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hR) hA
  by_cases hN : 3 ≤ (n l).toNat
  · have hm := tall_count_relative hn l hl hN
    have hr : rho (volume n) ≤ R*S := (white_mass_small l hN).trans
      (mul_le_mul_of_nonneg_left (face_sum_at_axis l (by norm_num)) hR)
    have h₀ : 0 ≤ rho (volume n) := pow_nonneg betaPos.le _
    have ha := abs_le.mp hm
    refine ⟨(tall_numerator_relative hn l hl hN).trans
        (enlarge (by norm_num [mixedK,tallCountK,tallMovableK]) hS),
      (tall_movable_relative hn l hl hN).trans
        (enlarge (by norm_num [mixedK,tallCountK,tallMovableK]) hB),?_⟩
    apply le_trans (?_ : |(counts n).r-1+mu (volume n)-2*rho (volume n)-S| ≤ (tallCountK+2)*R*S)
      (enlarge (by norm_num [mixedK,tallCountK,tallMovableK]) hS)
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hr,h₀,mul_nonneg hR hS]
  · have h₂ : ∀ i, n i = 2 := by
      intro i
      have hh := Int.toNat_of_nonneg (show 0 ≤ n l by have := hn l; omega)
      have := hl i
      have := hn i
      omega
    cases d with
    | zero => exact Fin.elim0 l
    | succ k =>
      have he : n = Cube.side k := funext h₂
      subst n
      have hk : 1 ≤ k := by
        rw [Cube.area_eq] at ht
        cases k with
        | zero => norm_num [Cube.width] at ht
        | succ k => omega
      have h₁ := Cube.cube_numerator_bound k
      have h₂ := Cube.cube_movable_bound k
      have h₃ := Cube.cube_subleading_bound k hk
      have hm : Cube.main k = 2*rho (volume (Cube.side k)) := by rw [Cube.size]; rfl
      rw [hm] at h₃
      have hu : Cube.width k = area (Cube.side k) l := (Cube.area_eq k l).symm
      rw [hu] at h₁ h₂ h₃
      have hv : Cube.many k = (counts (Cube.side k)).r-1+mu (volume (Cube.side k)) := by
        rw [Cube.many, Cube.size]
        rfl
      rw [hv] at h₃
      exact ⟨h₁.trans (enlarge (by norm_num [mixedK,tallCountK,tallMovableK]) hS),
        h₂.trans (enlarge (by norm_num [mixedK,tallCountK,tallMovableK]) hB),
        h₃.trans (enlarge (by norm_num [mixedK,tallCountK,tallMovableK]) hS)⟩

structure GrowingRectangles where
  dim : ℕ → ℕ
  size : (j : ℕ) → Fin (dim j) → ℤ
  axis : (j : ℕ) → Fin (dim j)
  sides : ∀ j i, 2 ≤ size j i
  longest : ∀ j i, size j i ≤ size j (axis j)
  growth : Grows (fun j => area (size j) (axis j))

private theorem eventual_span_limit {f : ℕ → ℚ} {q K : ℚ} {t : ℕ → ℕ}
    (ht : Grows t) (hK : 0 < K) (h : ∀ j, 2 ≤ t j → |f j-q| ≤ K*spanRate^(t j/4)) :
    Converges f q := by
  have he : Converges (fun j => if 2 ≤ t j then f j else q) q := by
    apply span_rate_limit ht hK
    intro j
    by_cases hj : 2 ≤ t j
    · simpa only [if_pos hj] using h j hj
    · rw [if_neg hj,sub_self,abs_zero]
      exact mul_nonneg hK.le (pow_nonneg spanRate_pos.le _)
  intro ε hε
  obtain ⟨m,hm⟩ := he ε hε
  obtain ⟨r,hr⟩ := ht 2
  refine ⟨max m r,fun j hj => ?_⟩
  have hh := hm j (le_trans (le_max_left ..) hj)
  change |(if 2 ≤ t j then f j else q)-q| < ε at hh
  rwa [if_pos (hr j (le_trans (le_max_right ..) hj))] at hh

theorem GrowingRectangles.corollary14_masses (R : GrowingRectangles) :
    let S := fun j => faceSum (area (R.size j)) (1/3)
    let B := fun j => 2*faceSum (area (R.size j)) beta
    Equivalent (fun j => (counts (R.size j)).g-gx (R.size j)) S ∧
    Equivalent (fun j => (counts (R.size j)).r-gx (R.size j)-mu (volume (R.size j))) B ∧
    Converges (fun j => ((counts (R.size j)).r-1+mu (volume (R.size j))-
      2*rho (volume (R.size j))-S j)/S j) 0 := by
  let S := fun j => faceSum (area (R.size j)) (1/3)
  let B := fun j => 2*faceSum (area (R.size j)) beta
  have hS (j) : 0 < S j := (pow_pos (by norm_num : (0:ℚ) < 1/3) _).trans_le
    (face_sum_at_axis (R.axis j) (by norm_num))
  have hB (j) : 0 < B j := mul_pos (by norm_num)
    ((pow_pos betaPos _).trans_le (face_sum_at_axis (R.axis j) betaPos.le))
  have hp (j) (hj : 2 ≤ area (R.size j) (R.axis j)) :=
    mixed_mass_bound (R.sides j) (R.axis j) (R.longest j) hj
  change _ ∧ _ ∧ Converges (fun j => _) 0
  refine ⟨?_,?_,?_⟩
  · apply eventual_span_limit R.growth mixedK_pos
    intro j hj
    rw [div_sub_one (hS j).ne',abs_div,abs_of_pos (hS j),div_le_iff (hS j)]
    exact (hp j hj).1
  · apply eventual_span_limit R.growth mixedK_pos
    intro j hj
    rw [div_sub_one (hB j).ne',abs_div,abs_of_pos (hB j),div_le_iff (hB j)]
    exact (hp j hj).2.1
  · apply eventual_span_limit R.growth mixedK_pos
    intro j hj
    rw [sub_zero,abs_div,abs_of_pos (hS j),div_le_iff (hS j)]
    exact (hp j hj).2.2

end Grid.Estimates
