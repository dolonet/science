import Grid.Corrections
/-! Unrestricted sequences of rectangles of fixed dimension.
The cross-section need not run through all integers or grow monotonically. -/
namespace Grid
open Finset Estimates
def Grows (t : ℕ → ℕ) := ∀ k : ℕ, ∃ m : ℕ, ∀ j ≥ m, k ≤ t j

theorem relative_decay {f g : ℕ → ℚ} {t : ℕ → ℕ} (ht : Grows t) {K : ℚ}
    (hK : 0 < K) {d : ℕ} (hg : ∀ j, d ≤ t j → 0 < g j)
    (h : ∀ j, d ≤ t j → |f j - g j| ≤ K * (rho (t j/2) * g j)) : Equivalent f g := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos he hK) betaLt
  obtain ⟨m,hm⟩ := ht (max (2*k) d)
  refine ⟨m,fun j hj => ?_⟩
  have hw := hm j hj
  have hd : d ≤ t j := by omega
  have hp := hg j hd
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff hp]
  apply lt_of_le_of_lt (h j hd)
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ hp
  rw [mul_comm,← lt_div_iff hK]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one betaPos.le betaLt.le
    (show k ≤ t j/2 by omega)) hk

structure Rectangles (d : ℕ) where
  size : ℕ → Fin d → ℤ
  axis : ℕ → Fin d
  pos : ∀ j i, 1 ≤ size j i
  longest : ∀ j i, size j i ≤ size j (axis j)
  growth : Grows (fun j => area (size j) (axis j))

namespace Rectangles
variable {d : ℕ} (R : Rectangles d)
def width (j : ℕ) := area (R.size j) (R.axis j)
def S (j : ℕ) := faceSum (area (R.size j)) (1/3)
def B (j : ℕ) := faceSum (area (R.size j)) beta
noncomputable def valid (j : ℕ) := (counts (R.size j)).g-gx (R.size j)
noncomputable def movable (j : ℕ) := (counts (R.size j)).r-gx (R.size j)-mu (volume (R.size j))
noncomputable def multiple (j : ℕ) := (counts (R.size j)).r-1+mu (volume (R.size j))

theorem length {j : ℕ} (ht : 2 ≤ R.width j) :
    2 ≤ (R.size j (R.axis j)).toNat := by
  by_contra hf
  have h : ∀ i, R.size j i = 1 := by
    intro i
    have := R.longest j i
    have := R.pos j i
    have : R.size j (R.axis j) ≤ 1 := by
      by_contra h
      exact hf (Int.lt_toNat.mpr (by simpa using not_le.mp h))
    omega
  have eq : R.width j = 1 := by
    unfold width area
    exact prod_eq_one fun i _ => by rw [h]; rfl
  omega

theorem S_pos (j : ℕ) : 0 < R.S j :=
  lt_of_lt_of_le (pow_pos (by norm_num : (0:ℚ) < 1/3) (R.width j))
    (faceSum_range (fun i => area_le (R.pos j) (R.longest j i))
      ⟨R.axis j,rfl⟩ (by norm_num) (by norm_num)).1

theorem B_pos (j : ℕ) : 0 < R.B j :=
  lt_of_lt_of_le (pow_pos betaPos (R.width j))
    (faceSum_range (fun i => area_le (R.pos j) (R.longest j i))
      ⟨R.axis j,rfl⟩ betaPos.le betaLt.le).1

theorem samples : Equivalent R.valid R.S ∧ Equivalent R.movable (fun j => 2*R.B j) ∧
    Equivalent R.multiple R.S := by
  have he (j : ℕ) (h : max 2 d ≤ R.width j) :=
    corollary14 (R.pos j) (R.axis j) (R.longest j) (R.length (le_of_max_le_left h))
      (le_of_max_le_right h)
  exact ⟨relative_decay R.growth (samplesK_pos d) (d:=max 2 d)
    (fun j _ => R.S_pos j) (fun j hj => (he j hj).1),
    relative_decay R.growth (samplesK_pos d) (d:=max 2 d)
      (fun j _ => mul_pos (by norm_num) (R.B_pos j)) (fun j hj => (he j hj).2.1),
    relative_decay R.growth (samplesK_pos d) (d:=max 2 d)
      (fun j _ => R.S_pos j) (fun j hj => (he j hj).2.2)⟩

theorem conditional :
    Equivalent (fun j => R.valid j/R.movable j) (fun j => R.S j/(2*R.B j)) :=
  quotient_equivalent R.samples.1 R.samples.2.1

theorem multiple_limit : Converges (fun j => R.valid j / R.multiple j) 1 :=
  quotient_same R.samples.1 R.samples.2.2

theorem movable_limit : Converges (fun j => R.valid j / R.movable j) 0 := by
  intro ε he
  obtain ⟨m,hm⟩ := R.conditional 1 (by norm_num)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/2:ℚ) < 1)
  obtain ⟨r,hr⟩ := R.growth k
  refine ⟨max m r,fun j hj => ?_⟩
  have hs := R.S_pos j
  have hb := R.B_pos j
  have hh : 0 < R.S j / (2*R.B j) := by positivity
  have h := compare_faces (fun i => area_le (R.pos j) (R.longest j i))
  change R.S j ≤ lam (R.width j) * R.B j at h
  obtain ⟨hl,hu⟩ := abs_lt.mp (hm j (by omega))
  dsimp only at hl hu
  have hx : R.valid j/R.movable j < 2*(R.S j/(2*R.B j)) :=
    (div_lt_iff hh).mp (by linarith only [hu])
  have hy : 0 < R.valid j/R.movable j := by
    have := (lt_div_iff hh).mp (show 0 < R.valid j/R.movable j/(R.S j/(2*R.B j))
      by linarith only [hl])
    simpa using this
  rw [sub_zero,abs_of_pos hy]
  calc
    _ < 2*(R.S j/(2*R.B j)) := hx
    _ ≤ lam (R.width j) := by rw [← mul_div_assoc,div_le_iff (by positivity)]; linarith only [h]
    _ < ε := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hr j (by omega))) hk

end Rectangles
end Grid
