import PivotStep
import InverseNumber

namespace Andreev.Bit

open Matrix BigOperators

variable {R C K : Type} [Field K] [Fintype R] [Fintype C]

private theorem correction_mulVec (A : Matrix R C K) (L : Matrix C R K) (c : C) (r : R)
    (b : R → K) :
    correction A L c r *ᵥ b =
      L *ᵥ b + (residual A L b r / residual A L (fun i => A i c) r) •
        (@Pi.single C (fun _ => K) (Classical.decEq C) _ c 1 - L *ᵥ (fun i => A i c)) := by
  classical
  let col : R → K := fun i => A i c
  let direction := Pi.single c (1 : K) - L *ᵥ col
  let d := residual A L col r
  let row : R → K := fun i => if r = i then 1 else 0
  have hrow : row = Pi.single r 1 := by
    funext i
    by_cases h : i = r
    · subst i
      simp [row]
    · simp [row, Pi.single_apply, h, Ne.symm h]
  have hdot : (row - (A * L) r) ⬝ᵥ b = residual A L b r := by
    rw [sub_dotProduct, hrow, single_dotProduct, one_mul]
    simp only [residual, mulVec_mulVec, Pi.sub_apply, mulVec]
  funext j
  change (∑ i, correction A L c r j i * b i) =
    (L *ᵥ b) j + (residual A L b r / d) * direction j
  have hentry (i : R) : correction A L c r j i =
      L j i + (direction j / d) * (row i - (A * L) r i) := by
    change L j i + ((if j = c then 1 else 0) - (L *ᵥ col) j) *
      (row i - (A * L) r i) / d = _
    simp only [direction, Pi.sub_apply, Pi.single_apply]
    rw [mul_div_right_comm]
  simp only [hentry, add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum]
  change (L *ᵥ b) j + (direction j / d) * ((row - (A * L) r) ⬝ᵥ b) = _
  rw [hdot]
  simp only [div_eq_mul_inv]
  ring

private theorem correction_image (A : Matrix R C K) (L : Matrix C R K) (c : C) (r : R)
    (b : R → K) :
    A *ᵥ (correction A L c r *ᵥ b) =
      A *ᵥ (L *ᵥ b) + (residual A L b r / residual A L (fun i => A i c) r) •
        residual A L (fun i => A i c) := by
  classical
  rw [correction_mulVec, mulVec_add, mulVec_smul, mulVec_sub]
  simp [mulVec_single, residual]

/-- A pivot fixes its column and preserves every vector already fixed by the image map. -/
private theorem pivotStep_fixes (e : Numbering R) (A : Matrix R C K) (L : Matrix C R K)
    (c : C) :
    A *ᵥ (pivotStep e A L c *ᵥ (fun i => A i c)) = (fun i => A i c) ∧
      ∀ b : R → K, A *ᵥ (L *ᵥ b) = b → A *ᵥ (pivotStep e A L c *ᵥ b) = b := by
  classical
  let col : R → K := fun i => A i c
  let test : R → Prop := fun r => residual A L col r ≠ 0
  change (A *ᵥ (pivotStep e A L c *ᵥ col) = col) ∧ _
  by_cases h : ∃ r, test r
  · have hr : residual A L col (e.first test h) ≠ 0 := e.first_spec test h
    have hstep : pivotStep e A L c = correction A L c (e.first test h) := by
      unfold pivotStep
      exact dif_pos h
    rw [hstep]
    constructor
    · rw [correction_image, div_self hr, one_smul, residual]
      abel
    · intro b hb
      rw [correction_image, hb]
      have hres : residual A L b (e.first test h) = 0 := by
        simp [residual, hb]
      rw [hres, zero_div, zero_smul, add_zero]
  · have hstep : pivotStep e A L c = L := by
      unfold pivotStep
      exact dif_neg h
    rw [hstep]
    constructor
    · funext i
      have hi : residual A L col i = 0 := by
        by_contra hn
        exact h ⟨i, hn⟩
      exact (sub_eq_zero.mp hi).symm
    · exact fun _ hb => hb

private theorem pivotRun_fixes (e : Numbering R) (f : Numbering C) (A : Matrix R C K)
    (n : ℕ) (hn : n ≤ f.size) (k : Fin f.size) (hk : k.val < n) :
    A *ᵥ (pivotRun e f A n *ᵥ (fun i => A i (f.elem k))) =
      (fun i => A i (f.elem k)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt : n < f.size := Nat.lt_of_succ_le hn
    rw [pivotRun, dif_pos hlt]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | h
    · exact (pivotStep_fixes e A _ _).2 _ (ih (Nat.le_of_lt hlt) h)
    · have hk' : k = ⟨n, hlt⟩ := Fin.ext h
      rw [hk']
      exact (pivotStep_fixes e A _ _).1

/-- After all columns have been processed, the solver fixes the image of the input matrix. -/
theorem pivotMatrix_mul (e : Numbering R) (f : Numbering C) (A : Matrix R C K) :
    (A * pivotMatrix e f A) * A = A := by
  ext i c
  let k := f.elem.symm c
  have h := pivotRun_fixes e f A f.size le_rfl k k.isLt
  have hk : f.elem k = c := f.elem.apply_symm_apply c
  rw [hk, mulVec_mulVec] at h
  exact congrFun h i

theorem pivot_iff (e : Numbering R) (f : Numbering C) (A : Matrix R C K) (b : R → K) :
    (∃ z, A *ᵥ z = b) ↔ A *ᵥ (pivotMatrix e f A *ᵥ b) = b := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [mulVec_mulVec (A *ᵥ z) A (pivotMatrix e f A), mulVec_mulVec, pivotMatrix_mul]
  · intro h
    exact ⟨pivotMatrix e f A *ᵥ b, h⟩

#print axioms pivotMatrix_mul
#print axioms pivot_iff

end Andreev.Bit
