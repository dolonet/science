import ArithmeticProgram

namespace Andreev.RowState

open Andreev.VNP MvPolynomial

section

variable {U R : Type} [Field R]

/-- Every old node value is still available as an operand. -/
private def Preserves {n m : ℕ} (x : Fin n → MvPolynomial U R)
    (y : Fin m → MvPolynomial U R) : Prop :=
  ∀ i, ∃ j, y j = x i

private theorem Preserves.trans {n m k : ℕ} {x : Fin n → MvPolynomial U R}
    {y : Fin m → MvPolynomial U R} {z : Fin k → MvPolynomial U R}
    (hxy : Preserves x y) (hyz : Preserves y z) : Preserves x z := by
  intro i
  obtain ⟨j, hj⟩ := hxy i
  obtain ⟨l, hl⟩ := hyz j
  exact ⟨l, hl.trans hj⟩

private theorem preserves_cons {n : ℕ} (x : Fin n → MvPolynomial U R)
    (f : MvPolynomial U R) : Preserves x (Fin.cons f x) :=
  fun i => ⟨i.succ, Fin.cons_succ _ _ _⟩

private theorem extend_sum {B : Type} {n : ℕ} {x : Fin n → MvPolynomial U R}
    (p : Program U R x) (w : B → MvPolynomial U R) (hw : ∀ b, ∃ i, x i = w b)
    (v : B → U) (s : Finset B) :
    ∃ (m : ℕ) (y : Fin m → MvPolynomial U R),
      m ≤ n + (1 + 3 * s.card) ∧ Program U R y ∧ Preserves x y ∧
        ∃ i, y i = ∑ b in s, w b * X (v b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n + 1, Fin.cons (C 0) x, by simp, p.scalar 0, preserves_cons _ _, 0, ?_⟩
    simp
  | @insert b s hb ih =>
    obtain ⟨m, y, hm, py, hxy, j, hj⟩ := ih
    obtain ⟨i, hi⟩ := hw b
    obtain ⟨k, hk⟩ := hxy i
    let withInput : Fin (m + 1) → MvPolynomial U R := Fin.cons (X (v b)) y
    have inputProgram : Program U R withInput := py.input (v b)
    let withProduct : Fin (m + 2) → MvPolynomial U R :=
      Fin.cons (withInput k.succ * withInput 0) withInput
    have productProgram : Program U R withProduct := inputProgram.mul k.succ 0
    let withSum : Fin (m + 3) → MvPolynomial U R :=
      Fin.cons (C 1 * withProduct 0 + C 1 * withProduct j.succ.succ) withProduct
    have sumProgram : Program U R withSum := productProgram.lin 0 j.succ.succ 1 1
    refine ⟨m + 3, withSum, ?_, sumProgram, ?_, 0, ?_⟩
    · rw [Finset.card_insert_of_not_mem hb]
      omega
    · exact hxy.trans ((preserves_cons _ _).trans
        ((preserves_cons _ _).trans (preserves_cons _ _)))
    · simp only [withSum, withProduct, withInput, Fin.cons_zero, Fin.cons_succ,
        map_one, one_mul, hk, hi, hj, Finset.sum_insert hb]

end

/-- Add a layer of weighted sums to a straight-line arithmetic program. -/
theorem extend_layer {U R A B : Type} [Field R] [Fintype A] [Fintype B] {n : ℕ}
    {x : Fin n → MvPolynomial U R} (p : Program U R x) (w : A → MvPolynomial U R)
    (hw : ∀ a, ∃ i, x i = w a) (prev : A → B → A) (v : B → U) :
    ∃ (m : ℕ) (y : Fin m → MvPolynomial U R),
      m ≤ n + Fintype.card A * (1 + 3 * Fintype.card B) ∧ Program U R y ∧
        ∀ a, ∃ i, y i = ∑ b, w (prev a b) * X (v b) := by
  classical
  have layer (s : Finset A) :
      ∃ (m : ℕ) (y : Fin m → MvPolynomial U R),
        m ≤ n + s.card * (1 + 3 * Fintype.card B) ∧ Program U R y ∧ Preserves x y ∧
          ∀ a ∈ s, ∃ i, y i = ∑ b, w (prev a b) * X (v b) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨n, x, by simp, p, fun i => ⟨i, rfl⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨m, y, hm, py, hxy, hs⟩ := ih
      have hy (b : B) : ∃ i, y i = w (prev a b) := by
        obtain ⟨i, hi⟩ := hw (prev a b)
        obtain ⟨j, hj⟩ := hxy i
        exact ⟨j, hj.trans hi⟩
      obtain ⟨k, z, hk, pz, hyz, out, hout⟩ :=
        extend_sum py (fun b => w (prev a b)) hy v Finset.univ
      refine ⟨k, z, ?_, pz, hxy.trans hyz, ?_⟩
      · rw [Finset.card_insert_of_not_mem ha, Nat.add_mul, Nat.one_mul]
        rw [Finset.card_univ] at hk
        omega
      · intro a' ha'
        rcases Finset.mem_insert.mp ha' with rfl | ha'
        · exact ⟨out, hout⟩
        · obtain ⟨i, hi⟩ := hs a' ha'
          obtain ⟨j, hj⟩ := hyz i
          exact ⟨j, hj.trans hi⟩
  obtain ⟨m, y, hm, py, _, hs⟩ := layer Finset.univ
  exact ⟨m, y, by simpa using hm, py, fun a => hs a (Finset.mem_univ _)⟩

#print axioms Andreev.RowState.extend_layer

end Andreev.RowState
