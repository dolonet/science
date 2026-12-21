import ArithmeticProgram

namespace Andreev.VNP

open DG29.NW MvPolynomial

variable {U R : Type} [Field R]

/-- An extension preserves the old node values and records the output node. -/
private def Extends {m : ℕ} (x : Fin m → MvPolynomial U R) (n : ℕ)
    (f : MvPolynomial U R) : Prop :=
  ∃ (k : ℕ) (y : Fin k → MvPolynomial U R) (out : Fin k) (e : Fin m ↪ Fin k),
    k + 1 ≤ m + 2*n ∧ Program U R y ∧ y out = f ∧ ∀ i, y (e i) = x i

private theorem extend_leaf {m : ℕ} {x : Fin m → MvPolynomial U R}
    {f : MvPolynomial U R} (p : Program U R (Fin.cons f x)) : Extends x 1 f :=
  ⟨m + 1, Fin.cons f x, 0, Fin.succEmb m, by omega, p,
    Fin.cons_zero _ _, Fin.cons_succ _ _⟩

private theorem extend_binary {n₁ n₂ m : ℕ} {x : Fin m → MvPolynomial U R}
    {f g : MvPolynomial U R} (op : MvPolynomial U R → MvPolynomial U R → MvPolynomial U R)
    (gate : ∀ {k} {y : Fin k → MvPolynomial U R} (_ : Program U R y) (i j : Fin k),
      Program U R (Fin.cons (op (y i) (y j)) y)) (left : Extends x n₁ f)
    (right : ∀ {k} {y : Fin k → MvPolynomial U R}, Program U R y → Extends y n₂ g) :
    Extends x (n₁ + n₂) (op f g) := by
  obtain ⟨k, y, i, e, hk, py, hi, he⟩ := left
  obtain ⟨l, z, j, d, hl, pz, hj, hd⟩ := right py
  refine ⟨l + 1, _, 0, (e.trans d).trans (Fin.succEmb l), by omega,
    gate pz (d i) j, ?_, ?_⟩
  · rw [Fin.cons_zero, hd, hi, hj]
  · intro a
    change Fin.cons (α := fun _ => MvPolynomial U R) (op (z (d i)) (z j)) z (d (e a)).succ = x a
    rw [Fin.cons_succ, hd, he]

private theorem extend_tree {n : ℕ} {f : MvPolynomial U R} (h : Tree n f)
    {m : ℕ} {x : Fin m → MvPolynomial U R} (p : Program U R x) : Extends x n f := by
  induction h generalizing m with
  | scalar c => exact extend_leaf (p.scalar c)
  | var v => exact extend_leaf (p.input v)
  | add _ _ ih₁ ih₂ =>
    refine extend_binary (· + ·) (fun py i j => ?_) (ih₁ p) ih₂
    simpa only [map_one, one_mul] using py.lin i j 1 1
  | sub _ _ ih₁ ih₂ =>
    refine extend_binary (· - ·) (fun py i j => ?_) (ih₁ p) ih₂
    simpa only [map_one, map_neg, one_mul, neg_one_mul, sub_eq_add_neg] using py.lin i j 1 (-1)
  | mul _ _ ih₁ ih₂ =>
    exact extend_binary (· * ·) (fun py i j => py.mul i j) (ih₁ p) ih₂
  | le _ hnm ih =>
    obtain ⟨k, y, i, e, hk, py, he, hpreserve⟩ := ih p
    exact ⟨k, y, i, e, by omega, py, he, hpreserve⟩

theorem tree_program {U R : Type} [Field R] {n : ℕ} {f : MvPolynomial U R}
    (h : Tree n f) : CircuitSize (2*n) f := by
  obtain ⟨k, y, i, _, hk, py, he, _⟩ := extend_tree h (Program.start Fin.elim0)
  exact ⟨k, y, i, by omega, py, he⟩

#print axioms Andreev.VNP.tree_program

end Andreev.VNP
