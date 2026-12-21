import ArithmeticProgram

namespace Andreev.VNP

open MvPolynomial

private theorem shiftWitnesses {U R : Type} [Field R] {n m : ℕ}
    {x : Fin n → MvPolynomial U R} {y : Fin m → MvPolynomial U R}
    (h : ∀ i, ∃ (j : Fin m) (c : R), x i = C c + y j)
    (z : MvPolynomial U R) :
    ∀ i, ∃ (j : Fin (m + 1)) (c : R), x i = C c + Fin.cons (α := fun _ => MvPolynomial U R) z y j := by
  intro i
  obtain ⟨j, c, hj⟩ := h i
  exact ⟨j.succ, c, by simpa using hj⟩

private theorem consWitnesses {U R : Type} [Field R] {n m : ℕ}
    {x : Fin n → MvPolynomial U R} {y : Fin m → MvPolynomial U R}
    {z : MvPolynomial U R}
    (h : ∀ i, ∃ (j : Fin m) (c : R), x i = C c + y j)
    (hz : ∃ (j : Fin m) (c : R), z = C c + y j) :
    ∀ i, ∃ (j : Fin m) (c : R), Fin.cons (α := fun _ => MvPolynomial U R) z x i = C c + y j := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using hz
  · simpa using h k

/-- Split off each constant term using at most three nodes per original node. -/
theorem Program.normalize {U R : Type} [Field R] {n : ℕ}
    {x : Fin n → MvPolynomial U R} (h : Program U R x) :
    ∃ (m : ℕ) (y : Fin m → MvPolynomial U R),
      m ≤ 3 * n ∧ Positive U R y ∧
        ∀ i, ∃ (j : Fin m) (c : R), x i = C c + y j := by
  induction h with
  | start x =>
      exact ⟨0, x, by omega, .start x, fun i => Fin.elim0 i⟩
  | scalar _ c ih =>
      obtain ⟨m, y, hm, hy, hw⟩ := ih
      refine ⟨m + 1, _, by omega, hy.zero, consWitnesses (shiftWitnesses hw 0) ?_⟩
      exact ⟨0, c, by simp⟩
  | input _ v ih =>
      obtain ⟨m, y, hm, hy, hw⟩ := ih
      refine ⟨m + 1, _, by omega, hy.input v, consWitnesses (shiftWitnesses hw (X v)) ?_⟩
      exact ⟨0, 0, by simp⟩
  | lin _ i j a b ih =>
      obtain ⟨m, y, hm, hy, hw⟩ := ih
      obtain ⟨k, c, hk⟩ := hw i
      obtain ⟨l, d, hl⟩ := hw j
      refine ⟨m + 1, _, by omega, hy.lin k l a b, consWitnesses (shiftWitnesses hw _) ?_⟩
      refine ⟨0, a * c + b * d, ?_⟩
      rw [hk, hl, Fin.cons_zero, map_add, map_mul, map_mul]
      ring
  | @mul n x _ i j ih =>
      obtain ⟨m, y, hm, hy, hw⟩ := ih
      obtain ⟨k, c, hk⟩ := hw i
      obtain ⟨l, d, hl⟩ := hw j
      let z₁ : Fin (m + 1) → MvPolynomial U R := Fin.cons (y k * y l) y
      have h₁ : Positive U R z₁ := hy.mul k l
      let z₂ : Fin (m + 2) → MvPolynomial U R := Fin.cons (C d * z₁ k.succ + C c * z₁ l.succ) z₁
      have h₂ : Positive U R z₂ := h₁.lin k.succ l.succ d c
      let z₃ : Fin (m + 3) → MvPolynomial U R := Fin.cons (C 1 * z₂ (Fin.succ 0) + C 1 * z₂ 0) z₂
      have h₃ : Positive U R z₃ := h₂.lin (Fin.succ 0) 0 1 1
      have hw₁ : ∀ i, ∃ (j : Fin (m + 1)) (c : R), x i = C c + z₁ j :=
        shiftWitnesses hw _
      have hw₂ : ∀ i, ∃ (j : Fin (m + 2)) (c : R), x i = C c + z₂ j :=
        shiftWitnesses hw₁ _
      refine ⟨m + 3, z₃, by omega, h₃, consWitnesses (shiftWitnesses hw₂ _) ?_⟩
      refine ⟨0, c * d, ?_⟩
      rw [hk, hl, map_mul]
      simp only [z₃, z₂, z₁, Fin.cons_zero, Fin.cons_succ, map_one, one_mul]
      ring

#print axioms Andreev.VNP.Program.normalize

end Andreev.VNP
