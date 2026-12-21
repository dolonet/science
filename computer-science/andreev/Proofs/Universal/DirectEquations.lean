import TraceControls

namespace Andreev.Two

open DG29.TraceControls

variable {F K X Y D R : Type} [Field F] [Field K] [Algebra F K] {T : Finset K}

private noncomputable def directSample (n : ℕ) (u : K) : Poly K n →ₗ[F] K :=
  ((Polynomial.leval u).comp (Polynomial.degreeLT K n).subtype).restrictScalars F

/-- The first site readings and auxiliary checks on ordinary polynomial evaluations. -/
noncomputable def directEquations (S : RowSystem F K X Y D R T) (n : ℕ) :
    Poly K n →ₗ[F] (X ⊕ Y → F) :=
  LinearMap.pi fun
    | .inl x => (LinearMap.fst F F F).comp
        ((S.readings x).toLinearMap.comp (directSample n (S.siteAddress x)))
    | .inr y => (S.auxiliary y).comp (directSample n (S.auxAddress y))

theorem direct_first (S : RowSystem F K X Y D R T) (n : ℕ) (Z : Poly K n) (x : X) :
    directEquations S n Z (.inl x) = S.polyFirst Z.val x :=
  rfl

theorem direct_aux (S : RowSystem F K X Y D R T) (n : ℕ) (Z : Poly K n) (y : Y) :
    directEquations S n Z (.inr y) = S.polyAuxiliary Z.val y :=
  rfl

theorem direct_solution (S : RowSystem F K X Y D R T) {l : ℕ}
    {M : (X → F) →ₗ[F] (X → F)} (ht : S.TransferProperty l M) (v : X → F) :
    ∃ Z : Poly K l, S.polySecond Z.val = M v ∧
      ∀ W, directEquations S l W = Sum.elim v 0 ↔ W = Z := by
  obtain ⟨Z, haux, hfirst, hsecond, huniq⟩ := ht v
  refine ⟨Z, hsecond, fun W => ⟨?_, ?_⟩⟩
  · intro h
    apply huniq W
    · funext y
      rw [← direct_aux S l W y, h]
      rfl
    · funext x
      rw [← direct_first S l W x, h]
      rfl
  · rintro rfl
    funext row
    cases row with
    | inl x => simp only [direct_first, hfirst, Sum.elim_inl]
    | inr y => simp only [direct_aux, haux, Sum.elim_inr]

end Andreev.Two

#print axioms Andreev.Two.directEquations
#print axioms Andreev.Two.direct_first
#print axioms Andreev.Two.direct_aux
#print axioms Andreev.Two.direct_solution
