import AffineTransfer
import OutsideRule

namespace Andreev.Two.Affine

open DG29.TraceControls

variable {F K X U J E D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype U] [Fintype J] [Fintype E] [Fintype D] [Fintype B]
  [DecidableEq X] [DecidableEq F] [CharP K 2]
  [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]

theorem affine_controls {m l : ℕ}
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    (x : X ↪ F) (a : U ↪ X) (ξ : F) (hξ : ξ ≠ 0) (h : Separate x ξ)
    (r : J → Reflection F) (e : E → F) (p : D ⊕ R ≃ X)
    (size : l = cost (Fintype.card J) (Fintype.card X) (Fintype.card U) (Fintype.card E))
    (room : 4*l ≤ 2 ^ m) :
    ∃ (T : Finset K) (Y : Type), Finite Y ∧ T.card = 2*l ∧
      ∀ (w : X → J → F) (b : U → E → F),
      (∀ f d, targetMap x a ξ r w e b f (p (.inl d)) = 0) →
      ∃ S : RowSystem F K X Y D R T, S.site = p ∧
      ∀ (coord : F ≃ₗ[Bit] (Fin m → Bit)) (π : B ↪ R × Fin m),
        Nonempty (ControlData S l hK (targetMap x a ξ r w e b) coord π) := by
  have sq : Fintype.card K = Fintype.card F ^ 2 := by rw [hF,hK,← pow_mul,mul_comm m]
  obtain ⟨T,Y,fy,ht,all⟩ :=
    affine_readings K sq x a ξ hξ h r e p size (by rwa [hF])
  letI := Fintype.ofFinite Y
  refine ⟨T,Y,fy,ht,?_⟩
  intro w b hd
  obtain ⟨S,he,hS⟩ := all w b
  refine ⟨S,he,fun coord π => control_data S ht ?_ hF hK _ ?_ hS coord π⟩
  · omega
  · rw [he]
    exact hd

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.affine_controls
