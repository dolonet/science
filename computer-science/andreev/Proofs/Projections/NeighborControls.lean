import ControlData

namespace Andreev.Two

open DG29.TraceControls FiniteDimensional

variable {F K X J D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [Fintype D] [Fintype B] [DecidableEq F]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m : ℕ}

theorem bit_coordinates (hF : Fintype.card F = 2 ^ m) :
    Nonempty (F ≃ₗ[Bit] (Fin m → Bit)) := by
  letI : Module.Finite Bit F := by
    refine ⟨⟨Finset.univ, ?_⟩⟩
    rw [Finset.coe_univ, Submodule.span_univ]
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin]
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  simpa only [ZMod.card,hF] using (card_eq_pow_finrank (K := Bit) (V := F)).symm

/-- All the weights subject to the data-row condition can use the same addresses.
The program shift and choice of external checks may depend on the weights. -/
theorem neighbor_controls
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    (x : X ↪ Option F) (r : J → Reflection F) (e : D ⊕ R ≃ X)
    (room : 4 * lengthBound (Fintype.card J) (Fintype.card X) ≤ 2 ^ m) :
    ∃ (T : Finset K) (Y : Type), Finite Y ∧
      T.card = 2 * lengthBound (Fintype.card J) (Fintype.card X) ∧
      ∀ w : X → J → F, (∀ a d, neighbors x r w a (e (.inl d)) = 0) →
      ∃ S : RowSystem F K X Y D R T, S.site = e ∧
      ∀ (coord : F ≃ₗ[Bit] (Fin m → Bit)) (π : B ↪ R × Fin m),
        Nonempty (ControlData S (lengthBound (Fintype.card J) (Fintype.card X))
          hK (neighbors x r w) coord π) := by
  have sq : Fintype.card K = Fintype.card F ^ 2 := by rw [hF,hK,← pow_mul,mul_comm m]
  obtain ⟨T,Y,fy,ht,all⟩ := two_readings K sq x r e (hF.symm ▸ room)
  refine ⟨T,Y,fy,ht,?_⟩
  intro w hd
  obtain ⟨S,he,h⟩ := all w
  letI := Fintype.ofFinite Y
  refine ⟨S,he,fun coord π => control_data S ht ?_ hF hK _ ?_ h coord π⟩
  · omega
  · rw [he]
    exact hd

#print axioms bit_coordinates
#print axioms neighbor_controls

end Andreev.Two
