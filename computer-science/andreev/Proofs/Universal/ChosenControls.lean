import ControlData
import FixedFiber

namespace Andreev.Two

open DG29.TraceControls
open Polynomial FiniteDimensional

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}

-- Adapted from DG29.TraceControls.constraint_ker_dim in TraceControls.lean.
private theorem constraintKerDim (S : RowSystem F K X Y D R T)
    (hT : T.card = 2 * l) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) :
    finrank Bit ↥(LinearMap.ker (S.constraints (3 * l))) = (4 * l - Fintype.card D) * m := by
  classical
  letI : Module.Finite Bit K := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  let p := (degreeLTEquiv K (3 * l)).restrictScalars Bit
  letI : Module.Finite Bit (Poly K (3 * l)) := Module.Finite.equiv p.symm
  have nF : finrank Bit F = m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, hF] using (card_eq_pow_finrank (K := Bit) (V := F)).symm
  have nK : finrank Bit K = 2 * m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, hK] using (card_eq_pow_finrank (K := Bit) (V := K)).symm
  have hp : finrank Bit (Poly K (3 * l)) = (3 * l) * (2 * m) := by
    rw [p.finrank_eq, finrank_pi_fintype]
    simp [nK]
  have hxy : Fintype.card X + Fintype.card Y = 2 * l := by
    simpa only [Fintype.card_sum, Fintype.card_coe, hT] using Fintype.card_congr S.address
  let constraints := S.constraints (3 * l)
  have he := constraints.finrank_range_add_finrank_ker
  have hr : LinearMap.range constraints = ⊤ :=
    LinearMap.range_eq_top.mpr (S.constraints_surj (3 * l) (by omega))
  rw [hr, finrank_top, finrank_prod, finrank_prod, finrank_pi_fintype, finrank_pi_fintype,
    finrank_pi_fintype, hp] at he
  simp only [nF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  have hd : Fintype.card D ≤ 2 * l := by
    have dX := Fintype.card_le_of_injective (fun d : D => S.site (.inl d))
      (fun _ _ h => Sum.inl.inj (S.site.injective h))
    omega
  have he' : (2 * l + Fintype.card D) * m +
      finrank Bit ↥(LinearMap.ker constraints) = 6 * l * m := by
    calc
      _ = Fintype.card X * m + (Fintype.card Y * m + Fintype.card D * m) +
          finrank Bit ↥(LinearMap.ker constraints) := by rw [← hxy]; ring
      _ = 3 * l * (2 * m) := he
      _ = _ := by ring
  change finrank Bit ↥(LinearMap.ker constraints) = _
  have hsum : (2 * l + Fintype.card D) + (4 * l - Fintype.card D) = 6 * l := by omega
  have hmul := congrArg (fun z : ℕ => z * m) hsum
  dsimp only at hmul
  rw [add_mul] at hmul
  omega

/-- Control data with prescribed check addresses, switches, and shift. -/
noncomputable def chosenControls (S : RowSystem F K X Y D R T)
    (hT : T.card = 2 * l) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m))
    (M : (X → F) →ₗ[F] (X → F)) (hdata : ∀ a d, M a (S.site (.inl d)) = 0)
    (htransfer : S.TransferProperty l M) (coord : F ≃ₗ[Bit] (Fin m → Bit))
    (π : B ↪ R × Fin m) (I : Set (Outside T)) (J : Set I)
    (e : ↥(LinearMap.ker (S.constraints (3 * l))) ≃ₗ[Bit] (I → Bit))
    (Φ : (J → Bit) ≃ₗ[Bit] (B → Bit))
    (he : ∀ w i, e w i = check hK l T i.val.val w.val)
    (hΦ : ∀ u, S.readout (3 * l) coord π (e.symm (zeroExtend J u)).val = Φ u)
    (hi : Nat.card I = finrank Bit ↥(LinearMap.ker (S.constraints (3 * l))))
    (hj : Nat.card J = Fintype.card B) :
    ControlData S l hK M coord π := by
  -- Use the lifted transfer polynomial as in DG29.TraceControls.independentControls.
  let Z := fun a => Classical.choose (htransfer a)
  let base := fun a => liftPolynomial T hT (Z a)
  have hbase (a : X → F) (i : Outside T) : check hK l T i.val (base a) = 0 :=
    lift_checks hK T hT (Z a) i.property
  have baseProps (a : X → F) : S.constraints (3 * l) (base a) = (a, 0, 0) ∧
      S.readout (3 * l) coord π (base a) =
        fun j => coord (M a (S.site (.inr (π j).1))) (π j).2 := by
    obtain ⟨hf, hc, ha⟩ := S.lift_readings hT (Z a)
    obtain ⟨ha', hf', hc', _⟩ := Classical.choose_spec (htransfer a)
    change S.polyAuxiliary (Z a).val = 0 at ha'
    change S.polyFirst (Z a).val = a at hf'
    change S.polySecond (Z a).val = M a at hc'
    rw [ha'] at ha
    rw [hf'] at hf
    rw [hc'] at hc
    refine ⟨Prod.ext hf (Prod.ext ha ?_), ?_⟩
    · funext d
      change S.data (3 * l) (base a) d = 0
      rw [RowSystem.data_apply, hc, hdata]
    · funext j
      rw [RowSystem.readout_apply, hc]
  have fiber (a : X → F) (u : J → Bit) :=
    fixedFiber (S.constraints (3 * l)) (fun v : Outside T => check hK l T v.val)
      (S.readout (3 * l) coord π) e Φ he hΦ (base a) (hbase a) u
  refine ⟨hT, htransfer, hdata, I, J, Φ, hi.trans (constraintKerDim S hT hF hK),
    hj, ?_, ?_, ?_⟩
  · intro a u
    simpa only [(baseProps a).1] using (fiber a u).1
  · intro j b
    obtain ⟨U, hU, _⟩ := (fiber 0 (fun _ => b)).1
    exact ⟨U.val.eval j.val.val.val, (hU.2 j.val).trans (zeroExtend_on _ j)⟩
  · intro a u U hU hcheck
    simpa only [(baseProps a).2] using
      (fiber a u).2 U (hU.trans (baseProps a).1.symm) hcheck

#print axioms Andreev.Two.chosenControls

end Andreev.Two
