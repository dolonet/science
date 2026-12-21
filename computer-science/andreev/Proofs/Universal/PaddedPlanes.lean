import SwitchLists
import OutsideRule
import Andreev.Padding

namespace Andreev.Two

open DG29.TraceControls FiniteDimensional

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}

namespace ControlData

variable {S : RowSystem F K X Y D R T} {hK : Fintype.card K = 2 ^ (2 * m)}
  {M : (X → F) →ₗ[F] (X → F)} {coord : F ≃ₗ[Bit] (Fin m → Bit)} {π : B ↪ R × Fin m}
  (c : ControlData S l hK M coord π)

theorem padded_planes [DecidableEq K] (Z : Finset K) (hd : Disjoint c.kept Z)
    (j : c.switches) :
    ∃ f : K →ₗ[Bit] Bit, Function.Surjective f ∧
      (∀ v, f v = symbolCheck hK T (c.switchAddress j)
        (v / (Andreev.rootProduct Z).eval (c.switchAddress j))) ∧
      (∀ P u v, v ∈ Andreev.paddedRow c.kept Z (c.lists P u) (c.switchAddress j) ↔
        f v = u j) ∧
      (∀ b, finrank Bit ↥(LinearMap.ker f) + 1 = 2 * m ∧
        ∃ z, ∀ t : K, f t = b ↔ t - z ∈ LinearMap.ker f) := by
  let scale := (Andreev.rootProduct Z).eval (c.switchAddress j)
  have hscale : scale ≠ 0 := fun h =>
    Finset.disjoint_left.mp hd (c.switch_kept j) ((Andreev.eval_rootProduct_eq_zero_iff _ _).mp h)
  let f := (symbolCheck hK T (c.switchAddress j)).comp (LinearMap.mulRight Bit scale⁻¹)
  have hformula (v : K) : f v = symbolCheck hK T (c.switchAddress j) (v / scale) := by
    rw [div_eq_mul_inv]
    rfl
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨z, hz⟩ := c.both j b
    refine ⟨scale * z, ?_⟩
    rw [hformula, mul_div_cancel_left₀ _ hscale]
    exact hz
  refine ⟨f, hs, hformula, ?_, ?_⟩
  · intro P u v
    rw [Andreev.paddedRow, if_pos (c.switch_kept j), hformula,
      ← c.mem_lists_switch P u j]
    change (∃ z, z ∈ c.lists P u (c.switchAddress j) ∧ scale * z = v) ↔ _
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [mul_div_cancel_left₀ _ hscale]
    · intro hv
      exact ⟨v / scale, hv, mul_div_cancel₀ _ hscale⟩
  · intro b
    letI : Module.Finite Bit K := ⟨⟨Finset.univ, by
      rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
    have nK : finrank Bit K = 2 * m := by
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      simpa only [ZMod.card, hK] using (card_eq_pow_finrank (K := Bit) (V := K)).symm
    have hr := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, nK, add_comm] at hr
    obtain ⟨z, hz⟩ := hs b
    exact ⟨hr, ⟨z, fun t => by rw [LinearMap.mem_ker, map_sub, hz, sub_eq_zero]⟩⟩

end ControlData

#print axioms ControlData.padded_planes

end Andreev.Two
