import JumpRank
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Trace.Jump

open Polynomial

/-- Any set of at most `D + 1` reading nodes admits arbitrary trace values. -/
theorem free_readings {K : Type} [Field K] [Fintype K] {p h D : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] {C M : K[X]}
    {T : Type} [Fintype T] [DecidableEq K]
    (x : T → K) (small : Fintype.card T ≤ D + 1)
    (nz : ∀ t, M.eval (x t) ≠ 0) (agree : ∀ t, C.eval (x t) = M.eval (x t))
    (onto : ∀ a : ZMod p, ∃ y : K, tr p h y = algebraMap (ZMod p) K a)
    (a : K → ZMod p) :
    ∃ P : Bounded K p D, ∀ i ∈ Finset.univ.image x,
      traceTests h D C M P i = algebraMap (ZMod p) K (a i) := by
  let nodes := Finset.univ.image x
  choose y hy using fun i : K => onto (a i)
  let values := fun i : K => y i * C.eval i ^ p / M.eval i
  let P := Lagrange.interpolate nodes id values
  have injective : Set.InjOn (id : K → K) nodes := fun _ _ _ _ eq => eq
  have card : nodes.card ≤ D + 1 := Finset.card_image_le.trans small
  have bounded : P ∈ degreeLT K (D + 1) := by
    apply mem_degreeLT.mpr
    exact (Lagrange.degree_interpolate_lt values injective).trans_le (WithBot.coe_le_coe.mpr card)
  refine ⟨⟨P, bounded⟩, ?_⟩
  intro i hi
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
  have hn := nz t
  have hc : C.eval (x t) ≠ 0 := (agree t).trans_ne hn
  have evaluation : P.eval (x t) = values (x t) :=
    Lagrange.eval_interpolate_at_node values injective hi
  rw [traceTests_apply]
  change tr p h (M.eval (x t) * P.eval (x t) / C.eval (x t) ^ p) = _
  rw [evaluation]
  change tr p h (M.eval (x t) * (y (x t) * C.eval (x t) ^ p / M.eval (x t)) /
    C.eval (x t) ^ p) = _
  rw [mul_comm (M.eval (x t)), div_mul_cancel₀ _ hn, mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]
  exact hy (x t)

#print axioms Andreev.Trace.Jump.free_readings

end Andreev.Trace.Jump
