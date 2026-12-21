import TraceTable
import PaddedPlanes

namespace Andreev.Bit

open DG29.TraceControls FiniteDimensional

namespace TraceTable

variable {K W : Type} [Field K] [Algebra Bit K] {s k : ℕ}
  {U : (W → Bit) → (Fin s → Bool) → Prop} (t : TraceTable K W s k U)

/-- The two fibers of each switch partition the symbol field. -/
theorem plane_partition (j : W) :
    {y | t.plane j y = 0} ∪ {y | t.plane j y = 1} = (Set.univ : Set K) ∧
    Disjoint {y | t.plane j y = 0} {y | t.plane j y = 1} := by
  constructor
  · rw [Set.eq_univ_iff_forall]
    intro y
    change t.plane j y = 0 ∨ t.plane j y = 1
    generalize t.plane j y = b
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [Set.disjoint_left]
    intro y h0 h1
    exact zero_ne_one (h0.symm.trans h1)

/-- Over a field of order 4^m, each switch fiber is a translate of a
binary subspace of codimension one. -/
theorem plane_affine [Fintype K] {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m))
    (j : W) (b : Bit) :
    finrank Bit ↥(LinearMap.ker (t.plane j)) + 1 = 2 * m ∧
      ∃ z, ∀ y, t.plane j y = b ↔ y - z ∈ LinearMap.ker (t.plane j) := by
  letI : Module.Finite Bit K := ⟨⟨Finset.univ, by
    rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  have nK : finrank Bit K = 2 * m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa only [ZMod.card, hK] using (card_eq_pow_finrank (K := Bit) (V := K)).symm
  have hr := (t.plane j).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (t.onto j), finrank_top, finrank_self, nK, add_comm] at hr
  obtain ⟨z, hz⟩ := t.onto j b
  exact ⟨hr, ⟨z, fun y => by rw [LinearMap.mem_ker, map_sub, hz, sub_eq_zero]⟩⟩

end TraceTable

#print axioms Andreev.Bit.TraceTable.plane_partition
#print axioms Andreev.Bit.TraceTable.plane_affine

end Andreev.Bit
