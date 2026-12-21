import CharacteristicFamily
import HighGraph

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

theorem high_family_scale (u : UniversalFamily) (s : CircuitSize) {q : ℕ} (hq : 2 ≤ q) :
    (194016000000 : ℝ) * u.gates s * Real.logb 2 q ≤
      4 * (u.constant : ℝ) * programScale s * Real.logb 2 q := by
  calc
    _ = 4 * ((48504000000 : ℝ) * u.gates s * Real.logb 2 q) := by ring
    _ ≤ 4 * ((u.constant : ℝ) * programScale s * Real.logb 2 q) :=
      mul_le_mul_of_nonneg_left (fixed_scale u s hq) (by norm_num)
    _ = _ := by ring

theorem high_family {u : UniversalFamily} {I : Type} (s : I → WideFamily u)
    (bound : ∀ i, 4 * (u.constant : ℝ) * programScale (s i).size * Real.logb 2 (Q (s i).f) ≤
      highMargin (Q (s i).f) (s i).k) :
    ∃ w : ∀ i, (s i).Table, WideFamily.Cost (fun i => (s i).word) s w := by
  apply WideFamily.built_cost s
  apply WideInput.high_graph (fun i => (s i).setup)
  intro i
  have order : 2 ≤ Q (s i).f :=
    (s i).size.property.trans ((Nat.le_add_left _ _).trans (s i).inputs)
  exact (high_family_scale u (s i).size order).trans (bound i)

end Andreev.Bit

#print axioms Andreev.Bit.high_family_scale
#print axioms Andreev.Bit.high_family
