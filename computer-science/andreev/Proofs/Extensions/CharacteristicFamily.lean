import Pointwise
import FixedRoom
import FixedGraph

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

theorem fixed_scale (u : UniversalFamily) (s : CircuitSize) {q : ℕ} (hq : 2 ≤ q) :
    (48504000000 : ℝ) * u.gates s * Real.logb 2 q ≤
      (u.constant : ℝ) * programScale s * Real.logb 2 q := by
  have hqReal : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  apply mul_le_mul_of_nonneg_right _ (Real.logb_nonneg (by norm_num) hqReal)
  simpa only [UniversalFamily.constant, programScale, Nat.cast_mul, Nat.cast_ofNat]
    using point_family u s

theorem fixed_family {u : UniversalFamily} {I : Type} (s : I → WideFamily u)
    (hh : ∀ i, 2 ≤ (s i).f.natDegree)
    (bound : ∀ i, (u.constant : ℝ) * programScale (s i).size * Real.logb 2 (Q (s i).f) ≤
      fixedMargin (s i).p (s i).f.natDegree (s i).k) :
    ∃ w : ∀ i, (s i).Table, WideFamily.Cost (fun i => (s i).word) s w := by
  apply WideFamily.built_cost s
  apply WideInput.fixed_graph (fun i => (s i).setup) (fun _ => rfl) hh
  intro i
  have order : 2 ≤ Q (s i).f :=
    (s i).size.property.trans ((Nat.le_add_left _ _).trans (s i).inputs)
  exact (fixed_scale u (s i).size order).trans (bound i)

end Andreev.Bit

#print axioms Andreev.Bit.fixed_scale
#print axioms Andreev.Bit.fixed_family
