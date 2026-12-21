import JumpDescend
import JumpScalar
import JumpInterpolate
import JumpSelect
import JumpRows

namespace Andreev.Trace.Jump
open Polynomial Andreev.Bit

variable {K T Y : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [AddCommGroup Y] [Module (ZMod p) Y]
  {h D k : ℕ} {x : T → K} {U : Submodule (ZMod p) (T → Y)}
  (d : Core p h D x U)

open FiniteDimensional

/-- Select a basis of trace tests which contains all prescribed reading sites. -/
theorem Core.chosen [Fintype T] [Fintype Y] (hq : Fintype.card K = p^h)
    (hh : 0 < h) (small : Fintype.card T ≤ D+1) :
    ∃ V : Finset K, (∀ t, x t ∈ V) ∧
      V.card + finrank (ZMod p) U = h*(D+1) ∧
      (∀ a : K → ZMod p, ∃ v : Bounded K p D,
        ∀ i ∈ V, traceTests h D d.C d.M v i = algebraMap (ZMod p) K (a i)) ∧
      ∀ P : K[X], P.natDegree ≤ D →
        (Pass p h d.C (d.M * P) ↔ ∀ z ∈ V, P.eval z ∈ linearAllowed p h d.C d.M z) := by
  classical
  let coefficients : Bounded K p D ≃ (Fin (D+1) → K) := (degreeLTEquiv K (D+1)).toEquiv
  letI : Fintype (Bounded K p D) := Fintype.ofEquiv _ coefficients.symm
  obtain ⟨fixed,onto⟩ := trace_onto (p := p) hq hh
  obtain ⟨L,eq,rank⟩ := descend_tests (D := D) d.C d.M fixed
  have free (a : K → ZMod p) : ∃ v, ∀ i ∈ Finset.univ.image x, L v i = a i := by
    obtain ⟨v,hv⟩ := free_readings x small d.nz d.agree onto a
    exact ⟨v,fun i hi => (algebraMap (ZMod p) K).injective ((eq v i).trans (hv i hi))⟩
  obtain ⟨V,rows,card,surj,test⟩ := extend_rows L _ free
  refine ⟨V,fun t => rows (Finset.mem_image_of_mem x (Finset.mem_univ _)),?_,?_,?_⟩
  · rw [card,rank,d.rank hq]
  · intro a
    obtain ⟨v,hv⟩ := surj a
    exact ⟨v,fun i hi => (eq v i).symm.trans (congrArg _ (hv i hi))⟩
  intro P hp
  refine ⟨fun pass z _ hz => by simpa only [eval_mul] using pass z hz,?_⟩
  intro ok
  let v : Bounded K p D := ⟨P,by
    change P ∈ degreeLT K (D+1)
    rw [degreeLT_succ_eq_degreeLE,mem_degreeLE]
    exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp)⟩
  have zero : L v = 0 := by
    apply test
    intro i hi
    apply (algebraMap (ZMod p) K).injective
    rw [eq,map_zero]
    by_cases hz : d.C.eval i = 0
    · exact traceTests_at_root v i hz
    · rw [traceTests_apply]
      exact ok i hi hz
  apply (mem_ker_traceTests v).mp
  rw [LinearMap.mem_ker]
  funext i
  rw [← eq,zero,Pi.zero_apply,map_zero,Pi.zero_apply]

#print axioms Andreev.Trace.Jump.Core.chosen

end Andreev.Trace.Jump
