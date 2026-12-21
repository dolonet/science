import NearCut
import NearPad

namespace Andreev.NearTable

open Andreev.Cost Andreev.Cuts Andreev.Projection DG285.ProgramCost

/-- At one fixed cut only the coefficient state needs to be recorded.
Coverage of the switches and uniqueness of a solution are unnecessary. -/
theorem universal_gap {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {S : Finset K} {s k : ℕ} {T : Table S s} (hu : Universal T k) (hs : 3 ≤ s) :
    2 ^ ((s+1)/4) ≤ Fintype.card K ^ (Fintype.card K - k - 1) := by
  let j := (s+1)/4
  obtain ⟨u,test⟩ := equality_test hu (by dsimp [j]; omega : 1 ≤ j) (by dsimp [j]; omega)
  have ex (a : Fin j → Bool) : ∃ f : BoundedPolynomial K k,
      ProgramTableFits T u (pairWord a a) f := (test a a).mpr rfl
  choose f hf using ex
  have inj : Function.Injective (fun a => state k (prefixRows T j) (f a).val.eval) := by
    intro a b same
    have accept := table_mix (hf a) (hf b) same
    apply (test a b).mp
    rwa [show pairWord (s := s) a b = _ from funext (pair_mix a b)]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,j] using
    Fintype.card_le_of_injective _ inj

#print axioms Andreev.NearTable.universal_gap

end Andreev.NearTable
