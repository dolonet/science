import OrbitSpan

namespace Andreev.Subfield

open Matrix

variable {F K J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype J] {r : ℕ} (q : Extension F K r)

theorem Extension.fixed_solution (M : Matrix J J K)
    (h : LinearIndependent K (fun j i => M i j))
    (hm : ∀ i j, q.σ (M i j) = M i j) (c : J → K) (hc : ∀ i, q.σ (c i) = c i) :
    ∃ l : J → K, (∀ j, q.σ (l j) = l j) ∧ ∀ z, M *ᵥ z = c ↔ z = l := by
  have inj := Matrix.mulVec_injective_iff.mpr h
  obtain ⟨l, hl⟩ := Finite.surjective_of_injective inj c
  have mapped : M *ᵥ (fun j => q.σ (l j)) = c := by
    funext i
    have entry := congrArg (fun v => q.σ (v i)) hl
    simpa [Matrix.mulVec, dotProduct, map_sum, _root_.map_mul, hm, hc] using entry
  refine ⟨l, fun j => congrFun (inj (mapped.trans hl.symm)) j, fun z => ?_⟩
  exact ⟨fun hz => inj (hz.trans hl.symm), fun hz => hz.symm ▸ hl⟩

#print axioms Extension.fixed_solution

end Andreev.Subfield
