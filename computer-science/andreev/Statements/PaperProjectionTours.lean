import DirectCycles

namespace Andreev.Paper

open DG29.NW DG285.Plane Andreev.Projection Andreev.Direct

/-- The parameter of a directed Hamiltonian-cycle polynomial is its vertex count. -/
abbrev TourSize := {M : ℕ // 2 ≤ M}

def TourSize.index (M : TourSize) : ℕ := M.val - 2

theorem TourSize.index_add_two (M : TourSize) : M.index + 2 = M.val :=
  Nat.sub_add_cancel M.property

/-- The minimum ranges over arbitrary scalar projections. The upper witness
at a power of four uses only variables, zero and one, for every vertex count. -/
theorem proposition4 (R : Type) [Field R] :
    ∃ Q : TourSize → ℕ,
      (∀ M, CycleOrderAt R M.index (Q M) ∧
        (∀ q, CycleOrderAt R M.index q → Q M ≤ q) ∧
        ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ Q M = p ^ e) ∧
      (∀ M, ∃ (m : ℕ) (K : Type) (_ : Field K) (_ : Fintype K),
        Fintype.card K = 4 ^ m ∧ Q M ≤ 4 ^ m ∧
        (4 : ℝ)^m ≤ 2^47 * (M.val : ℝ)^2 * (Real.logb 2 M.val)^5 ∧
        SimpleProjection R (nisanWigderson K R (johnson (Fintype.card K))) (HC R M.index)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ M : TourSize, N ≤ M.val →
        (2 - ε) * (M.val : ℝ)^2 * Real.logb 2 M.val ≤ (Q M : ℝ) ∧
        (Q M : ℝ) ≤ 2^47 * (M.val : ℝ)^2 * (Real.logb 2 M.val)^5 ∧
        (M.val : ℝ)^2 ≤ Q M ∧ (Q M : ℝ) ≤ (M.val : ℝ)^(2 + ε : ℝ) := by
  obtain ⟨Q, least, _⟩ := minimum_exists R
  refine ⟨fun M => Q M.index, ?_, ?_, ?_⟩
  · intro M
    have realizes := (least M.index).1
    obtain ⟨K, fld, ft, hcard, _⟩ := realizes
    obtain ⟨p, e, hp, he⟩ := FiniteField.card' K
    exact ⟨(least M.index).1, (least M.index).2, p, e, hp, e.pos, hcard.symm.trans he⟩
  · intro M
    obtain ⟨m, K, fld, ft, hcard, bound, project⟩ := direct_upper M.index
    have proj := project R
    have smallest := (least M.index).2 (4^m) ⟨K, fld, ft, hcard, simple_projection proj⟩
    exact ⟨m, K, fld, ft, hcard, smallest, by rwa [M.index_add_two] at bound, proj⟩
  · intro ε he
    obtain ⟨N, asymptotics⟩ := direct_cycles he
    refine ⟨N, fun M hm => ?_⟩
    have h := asymptotics M.index (by rwa [M.index_add_two]) R Q least
    rwa [M.index_add_two] at h

#print axioms Andreev.Paper.proposition4

end Andreev.Paper
