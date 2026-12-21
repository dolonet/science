import FixedFactor
import FixedInputs

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

/-- At fixed characteristic a factor p in the pointwise hypothesis suffices
for deterministic construction on the ordinary input words. -/
theorem deterministic_pointwise (u : UniversalFamily) :
    (∀ {I : Type} (s : I → WideInput), (∀ i, (s i).Canonical) →
      (∀ i, 2 ≤ (s i).a.f.natDegree) →
      (∀ i, ((s i).a.p : ℝ) * (48504000000 * ((s i).a.s : ℝ)) ≤
        pointBound (Q (s i).a.f) (s i).cap) →
      ∃ w : ∀ i, (s i).Table, WideInput.Cost (fun i => (s i).raw) s w) ∧
    (∀ {I : Type} (s : I → WideFamily u), (∀ i, 2 ≤ (s i).f.natDegree) →
      (∀ i, ((s i).p : ℝ) * ((u.constant : ℝ) * programScale (s i).size) ≤
        pointBound (Q (s i).f) (s i).k) →
      ∃ w : ∀ i, (s i).Table, WideFamily.Cost (fun i => (s i).word) s w) := by
  constructor
  · intro I s can hh room
    have margin (i : I) := point_to_fixed (s i).a.hp.out.two_le (hh i)
      (by positivity : 0 ≤ (48504000000 : ℝ) * (s i).a.s) (room i)
    obtain ⟨w,_,cost⟩ := fixed_single s can hh margin
    exact ⟨w,cost⟩
  · intro I s hh room
    exact fixed_family s hh fun i => point_to_fixed (s i).hp.out.two_le (hh i)
      (mul_nonneg (Nat.cast_nonneg u.constant) (programScale_nonneg (s i).size)) (room i)

#print axioms deterministic_pointwise

end Andreev.Bit
