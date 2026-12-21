import PositiveTable
import PointField
import PointExponent

namespace Andreev.Cuts

open Andreev.Network Andreev.Bit

theorem verifier_room (K : Type) [Field K] [Fintype K] {s k : ℕ} (hs : 2 ≤ s)
    (hk : k < Fintype.card K)
    (room : (48504000000 : ℝ) * s ≤ pointBound (Fintype.card K) k) :
    RealizesAll K k s := by
  intro n m c hm
  obtain ⟨t⟩ := point_field hs c hm K hk room
  exact verifier_projection c t

theorem verifier_sufficient {α β : ℝ} (pos : 0 < β) (gap : β < α) (half : α ≤ 1/2) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [Fintype K] (k s : ℕ), k < Fintype.card K →
      B ≤ Fintype.card K → 2 ≤ s → (s : ℝ) ≤ (Fintype.card K : ℝ)^β →
      (Fintype.card K : ℝ)^α ≤ min ((k : ℝ)+1) ((Fintype.card K : ℝ)-k) →
      RealizesAll K k s := by
  obtain ⟨B,h⟩ := point_exponent pos gap half (by norm_num : (0 : ℝ) < 48504000000)
  refine ⟨B,?_⟩
  intro K _ _ k s hk hq hs budget margin
  apply verifier_room K hs hk
  exact (mul_le_mul_of_nonneg_left budget (by norm_num)).trans (h _ _ hq margin)

#print axioms verifier_room
#print axioms verifier_sufficient

end Andreev.Cuts
