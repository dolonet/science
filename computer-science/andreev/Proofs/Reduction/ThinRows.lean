import PassSample
import KeepSample

namespace Andreev.Network

/-- At the comparison cap 6n it is enough to reserve 64 n log q
extra rows. The sample is independent of every later switch setting. -/
theorem thin_rows {K E T : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    [Fintype T] [DecidableEq K] {k : ℕ} (ι : K →+* E) (y : T → K)
    (size : Fintype.card E ≤ Fintype.card K ^ 2)
    (pos : 0 < Fintype.card T) (hd : 6 * Fintype.card T ≤ k)
    (room : 64 * Fintype.card T * Nat.log 2 (Fintype.card K) + k ≤ Fintype.card K) :
    ∃ U : Finset K, TestRows ι (6 * Fintype.card T) U ∧
      (∀ t, y t ∈ U) ∧ k = Uᶜ.card + 6 * Fintype.card T := by
  obtain ⟨S,hs,ok⟩ := pass_sample ι (6 * Fintype.card T) size
  have bound : S.card ≤ 64 * Fintype.card T * Nat.log 2 (Fintype.card K) := by
    refine (hs.trans (sampleSize_le Fintype.one_lt_card)).trans ?_
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨U,sub,keep,eq⟩ := keep_sample y S hd (by omega)
  exact ⟨U,ok.mono sub,keep,eq⟩

#print axioms thin_rows

end Andreev.Network
