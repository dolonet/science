import TraceTests
import SortedTrace
import UniqueTimeline

namespace Andreev.Direct

theorem trace_sorting {F : Type} [Field F] [CharP F 2] {d M : ℕ} (e : Fin (M+1) ↪ F)
    (hd : 0 < d) (x : Position d → Fin (M+1)) (y z : ℕ → ℕ)
    (start : ∀ i, (x i).val = y i.val) (sorted : InOrder (2^d) false z) (f : Place d → F) :
    (rowAt f ⟨0,by omega⟩ = initialPacket e x ∧ passTrace e hd z f) ↔
      f = traceArray e hd x ∧ SameBag (2^d) y z := by
  rw [trace_tests,← and_assoc,unique_timeline]
  exact and_congr_right fun h => by rw [h]; exact sorted_trace e hd x y z start sorted

#print axioms trace_sorting

end Andreev.Direct
