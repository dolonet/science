import CityBag
import CityRoute

namespace Andreev.Direct

theorem tour_trace {F : Type} [Field F] [CharP F 2] {d M : ℕ} (e : Fin (M+1) ↪ F)
    (hd : 0 < d) (size : M ≤ 2^d) (p : Route d M) (v : Fin M → Fin M) (f : Place d → F) :
    (rowAt f ⟨0,by omega⟩ = initialPacket e (cityWord p.path v) ∧
      passTrace e hd (cityTarget d M) f) ↔
      f = traceArray e hd (cityWord p.path v) ∧ Function.Bijective v := by
  rw [trace_sorting e hd _ (asNat (cityWord p.path v)) _ (fun i => (as_nat_at _ i).symm)
    (city_sorted d M), city_bag size]

#print axioms tour_trace

end Andreev.Direct
