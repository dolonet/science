import CycleOrder

namespace Andreev.Cuts

open Andreev.Network

theorem cycle_window (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {q k : ℕ → ℕ} (card : ∀ i, Fintype.card (K i) = q i)
    (hk : ∀ i, k (q i) < q i) (h : FrequentCycles K q k) : DegreeWindow q k := by
  obtain ⟨a,ha,M,cycles⟩ := h
  obtain ⟨N,limit⟩ := tour_power ha
  have pos : 0 < 2*a := by linarith
  refine ⟨a,1/(2*a),ha,by positivity,(div_lt_iff pos).mpr (by linarith),
    max 3 (max M N),fun t ht => ?_⟩
  have three : 3 ≤ t := (le_max_left _ _).trans ht
  have eq : t - 2 + 2 = t := by omega
  obtain ⟨i,hi,proj⟩ := cycles (t-2) (by omega)
  have above : k (q i) < Fintype.card (K i) := by rw [card]; exact hk i
  have bound := cycle_order (t-2) (by omega) above proj
  rw [card,eq] at bound
  rw [eq] at hi
  exact ⟨i,bound.1,hi,limit t (q i) (k (q i)) (by omega) bound.1 (hk i) hi bound.2⟩

#print axioms cycle_window

end Andreev.Cuts
