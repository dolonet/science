import BitonicWords
import ShortRun
import LongRun

namespace Andreev.Direct

theorem circular_step {n : ℕ} (hn : 0 < n) {P : ℕ → Prop} (h : Circular (2*n) P) :
    Circular n (fun i => P i ∧ P (i+n)) ∧ Circular n (fun i => P i ∨ P (i+n)) ∧
    ∀ i j, i < n → j < n → P i ∧ P (i+n) → P j ∨ P (j+n) := by
  obtain ⟨a,b,ha,hab,hb,hit⟩ := h
  rcases le_total b (a+n) with short | long
  · obtain ⟨empty,hc⟩ := short_run hn ha hab short P hit
    exact ⟨circular_false hn _ empty,hc,fun i _ hi _ low => (empty i hi low).elim⟩
  · obtain ⟨full,hc⟩ := long_run hn ha long hb P hit
    exact ⟨hc,circular_true hn _ full,fun _ j _ hj _ => full j hj⟩

theorem bitonic_step {n : ℕ} (hn : 0 < n) {x : ℕ → ℕ} (h : Bitonic (2*n) x) :
    Bitonic n (lows n x) ∧ Bitonic n (highs n x) ∧
      ∀ i j, i < n → j < n → lows n x i ≤ highs n x j := by
  refine ⟨fun t => ?_, fun t => ?_,fun i j hi hj => ?_⟩
  · simpa only [lows, le_min_iff] using (circular_step hn (h t)).1
  · simpa only [highs, le_max_iff] using (circular_step hn (h t)).2.1
  · have le := (circular_step hn (h (lows n x i))).2.2 i j hi hj
      ⟨min_le_left _ _,min_le_right _ _⟩
    exact le_max_iff.mpr le

#print axioms circular_step
#print axioms bitonic_step

end Andreev.Direct
