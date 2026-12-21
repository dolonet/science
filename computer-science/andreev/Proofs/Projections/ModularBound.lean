import GateMajority
import RepeatRoom
import WindowRoom

namespace Andreev.Modular

open Andreev.Network

/-- Gate count for deciding graph existence on all cells of a finite field.
The same exponent and threshold work for every field and every cap in the window. -/
theorem modular_bound (p d : ℕ) [Fact p.Prime] {θ : ℝ} (pos : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ {K G : Type} [Field K] [Fintype K] [Fintype G] {k : ℕ} (c : Net p (K × K) G),
        let q := Fintype.card K
        N ≤ q → (q : ℝ)^θ ≤ min ((k : ℝ)+1) ((q : ℝ)-k) →
        c.depth ≤ d → c.Computes (ExistsGraph K k) →
        Real.exp ((q : ℝ)^η) ≤ Fintype.card G := by
  obtain ⟨r,hr,M,hM⟩ := window_room pos
  obtain ⟨η,hη,N,hN⟩ := repeat_room p d hr
  refine ⟨η,hη,max M N,?_⟩
  intro K G _ _ _ k c q hq gap hd ok
  have below : k < q := by
    have hpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from Fintype.card_pos)
    have h : 0 < (q : ℝ)-k := (Real.rpow_pos_of_pos hpos θ).trans_le (le_min_iff.mp gap).2
    exact_mod_cast sub_pos.mp h
  obtain ⟨l,u⟩ := max_le_iff.mp hq
  obtain ⟨t,ht,exp,m,room,fit⟩ := hN q u
  have card := finite_modular c hd ht below room (fit.trans (hM q k l gap)) ok
  have cr : (2 : ℝ)^t ≤ 4 * (Fintype.card G : ℝ) := by exact_mod_cast card
  linarith only [exp,cr]

#print axioms modular_bound

end Andreev.Modular
