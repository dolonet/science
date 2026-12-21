import ParityCount
import ParityCircuit
import ParityGrowth
import WitnessRows

namespace Andreev.Modular

open Andreev.Network DG285.Plane

variable {K : Type} [Field K] [Fintype K] {n m k g : ℕ}

def Answers (T : K × K → Literal m) (k : ℕ) (h : m ≤ n) (c : RawCircuit n g) :=
  ∀ z, ExistsGraph K k (fun u => look z (T u)) ↔ ∃ x, c.accepted x ∧ Extends h z x

theorem answers_all (T : K × K → Literal n) (k : ℕ) (c : RawCircuit n g) :
    Answers T k le_rfl c ↔
      ∀ z, ExistsGraph K k (fun u => look z (T u)) ↔ c.accepted z := by
  apply forall_congr'
  intro z
  refine iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨x,hx,e⟩
    have hz : x = z := funext e
    rwa [← hz]
  · exact fun hz => ⟨z,hz,fun _ => rfl⟩

theorem parity_order {s : ℕ} (hs : 64 ≤ s) :
    ∃ n g : ℕ, g ≤ s ∧ ∃ c : RawCircuit n g,
      ∀ {K : Type} [Field K] [Fintype K] (T : K × K → Literal n) (H : ℕ),
      1 ≤ H → Copies T H → Answers T (johnson (Fintype.card K)) le_rfl c →
      (s : ℝ)^2 * Real.logb 2 s <
        32 * Fintype.card K * (Real.logb 2 ((2:ℝ) * H))^2 := by
  let n := s/2-1
  have hn : n+1 = s/2 := by dsimp [n]; omega
  obtain ⟨c,hc⟩ := parity_circuit (n+1) (by omega)
  refine ⟨_,_,by omega,c,?_⟩
  intro K _ _ T H pos copies ok
  have test : TestsEven T (johnson (Fintype.card K)) :=
    fun z => ((answers_all T _ c).mp ok z).trans (hc z)
  have size := parity_count test pos copies
  obtain ⟨_,row,hr,_⟩ := even_choice test
  let z : EvenInput (n+1) := ⟨fun _ => false, by simp [flag]⟩
  have hq : n+1 ≤ Fintype.card K := by
    simpa using Fintype.card_le_of_injective (row z) (hr z)
  exact parity_growth hs pos hn hq size

#print axioms answers_all
#print axioms parity_order

end Andreev.Modular
