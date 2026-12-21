import OddReadable
import NetworkDepth
import PlainZeros

namespace Andreev.OddPack

open Andreev.Network Andreev.Bit Andreev.Two

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {s p a n m k : ℕ} [Fact p.Prime] [CharP F p]

theorem circuit_inputs (C : RawCircuit n m) (hm : m ≤ s) : n ≤ s := by
  have inj : Function.Injective C.input := by
    intro i j e
    have h := C.input_node i
    rw [e,C.input_node j] at h
    cases h
    rfl
  exact Nat.le_trans (by simpa using Fintype.card_le_of_injective C.input inj) hm

theorem span_control (hs : 2 ≤ s) :
    spanSize s (networkDepth s) + 1 ≤ 1600000 * s := by
  have size := network_small hs
  unfold spanSize
  omega

theorem table_over (C : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s)
    (mode : a = 1 ∨ a = 2) (base : Fintype.card F = p^a)
    (card : Fintype.card K = Fintype.card F ^ 2)
    (room : 2^67 * s ≤ p^a) (low : 1600000 * s ≤ k)
    (gap : 1600000 * s ≤ Fintype.card K - k) :
    ∃ t : ReadableTable K k C.accepted, ∀ i b, (t.symbols i b).card = 1 := by
  classical
  have big := network_big s
  have wide : 2^65 * 2^networkDepth s ≤ p^a := by
    have := network_small hs
    omega
  obtain ⟨g⟩ := layout_exists mode base wide (by omega : s ≤ 2^networkDepth s)
  have size := span_control hs
  obtain ⟨T,Y,_,hT,S,_,ht⟩ := g.rows K card (by rw [base];omega)
  obtain ⟨Z,hd,hz⟩ := Andreev.Direct.plain_zeros (k := k) T hT (by omega) (by omega)
  obtain ⟨t,_,_,one,_⟩ := g.readable big C hm (circuit_inputs C hm) S ht Z hd hz
  exact ⟨t,fun i b => by rw [one,Finset.card_singleton]⟩

#print axioms circuit_inputs
#print axioms span_control
#print axioms table_over

end Andreev.OddPack
