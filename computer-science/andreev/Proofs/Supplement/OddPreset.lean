import OddTower
import OddBounds
import SingleCatalogue

namespace Andreev.OddPack

open Andreev.Network Andreev.Bit Andreev.Cost

variable {K : Type} [Field K] [Fintype K] {p a k s n m : ℕ} [Fact p.Prime]

theorem single_table (mode : a = 1 ∨ a = 2) (card : Fintype.card K = p^(a*2))
    (C : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s)
    (room : 2^67 * s ≤ p^a) (low : 1600000 * s ≤ k)
    (gap : 1600000 * s ≤ Fintype.card K - k) :
    ∃ t : ReadableTable K k C.accepted, ∀ i b, (t.symbols i b).card = 1 := by
  obtain ⟨b,_,hF⟩ := tower_of_order card
  letI := b
  letI : CharP (GaloisField p a) p := prime_char_of_order hF
  exact table_over C hs hm mode hF (by rw [hF,card,pow_mul]) room low gap

theorem common_table (mode : a = 1 ∨ a = 2) (card : Fintype.card K = p^(a*2))
    (u : UniversalFamily) (r : CircuitSize)
    (room : 2^67 * (u.factor * (r.val * (Nat.log 2 r.val + 1))) ≤ p^a)
    (low : 1600000 * (u.factor * (r.val * (Nat.log 2 r.val + 1))) ≤ k)
    (gap : 1600000 * (u.factor * (r.val * (Nat.log 2 r.val + 1))) ≤ Fintype.card K - k) :
    ∃ t : Catalogue K k r.val (programCount r) u.linear, t.SingleData ∧ t.SingleSwitches := by
  have large := (r.property.trans (u.lower r)).trans (u.size r)
  obtain ⟨t,one⟩ := single_table mode card (u.circuit r) large (u.size r) room low gap
  exact single_catalogue u r t one

#print axioms single_table
#print axioms common_table

end Andreev.OddPack
