import PaperMenuMaps

namespace Andreev.Bit.PaperGraph

open Andreev.Bit.PaperMenu

variable {I : Type} {s : I → Request} {r : ∀ i, (s i).Table}

private theorem lower (i : Request) : i.n + i.m ≤ i.scale ^ 2 := by
  rw [pow_two]
  exact (Nat.le_add_left _ _).trans (Nat.le_mul_self (i.q + i.N))

/-- The extra word costs two bits per edge, three bits per vertex,
or a tape of at most q² bits. The running time includes writing the result. -/
theorem Timed.cost (h : Timed s r) (cap : ∀ i, (s i).k < (s i).q) :
    Cost s r := by
  have length (i : I) : (s i).word.length ≤ 16 * (s i).scale^2 :=
    (s i).word_length_order_size (cap i).le
  refine ⟨h.writes.orderTime 16 length, h.selects.orderTime 18 ?_,
    (h.encodes cap).orderTime 19 ?_, (h.decodes cap).orderTime 17 ?_⟩
  · intro a
    simp only [wordPair_length, mask, bits, List.length_ofFn, Numbering.fin]
    have := length a.1
    have := lower (s a.1)
    omega
  · intro a
    simp only [wordPair_length, Request.colors, array, numericTable_length, Numbering.fin]
    have hc : colorNum.size = 3 := rfl
    rw [hc]
    have := length a.1.1
    have := lower (s a.1.1)
    omega
  · intro a
    simp only [wordPair_length, coeffs, bitTape_length]
    let i := s a.1.1
    have qle : i.q ≤ i.scale := Nat.le_add_right _ _
    have ht : (i.k + 1) * i.number.size ≤ i.scale ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul ((cap a.1.1).trans_le qle) qle
    exact (Nat.add_le_add (length a.1.1) ht).trans (by
      change 16 * i.scale ^ 2 + i.scale ^ 2 ≤ 17 * i.scale ^ 2
      omega)

/-- A single table serves all masks and both directions, including the
inverse at any fitting polynomial, for each request in the family. -/
def Supplies (s : I → Request) : Prop :=
  ∃ r : ∀ i, (s i).Table, (∀ i, Correct (r i)) ∧ Cost s r

theorem supplies (cap : ∀ i, (s i).k < (s i).q)
    (build : ∃ t : ∀ i, (s i).Table, Timed s t) : Supplies s := by
  obtain ⟨t,h⟩ := build
  exact ⟨t, fun i => correct (t i), h.cost cap⟩

#print axioms Timed.cost
#print axioms supplies

end Andreev.Bit.PaperGraph
