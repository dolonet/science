import OtherSquares
import MatrixPlain

namespace Andreev.Lines

open Andreev.Bit Andreev.Network Andreev.Unroll

/-- Apply the matrix construction over the quadratic subfield tower. -/
theorem other_square_single_table {K : Type} [Field K] [Fintype K] {p a r s n m k : ℕ}
    [Fact p.Prime] (card : Fintype.card K = (p ^ a) ^ (2 * r))
    (C : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s)
    (fit : 2 * s ^ 2 ≤ (p ^ a) ^ r) (low : 2 * s ^ 2 ≤ k + 1)
    (gap : 2 * s ^ 2 + 1 ≤ (p ^ a) ^ (2 * r) - k) :
    ∃ T : ReadableTable K k C.accepted, ∀ j d, (T.symbols j d).card = 1 := by
  have hcard : Fintype.card K = p ^ ((a * r) * 2) := calc
    Fintype.card K = (p ^ a) ^ (2 * r) := card
    _ = _ := by
      rw [← pow_mul]
      congr 1
      ring
  exact MatrixGate.single_table (by decide : 2 ≤ 2) hcard C hs hm
    (by simpa only [pow_mul] using fit) low (by simpa only [card] using gap)

/-- The grid range also admits a readable matrix table with singleton lists. -/
theorem other_square_grid_single_table {K : Type} [Field K] [Fintype K]
    {p a r s n m k : ℕ} [Fact p.Prime] (card : Fintype.card K = (p ^ a) ^ (2 * r))
    (C : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s) (hr : 2 ≤ r)
    (hP : 8 * (s - 1) < p ^ a) (hk : p ^ a * (s - 1) ≤ k)
    (hg : 2 * s * p ^ a - s ^ 2 + 1 ≤ Fintype.card K - k) :
    ∃ T : ReadableTable K k C.accepted, ∀ j d, (T.symbols j d).card = 1 := by
  obtain ⟨fit, low, gap⟩ := other_square_grid hs hr hP hk (card ▸ hg)
  exact other_square_single_table card C hs hm fit low gap

/-- The large-base range also admits a readable matrix table with singleton lists. -/
theorem other_square_large_single_table {K : Type} [Field K] [Fintype K]
    {p a r s n m k : ℕ} [Fact p.Prime] (card : Fintype.card K = (p ^ a) ^ (2 * r))
    (C : RawCircuit n m) (hs : 2 ≤ s) (hm : m ≤ s) (hr : 3 ≤ r)
    (hP : 3 * (s + 1) ^ 2 ≤ p ^ a) (hk : 2 * s ^ 2 + 2 * s - 2 ≤ k)
    (hg : 3 * s ^ 2 + 3 * s - 2 ≤ Fintype.card K - k) :
    ∃ T : ReadableTable K k C.accepted, ∀ j d, (T.symbols j d).card = 1 := by
  obtain ⟨fit, low, gap⟩ := other_square_large hs hr hP hk (card ▸ hg)
  exact other_square_single_table card C hs hm fit low gap

end Andreev.Lines

#print axioms Andreev.Lines.other_square_single_table
#print axioms Andreev.Lines.other_square_grid_single_table
#print axioms Andreev.Lines.other_square_large_single_table
