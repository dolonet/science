import GridTheorem
import PaperRangeInput

namespace Andreev.Paper

open Andreev.Bit Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

namespace RangeCircuit

variable (i : RangeCircuit)

/-- The grid input is the circuit, polynomial basis, requested degree cap
and subfield order. The extension parameter and validity proofs add no tape symbols. -/
noncomputable def gridWord (P : ℕ) :=
  wordPair (circuitWord i.c) (wordPair (marks i.s)
    (wordPair (wordPair (marks i.p) (wordPair (marks i.h) (numericTable (lowerArray i.f))))
      (wordPair (marks i.q) (wordPair (marks i.k) (marks P)))))

def grid (P r : ℕ) (power : IsPrimePow P) (hr : 2 ≤ r)
    (order : i.q = P^(2*r)) (large : 8*(i.s-1) < P) (low : P*(i.s-1) ≤ i.k)
    (gap : 2*i.s*P-i.s^2+1 ≤ i.q-i.k) : GridInput :=
  { n := i.n, m := i.m, s := i.s, c := i.c, hs := i.hs, hm := i.hm,
    p := i.p, f := i.f, monic := i.monic, k := i.k, P := P, r := r,
    power := power, hr := hr, card := order, big := large, low := low, gap := gap }

theorem grid_word (P r : ℕ) (power : IsPrimePow P) (hr : 2 ≤ r)
    (order : i.q = P^(2*r)) (large : 8*(i.s-1) < P) (low : P*(i.s-1) ≤ i.k)
    (gap : 2*i.s*P-i.s^2+1 ≤ i.q-i.k) :
    (i.grid P r power hr order large low gap).word = i.gridWord P := rfl

end RangeCircuit

/-- The gap formula has its ordinary integer meaning on the grid range. -/
theorem grid_gap_nonnegative {s P : ℕ} (hs : 2 ≤ s) (large : 8*(s-1) < P) :
    s^2 ≤ 2*s*P := by
  have sp : s ≤ P := by omega
  calc
    s^2 = s*s := pow_two _
    _ ≤ s*P := Nat.mul_le_mul_left _ sp
    _ ≤ 2*s*P := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

/-- The grid table over the given field and uniform construction and maps
on the polynomial-basis input. Both singleton labels belong to that same table. -/
theorem theorem8 :
    (∀ {s n m k : ℕ}, 2 ≤ s → ∀ c : RawCircuit n m, m ≤ s →
      ∀ (K : Type) [Field K] [Fintype K] (P r : ℕ), IsPrimePow P → 2 ≤ r →
        Fintype.card K = P^(2*r) → 8*(s-1) < P → P*(s-1) ≤ k →
        2*s*P-s^2+1 ≤ Fintype.card K-k →
        ∃ a : ReadableTable K k c.accepted, ∀ i b, (a.symbols i b).card = 1) ∧
    ∃ w : ∀ i : GridInput, i.Table, GridInput.Cost w ∧
      ∀ i j b, ((w i).symbols j b).card = 1 :=
  grid_theorem

#print axioms theorem8
#print axioms RangeCircuit.grid_word

end Andreev.Paper
