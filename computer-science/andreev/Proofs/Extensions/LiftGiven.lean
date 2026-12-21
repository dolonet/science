import LiftDecide
import GivenPower
import ReadableTransport

namespace Andreev.Nonprime

open Andreev.Network Andreev.Bit DG285.Membership.FieldInput

/-- A nonprime budget gives a readable table over the prescribed field. -/
theorem Budget.given {p h s k n m : ℕ} [Fact p.Prime] {t : ℝ} (b : Budget p h s k t)
    (K : Type) [Field K] [Fintype K] (card : Fintype.card K = p^h)
    (c : RawCircuit n m) (hm : m ≤ s) : Nonempty (ReadableTable K k c.accepted) := by
  obtain ⟨f, irr, monic, degree, order, ⟨e⟩⟩ :=
    given_power K p h (lt_of_lt_of_le (by decide : 0 < 2) b.hh) card
  let i : FieldRequest :=
    { n := n, m := m, s := s, c := c, hs := b.hs, hm := hm, p := p
      f := f, monic := monic, irr := irr, k := k
      small := by rw [order, card]; exact b.fits
      below := by rw [order, card]; exact b.below }
  have bi : Budget i.p i.f.natDegree i.s i.k t := by
    change Budget p f.natDegree s k t
    rwa [degree]
  obtain ⟨w, _⟩ := FieldRequest.nonprime (fun _ : Unit => i) (fun _ => bi)
  exact (w ()).transport e

#print axioms Andreev.Nonprime.Budget.given

end Andreev.Nonprime
