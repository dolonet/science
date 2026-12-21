import GridBasis
import GridUnion
import Reduction

namespace Andreev.Lines

open DG285.Plane

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
  {s k : ℕ}

structure KeptGrid (t : Tower F K) (z : Scheme F s) (k : ℕ) where
  U : Finset K
  Z : Finset K
  valid : GridRows t z U
  disjoint : Disjoint U Z
  card : Z.card + D F s = k

/-- Fill the degree gap with zeros outside the two sets of lines and
the extra interpolation tests. -/
theorem grid_retain (t : Tower F K) (z : Scheme F s)
    (hs : 2 ≤ s) (big : 8*(s-1) < Fintype.card F)
    (low : Fintype.card F * (s-1) ≤ k)
    (gap : 2*s*Fintype.card F-s^2+1 ≤ Fintype.card K-k) : Nonempty (KeptGrid t z k) := by
  classical
  obtain ⟨le, room, _⟩ := grid_budget hs big (card_selectedLines t z) low gap
  obtain ⟨A, sub, count⟩ := Finset.le_card_iff_exists_subset_card.mp le
  let a := fun i : A => (i : K)
  obtain ⟨n,b,ind,span⟩ := grid_basis t a
  let U := selectedLines t z ∪ Finset.univ.image (fun i => addr t (b i))
  have card : Fintype.card A = D F s + 1 := (Fintype.card_coe A).trans count
  obtain ⟨valid, size⟩ :=
    grid_union t z a Subtype.val_injective card (fun i => sub i.property) b ind span
  have bound : U.card ≤ (selectedLines t z).card + (D F s+1) := size
  have enough : k-D F s ≤ Uᶜ.card := by
    rw [Finset.card_compl]
    unfold D at *
    omega
  obtain ⟨Z,hz,sz⟩ := Finset.le_card_iff_exists_subset_card.mp enough
  exact ⟨⟨U, Z, valid, Finset.disjoint_left.mpr
    (fun _ hu hx => Finset.mem_compl.mp (hz hx) hu), by rw [sz]; exact Nat.sub_add_cancel low⟩⟩

#print axioms KeptGrid
#print axioms grid_retain

end Andreev.Lines
