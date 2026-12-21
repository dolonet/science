import ColorBoth
import ColorCoordinates

namespace Andreev.Bit

open Andreev.Network Polynomial DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {H : ∀ i, Graph (V i) (E i) (D i)}
  {p k L : I → ℕ} [∀ i, Fact (p i).Prime] {f : ∀ i, Polynomial (ZMod (p i))}
  [∀ i, Fact (Irreducible (f i))]

/-- Supply only the given field and graph. The square extension, the choice
of arithmetic method, the layout and the two lists per edge are uniform. -/
theorem GraphTime.allComparisons (g : GraphTime x v e d H)
    (monic : ∀ i, (f i).Monic)
    (base : WordTime x (fun i => marks (p i)))
    (degree : WordTime x (fun i => marks (f i).natDegree))
    (lower : WordTime x (fun i => numericTable (lowerArray (f i))))
    (order : WordTime x (fun i => marks (Q (f i))))
    (cap : WordTime x (fun i => marks (k i)))
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Q (f i) ≤ 2 ^ L i)
    (margin : ∀ i, let b := routeScale (Fintype.card (V i)) (Fintype.card (E i)) (L i)
      b^2 ≤ Q (f i) ∧ 4*b ≤ k i ∧ k i ≤ Q (f i) / 3) :
    ∃ r : ∀ i, GraphTable (watchGraph (H i)) (AdjoinRoot (f i)) (k i),
      GraphTableTime x v (fun i => watchNum (v i) (e i))
        (fun i => Numbering.ofEquiv (index (f i) (monic i))) r := by
  classical
  letI : ∀ i, Fintype (AdjoinRoot (f i)) := fun i => residueFintype (f i) (monic i)
  letI : ∀ i, CharP (AdjoinRoot (f i)) (p i) := fun i =>
    charP_of_injective_algebraMap' (ZMod (p i)) (AdjoinRoot (f i)) (p i)
  have field := extension_field_time monic base degree lower order
  have coord := colorCoordinates monic base degree order
  have card (i : I) := card_residue (f i) (monic i)
  obtain ⟨Y,fieldY,finY,y,ι,ext,embed,sq⟩ :=
    colorSquare monic (PolyCost.ofMonic monic base degree lower) base degree order
  exact g.comparisonTable (p := p) (h := fun i => (f i).natDegree) (ι := ι) field
    (prime_field_time (p := p) base) base degree (field.primeEmbed base)
    (fun i => (AdjoinRoot.powerBasisAux' (monic i)).equivFun) coord cap card len hl
    (fun i => by rw [card]; exact hlen i) ext embed
    (fun i => by rw [card]; exact sq i) (fun i => by rw [card]; exact margin i)

#print axioms GraphTime.allComparisons

end Andreev.Bit
