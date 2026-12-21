import GateTimed
import MatrixTower
import MatrixNumber
import GateOrder

namespace Andreev.MatrixGate

open Andreev.Bit Andreev.Network Andreev.Subfield Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)}
  {s p a m n r cap : I → ℕ} [∀ i, Fact (p i).Prime]
  {C : ∀ i, RawCircuit (n i) (m i)}

/-- With degrees a and r available, the construction needs no subfield data. -/
theorem of_order (field : FieldTime x k) (prime : WordTime x (fun i => marks (p i)))
    (exponent : WordTime x (fun i => marks (a i))) (degree : WordTime x (fun i => marks (r i)))
    (hr : ∀ i, 2 ≤ r i)
    (card : ∀ i, Fintype.card (K i) = p i ^ (a i * r i))
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (size : WordTime x (fun i => marks (s i))) (hs : ∀ i, 2 ≤ s i) (hm : ∀ i, m i ≤ s i)
    (hc : WordTime x (fun i => marks (cap i)))
    (fit : ∀ i, r i * s i ^ 2 ≤ p i ^ a i)
    (low : ∀ i, r i * s i ^ 2 ≤ cap i + 1)
    (gap : ∀ i, 2 * s i ^ 2 + 1 ≤ Fintype.card (K i) - cap i) :
    ∃ T : ∀ i, ReadableTable (K i) (cap i) (C i).accepted, SingleTime x k T ∧
      ∀ i j d, ((T i).symbols j d).card = 1 := by
  classical
  let F (i : I) := GaloisField (p i) (a i)
  choose alg ok using fun i => tower_of_order (hr i) (card i)
  letI : ∀ i, Algebra (F i) (K i) := alg
  have base (i : I) : Fintype.card (F i) = p i ^ a i := (ok i).2
  let q : ∀ i, Extension (F i) (K i) (r i) := fun i => Classical.choice (ok i).1
  have fs := subfield_size field prime exponent hr card
  obtain ⟨f,ext⟩ := number_base field q (by simpa only [base] using fs) degree
  exact timed_table ext circuit size hs hm hc (fun i => (base i).symm ▸ fit i) low gap

#print axioms of_order

end Andreev.MatrixGate
