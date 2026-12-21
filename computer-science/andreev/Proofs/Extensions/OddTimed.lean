import OddAssemble
import OddChoose
import OddBaseTime
import OddTower

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Two Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)}
  {s p a m n r : I → ℕ} [∀ i, Fact (p i).Prime]
  {C : ∀ i, RawCircuit (n i) (m i)}

/-- The field interface has no specified subfield, basis or odd packing coordinates. -/
theorem timed_table (field : FieldTime x k) (prime : WordTime x (fun i => marks (p i)))
    (mode : ∀ i, a i = 1 ∨ a i = 2)
    (card : ∀ i, Fintype.card (K i) = p i ^ (a i * 2))
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (size : WordTime x (fun i => marks (s i))) (hs : ∀ i, 2 ≤ s i) (hm : ∀ i, m i ≤ s i)
    (cap : WordTime x (fun i => marks (r i)))
    (room : ∀ i, 2^67 * s i ≤ p i ^ a i)
    (low : ∀ i, 1600000 * s i ≤ r i)
    (gap : ∀ i, 1600000 * s i ≤ Fintype.card (K i) - r i) :
    ∃ t : ∀ i, ReadableTable (K i) (r i) (C i).accepted, SingleTime x k t ∧
      ∀ i j b, ((t i).symbols j b).card = 1 := by
  classical
  let F (i : I) := GaloisField (p i) (a i)
  choose alg ok using fun i => tower_of_order (card i)
  letI : ∀ i, Algebra (F i) (K i) := alg
  have base (i : I) : Fintype.card (F i) = p i ^ a i := (ok i).2
  letI : ∀ i, CharP (F i) (p i) := fun i => prime_char_of_order (base i)
  let q : ∀ i, SquareField (F i) (K i) := fun i => Classical.choice (ok i).1
  obtain ⟨f,ext⟩ := automatic_base field q
  have wide (i : I) : 2^65 * 2^networkDepth (s i) ≤ p i ^ a i := by
    have := room i
    have := network_small (hs i)
    omega
  have big (i : I) := network_big (s i)
  obtain ⟨g,clock⟩ := layout_time (size.layout hs) ext.base prime mode base wide
    (fun i => by have := big i; omega)
  refine clock.assemble big ext circuit hm cap ?_ ?_ ?_
  · intro i
    rw [base]
    have := span_control (hs i)
    have := room i
    omega
  · intro i
    have := span_control (hs i)
    have := low i
    omega
  · intro i
    have := span_control (hs i)
    have := gap i
    omega

#print axioms timed_table

end Andreev.OddPack
