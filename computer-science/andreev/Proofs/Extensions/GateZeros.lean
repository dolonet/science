import GateSpec
import PacketInverse
import SelectZeros

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Bit Andreev.Network Andreev.Unroll DG285.Grid

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {n s r cap : I → ℕ}
  {q : ∀ i, Extension (F i) (K i) (r i)} {a : ∀ i, Sites (q i) (Fin (s i))}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)} {t : ∀ i, Tune (q i)}
  {u : ∀ i, F i} {c : ∀ i, Circuit (n i) (s i)}
  {S : ∀ i, Setting (b i) (g i) (t i) (mat (c i) (u i))}
  {Z : ∀ i, Finset (K i)} {acc : ∀ i, (Fin (n i) → Bool) → Prop}
  {T : ∀ i, ReadableTable (K i) (cap i) (acc i)}

theorem choose_zeros (h : PacketClock x (fun i => Numbering.fin (s i)) f k b g)
    (hc : WordTime x (fun i => marks (cap i)))
    (low : ∀ i, r i * s i ^ 2 ≤ cap i + 1)
    (gap : ∀ i, 2 * s i ^ 2 + 1 ≤ Fintype.card (K i) - cap i) :
    ∃ Z : ∀ i, Finset (K i), TestTime x k (fun i z => z ∈ Z i) ∧
      (∀ i, Disjoint ((b i).rows (g i)) (Z i)) ∧ ∀ i, (Z i).card + (g i).A.card = cap i + 1 := by
  refine h.rows.selectZeros h.field.ext.size hc h.count ?_ ?_
  · intro i
    rw [(g i).size,Fintype.card_fin]
    exact low i
  · intro i
    rw [(b i).rows_card,(g i).size,Fintype.card_fin]
    have := gap i
    omega

#print axioms choose_zeros

end Andreev.MatrixGate
