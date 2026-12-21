import DirectBitTime
import DirectBlockTime
import DirectTrace
import DirectIndex

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (F i)]
  [∀ i, CharP (F i) 2] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}
  [∀ i, CharP (K i) 2] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  {hK : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)}
  {T : ∀ i, Finset (K i)} {Y : I → Type} [∀ i, Fintype (Y i)] {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (PackPoint (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i) ⊕ Fin (s i)) (T i)}
  {big : ∀ i, 2 * s i < 2 ^ d i} {space : ∀ i, d i + 12 ≤ m i}
  {room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i}
  {cap r n g : I → ℕ} {Z : ∀ i, Finset (K i)}
open Andreev.Network Andreev.Projection
variable {C : ∀ i, RawCircuit (r i + n i) (g i)} {hg : ∀ i, g i ≤ s i}
  {p : ∀ i, Fin (r i) → Bit} {v : ∀ i, Fin (n i) → Bool}

theorem FrameTime.directRule (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (rs : WordTime x (fun i => marks (r i)))
    {u : ∀ i, Compact.Tap (s i) (d i) → Bit}
    (panel : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num) u)
    {j : ∀ i, PackPoint (s i) (d i)} {a b : ∀ i, F i}
    (arg : ValueTime x (fun i => pointNumber (s i) (d i)) j) (ha : ValueTime x f a)
    (hb : ValueTime x f b) :
    WordTime x (fun i => [truthBit ((e i).DirectRule (big i) (room i) (u i)
      (fun z => z.val < r i) 0 (j i) (a i) (b i))]) := by
  refine l.pointCases arg
    (fun i y => [truthBit ((e i).DirectRule (big i) (room i) (u i)
      (fun z => z.val < r i) 0 y (a i) (b i))]) ?_ ?_ ?_
  · intro J h z hz
    have test := ((pin_test_time rs l.bound).pull h (WordTime.self _)).apply hz
    exact (t.pull h (WordTime.self _)).privateRule (fun y => by have := room (h y); omega)
      test (ha.pull h (WordTime.self _)) (hb.pull h (WordTime.self _))
  · intro J h z hz
    exact (t.pull h (WordTime.self _)).directBlock (l.reindex h) (fun y => big (h y))
      (fun y => room (h y)) (panel.pull h (WordTime.self _)) hz
      (ha.pull h (WordTime.self _)) (hb.pull h (WordTime.self _))
  · intro J h _ _
    exact ((ha.eq t.ops.zero).truthAnd ((hb.eq t.ops.zero).truthOr
      (hb.eq t.ops.one))).reindex h

#print axioms FrameTime.directRule

end Andreev.Bit
