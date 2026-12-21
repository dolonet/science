import GridMatrix
import OddSpec
import OddLabelTime
import OddCells

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Two Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K Y : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {z : ∀ i, Numbering (Y i)}
  {s d p n m cap : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}
  {C : ∀ i, RawCircuit (n i) (m i)} {T Z : ∀ i, Finset (K i)}
  {S : ∀ i, RowSystem (F i) (K i) (Place (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i)) (T i)}
  {t : ∀ i, ReadableTable (K i) (cap i) (C i).accepted}

theorem Clock.output (h : Clock x f g) (big : ∀ i, 2 * s i < 2 ^ d i)
    (rows : RowTime x (fun i => places (s i) (d i)) z f k S)
    (ops : FieldTime x k) (zeros : TestTime x k (fun i a => a ∈ Z i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i)
    (hn : ∀ i, n i ≤ s i)
    (spec : ∀ i, TableSpec (big i) (C i) (hm i) (hn i) (S i) (Z i) (t i)) :
    GridOutputTime x k t := by
  have ns := circuitWord_inputCount_time circuit
  refine ⟨?_, ?_, ?_⟩
  · have eq : (fun i (a : K i × K i) => (t i).matrix a.1 a.2 = true) =
        (fun i (a : K i × K i) => a.2 ∈ paddedRow (T i) (Z i)
          (localLists (S i) id (checkLocal (big i) (writePanel (compileBits (d i) (C i) (hm i)))))
          a.1) := by
      funext i a
      rw [(spec i).matrix, truthBit_iff]
    rw [eq]
    exact h.cells big (panel_time h.layout circuit hm) rows ops zeros
  · have eq : (fun i j => (t i).address j) = (fun i j => dataAddress (S i) (hn i) j) := by
      funext i j
      rw [(spec i).addr]
    rw [eq]
    exact address_time rows ops.size ns hn
  · intro b
    have symbols := label_time rows h.ops ops zeros ns hn b
    refine TestTime.build _ ((SizeTime.fin ns).prod ops.size) ?_
    intro J B _ y r a env arg
    have size := ops.size.pull r env
    have value := (symbols.pull r env).apply size (arg.fst size)
    refine ((arg.snd size).eq value).congr (fun _ => rfl) ?_
    intro j
    rw [(spec (r j)).one, Finset.mem_singleton]

end Andreev.OddPack

#print axioms Andreev.OddPack.Clock.output
