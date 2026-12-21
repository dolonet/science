import FixedCompiler
import TapAccess
import DirectRuleTime
import PanelTargets
import PadRows
import ListClock
import AddressSetTime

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
open Andreev.Network Andreev.Projection Andreev.Unroll
variable {C : ∀ i, RawCircuit (r i + n i) (g i)} {hg : ∀ i, g i ≤ s i}
  {p : ∀ i, Fin (r i) → Bit} {v : ∀ i, Fin (n i) → Bool}

theorem RowTime.directCells
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (rs : WordTime x (fun i => marks (r i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i) :
    TestTime x (fun i => (k i).prod (k i))
      (fun i a => a.2 ∈ fixedRows (S i) (e i) (big i) (room i) (C i) (hg i) (Z i) 0 a.1) := by
  have fs := t.ops.size
  have ks := ops.size
  have panel : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num)
      (fun i => fixedPanel (d i) (C i) (hg i)) := l.compileFixedPanel num big circuit hg
  have rule : TestTime x (fun i => (pointNumber (s i) (d i)).prod ((f i).prod (f i)))
      (fun i a => (e i).DirectRule (big i) (room i) (fixedPanel (d i) (C i) (hg i))
        (fun j => j.val < r i) 0 a.1 a.2.1 a.2.2) := by
    refine TestTime.build _ (l.pointSize.prod (fs.prod fs)) ?_
    intro J B _ y h a env arg
    have width := fs.pull h env
    have readings := arg.snd (width.prod width)
    exact (t.pull h env).directRule (l.pull h env) (fun j => big (h j))
      (fun j => room (h j)) (env.trans (rs.reindex h)) (panel.pull h env)
      (arg.fst (width.prod width)) (readings.fst width) (readings.snd width)
  have ident : MapTime x k k (fun _ => id) := by
    refine MapTime.build _ ks ks ?_
    exact fun _ _ _ _ _ _ _ h => h
  have zero (i : I) : pinWord (s i) (0 : Fin (r i) → Bit) = 0 := by
    funext j
    simp [pinWord]
  simp only [fixedRows, zero]
  exact ops.paddedRows (rows.addressSet ks) zeros (rows.localLists t.ops ks ident rule)

#print axioms RowTime.directCells

end Andreev.Bit
