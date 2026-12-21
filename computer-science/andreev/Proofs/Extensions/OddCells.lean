import OddBlockTime
import OddPanelTime
import OddFront
import PadRows
import ListClock
import AddressSetTime

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Two Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}
  {w : ∀ i, Panel (d i)} {T Z : ∀ i, Finset (K i)} {Y : I → Type}
  {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (Place (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i)) (T i)}

theorem Clock.localRule (h : Clock x f g) (big : ∀ i, 2*s i < 2^d i)
    (panel : TestTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i)))
      (fun i v => w i v.1 v.2 = true))
    {a : ∀ i, Place (s i) (d i)} {v y : ∀ i, F i}
    (arg : ValueTime x (fun i => places (s i) (d i)) a)
    (hv : ValueTime x f v) (hy : ValueTime x f y) :
    WordTime x (fun i => [truthBit (checkLocal (big i) (w i) (a i) (v i) (y i))]) := by
  refine place_cases h.layout arg
    (fun i r => [truthBit (checkLocal (big i) (w i) r (v i) (y i))]) ?_ ?_
  · intro J r _ _
    exact (h.inputTest hv hy).reindex r
  · intro J r b hb
    have env := WordTime.self (x ∘ r)
    have c := h.pull r env
    exact c.blockTest (fun j => big (r j)) (w := fun j => w (r j)) hb
      (panel_at c.layout (panel.pull r env) hb) (hv.pull r env) (hy.pull r env)

theorem Clock.cells (h : Clock x f g) (big : ∀ i, 2*s i < 2^d i)
    (panel : TestTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i)))
      (fun i v => w i v.1 v.2 = true))
    (rows : RowTime x (fun i => places (s i) (d i)) z f k S)
    (ops : FieldTime x k) (zeros : TestTime x k (fun i a => a ∈ Z i)) :
    TestTime x (fun i => (k i).prod (k i)) (fun i a => a.2 ∈
      paddedRow (T i) (Z i) (localLists (S i) id (checkLocal (big i) (w i))) a.1) := by
  have fs := h.ops.size
  have rule : TestTime x (fun i => (places (s i) (d i)).prod ((f i).prod (f i)))
      (fun i a => checkLocal (big i) (w i) a.1 a.2.1 a.2.2) := by
    refine TestTime.build _ (h.siteSize.prod (fs.prod fs)) ?_
    intro J B _ u t a env arg
    have width := fs.pull t env
    have readings := arg.snd (width.prod width)
    exact (h.pull t env).localRule (fun j => big (t j)) (panel.pull t env)
      (arg.fst (width.prod width)) (readings.fst width) (readings.snd width)
  have ident : MapTime x k k (fun _ => id) := by
    refine MapTime.build _ ops.size ops.size ?_
    exact fun _ _ _ _ _ _ _ hv => hv
  exact ops.paddedRows (rows.addressSet ops.size) zeros (rows.localLists h.ops ops.size ident rule)

#print axioms Clock.localRule
#print axioms Clock.cells

end Andreev.OddPack
