import TraceOrder
import TraceEncode
import ControlPull
import PanelListing
import PanelZeros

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
  {room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i}
  {c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hK i)
    ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (panelEmbedding (s i) (room i))}
  {cap : I → ℕ}
  {Z : ∀ i, Finset (K i)} {u : ∀ i, (c i).switches → Bit}

open Andreev.Network Andreev.Unroll

def PanelLinear (B : ℕ) : Prop :=
  ∀ {s d : ℕ}, 2 ≤ s → ∀ big : 2*s < 2^d, 2^d ≤ 6*s →
    ∀ {W : Type} (shift : (W → Bit) ≃ₗ[Bit] (PanelCoord d → Bit)) (u : W → Bit),
      ∃ g ≤ B*s, ∃ C : RawCircuit s g, ∀ v, C.accepted v ↔ panelAccepts big shift u v

theorem panel_linear : ∃ B, PanelLinear B := panel_fixed_setting_linear

theorem ControlTime.traceOrder
    (ct : ControlTime x k (fun i => panelCoordNumber (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (hd : ∀ i, Disjoint (c i).kept (Z i))
    (hk : ∀ i, (Z i).card + 3 * panelLength (s i) (d i) = cap i + 1)
    (caps : WordTime x (fun i => marks (cap i)))
    (small : ∀ i, cap i < Fintype.card (K i))
    {B : ℕ} (size : PanelLinear B) (hs : ∀ i, 2 ≤ s i) (ds : ∀ i, 2^d i ≤ 6*s i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
       ∀ i, (r i).Small B ∧ (r i).index.size = switchCount (d i) := by
  obtain ⟨tbl, listing, inv⟩ := ct.panelListing rows ops t l site zeros hd hk
  let r (i : I) : TraceSolution (K i) (s i) (cap i) :=
    { W := (c i).switches
      index := switchNumber (k i) (c i).switches
      accepts := panelAccepts (big i) (c i).shift
      table := tbl i
      compile := fun C hg => (c i).shift.symm (fromPanel (writePanel (compileBits (d i) C hg)))
      correct := fun C hg hn v => panel_compile_correct (c i).shift C hg hn (big i) v }
  refine ⟨r, ⟨listing, ?_, ?_, ?_⟩, ?_⟩
  · intro J A' _ y a n g C hg env circ
    exact (ct.pull a env).compileTrace (ops.pull a env).size (l.pull a env) circ hg
  · intro J A' _ y a p v env prog input
    exact (ct.pull a env).traceEncode (rows.pull a env) (ops.pull a env) (t.pull a env)
      (l.pull a env) (fun j => site (a j)) (zeros.pull a env) (env.trans (caps.reindex a))
      (fun j => hk (a j)) (fun j => small (a j)) prog (v := fun j => (v j).val) input
      (fun j => (((tbl (a j)).equiv (p j)).symm (v j)).val) (fun j => inv (a j) (p j) (v j))
  · intro J A' _ y a p V env tape
    exact (listing.pull a env).decode (ops.pull a env) (l.pull a env).bound
      (env.trans (caps.reindex a)) (u := p) V tape
  · intro i
    refine ⟨fun p => size (hs i) (big i) (ds i) (c i).shift p, ?_⟩
    exact (show (r i).index.size = Nat.card (Fin ((r i).index.size)) by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]).trans
      ((Nat.card_congr (r i).index.elem).trans (panel_switch_count (c i)))

#print axioms panel_linear
#print axioms ControlTime.traceOrder

end Andreev.Bit
