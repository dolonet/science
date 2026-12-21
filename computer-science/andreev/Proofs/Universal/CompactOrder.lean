import CompactListing
import SwapTime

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
  {c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hK i)
    ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (Compact.project (big i) (room i))}
  {cap : I → ℕ}
  {Z : ∀ i, Finset (K i)} {u : ∀ i, (c i).switches → Bit}

open Andreev.Network Andreev.Unroll

def Compact.count (s d : ℕ) := (14*d+5)*2^d + 4*(s+1) + 2*s

def Compact.Linear (B : ℕ) : Prop :=
  ∀ {s d : ℕ}, 2 ≤ s → ∀ big : 2*s < 2^d, 2^d ≤ 6*s →
    ∀ {W : Type} (shift : (W → Bit) ≃ₗ[Bit] (Compact.Tap s d → Bit)) (u : W → Bit),
      ∃ g ≤ B*s, ∃ C : RawCircuit s g, ∀ v, C.accepted v ↔ Compact.selected big shift u v

theorem Compact.linear : ∃ B, Compact.Linear B := by
  obtain ⟨B,h⟩ := Compact.small
  exact ⟨B,fun {_ _} hs big low {_} shift u => h hs big low (Compact.bools (shift u))⟩

theorem Compact.compile_selected {s d n m : ℕ} {B : Type}
    (shift : (B → Bit) ≃ₗ[Bit] (Compact.Tap s d → Bit))
    (C : RawCircuit n m) (hm : m ≤ s) (hn : n ≤ s)
    (big : 2*s < 2^d) (v : Fin s → Bool) :
    Compact.selected big shift (shift.symm (fun j => scalarBit (Compact.compile d C hm big j))) v ↔
      C.accepted (fun a => v (Fin.castLE hn a)) ∧ ∀ a : Fin s, n ≤ a.val → v a = false := by
  rw [Compact.selected,shift.apply_symm_apply]
  have h : Compact.bools (fun j => scalarBit (Compact.compile d C hm big j)) =
      Compact.compile d C hm big := by
    funext j
    exact scalarBit.symm_apply_apply _
  rw [h]
  exact Compact.compiler C hm hn big v

theorem ControlTime.compileSelected
    (ct : ControlTime x k (fun i => Compact.tapNumber (s i) (d i)) num c)
    (ks : SizeTime x k) (layout : LayoutTime x s d)
    {n g : I → ℕ} {C : ∀ i, RawCircuit (n i) (g i)}
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i) :
    MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num)
      (fun i => (c i).shift.symm (fun j => scalarBit (Compact.compile (d i) (C i) (hg i) (big i) j))) := by
  apply ct.inverse ks layout.tapSize
  exact layout.compileCompact num big circuit hg

open Andreev.Projection

/-- Write the padded polynomial directly from the input and switch bits. -/
theorem ControlTime.compactEncode
    (ct : ControlTime x k (fun i => Compact.tapNumber (s i) (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (caps : WordTime x (fun i => marks (cap i)))
    (hk : ∀ i, (Z i).card + 3 * panelLength (s i) (d i) = cap i + 1)
    (small : ∀ i, cap i < Fintype.card (K i))
    (prog : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) u)
    {v : ∀ i, Fin (s i) → Bool}
    (input : TestTime x (fun i => Numbering.fin (s i)) (fun i j => v i j = true))
    (V : ∀ i, BoundedPolynomial (K i) (cap i))
    (eq : ∀ i, (V i).val = Andreev.rootProduct (Z i) *
      ((c i).answer ((e i).packArray (v i)
        (runRecords (Compact.controls ((c i).shift (u i))) (v i))) (u i)).val) :
    WordTime x (fun i => bitTape (k i).elem (V i)) := by
  have shift := ct.apply ops.size l.tapSize prog
  have values := t.runCompact l big input shift
  have data : MapTime x (fun i => Numbering.fin (s i))
      (fun i => pointNumber (s i) (d i)) (fun i j => (S i).site (.inl j)) := by
    simpa only [site, Equiv.refl_apply] using l.inputLocations
  have answer := ct.answer rows t.ops.size ops l.panelLength t.width (SizeTime.fin l.bound)
    t.bits data values prog
  exact ops.padCoefficients zeros caps ((WordTime.fixed x (marks 3)).mul l.panelLength)
    (fun i => Nat.mul_pos (by decide) (panelLength_pos _ _)) hk small _ V eq answer

theorem ControlTime.compactOrder
    (ct : ControlTime x k (fun i => Compact.tapNumber (s i) (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (hd : ∀ i, Disjoint (c i).kept (Z i))
    (hk : ∀ i, (Z i).card + 3 * panelLength (s i) (d i) = cap i + 1)
    (caps : WordTime x (fun i => marks (cap i)))
    (small : ∀ i, cap i < Fintype.card (K i))
    {B : ℕ} (size : Compact.Linear B) (hs : ∀ i, 2 ≤ s i) (ds : ∀ i, 2^d i ≤ 6*s i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
       ∀ i, (r i).Small B ∧ (r i).index.size = Compact.count (s i) (d i) := by
  obtain ⟨tbl, listing, inv⟩ := ct.compactListing rows ops t l site zeros hd hk
  let r (i : I) : TraceSolution (K i) (s i) (cap i) :=
    { W := (c i).switches
      index := switchNumber (k i) (c i).switches
      accepts := Compact.selected (big i) (c i).shift
      table := tbl i
      compile := fun C hg => (c i).shift.symm (fun j => scalarBit (Compact.compile (d i) C hg (big i) j))
      correct := fun C hg hn v => Compact.compile_selected (c i).shift C hg hn (big i) v }
  refine ⟨r, ⟨listing, ?_, ?_, ?_⟩, ?_⟩
  · intro J A' _ y a n g C hg env circ
    exact (ct.pull a env).compileSelected (ops.pull a env).size (l.pull a env) circ hg
  · intro J A' _ y a p v env prog input
    exact (ct.pull a env).compactEncode (rows.pull a env) (ops.pull a env) (t.pull a env)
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
      ((Nat.card_congr (r i).index.elem).trans ((c i).count.trans (Compact.switches _ _)))

#print axioms Compact.linear
#print axioms Compact.compile_selected
#print axioms ControlTime.compileSelected
#print axioms ControlTime.compactEncode
#print axioms ControlTime.compactOrder

end Andreev.Bit
