import DirectListing
import DirectEncode
import TraceDecode

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection

universe u

/-- A common table for one circuit whose first r inputs may be programmed. -/
structure DirectOrder {I : Type u} {A : Type} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)] {r n cap : I → ℕ}
    {U : ∀ i, (Fin (r i) → Bit) → (Fin (n i) → Bool) → Prop}
    (x : I → List A) (k : ∀ i, Numbering (K i)) (num : Numbering Bit)
    (t : ∀ i, TraceTable (K i) (Fin (r i)) (n i) (cap i) (U i)) : Prop where
  listing : TraceListing x k (fun i => Numbering.fin (r i)) num t
  encode : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (a : J → I)
    (p : ∀ j, Fin (r (a j)) → Bit) (v : ∀ j, {b // U (a j) (p j) b}),
    WordTime y (fun j => x (a j)) →
    MapTime y (fun j => Numbering.fin (r (a j))) (fun _ => num) p →
    TestTime y (fun j => Numbering.fin (n (a j))) (fun j i => (v j).val i = true) →
    WordTime y (fun j => bitTape (k (a j)).elem (((t (a j)).equiv (p j)).symm (v j)).val)
  decode : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (a : J → I)
    (p : ∀ j, Fin (r (a j)) → Bit) (V : ∀ j, {P : BoundedPolynomial (K (a j)) (cap (a j)) //
      ∀ z, P.val.eval z ∈ (t (a j)).rows (p j) z}),
    WordTime y (fun j => x (a j)) → WordTime y (fun j => bitTape (k (a j)).elem (V j).val) →
    TestTime y (fun j => Numbering.fin (n (a j)))
      (fun j i => ((t (a j)).equiv (p j) (V j)).val i = true)

#print axioms DirectOrder

end Andreev.Bit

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
theorem RowTime.directOrder
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : QuadraticTime x f k q) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (space : ∀ i, d i + 12 ≤ m i)
    (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (ht : ∀ i, (S i).TransferProperty (panelLength (s i) (d i))
      ((e i).reads ((e i).embed (big i) (space i))))
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (hd : ∀ i, Disjoint (T i) (Z i))
    (hk : ∀ i, (Z i).card + panelLength (s i) (d i) = cap i + 1)
    (caps : WordTime x (fun i => marks (cap i))) (small : ∀ i, cap i < Fintype.card (K i))
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i)
    (cut : ∀ i, r i + n i ≤ s i) :
    ∃ a : ∀ i, TraceTable (K i) (Fin (r i)) (n i) (cap i)
        (fun p y => (C i).accepted (Fin.append (readPins p) y)), DirectOrder x k num a := by
  obtain ⟨tbl, listing, inv⟩ := rows.directListing ops.ext t l big space room ht zeros hd hk
    rs ns circuit hg cut
  refine ⟨tbl, ⟨listing, ?_, ?_⟩⟩
  · intro J B _ y a prog data env time input
    exact (rows.pull a env).directEncode (ops.pull a env) (t.pull a env) (l.pull a env)
      (fun j => big (a j)) (fun j => space (a j)) (fun j => ht (a j)) (zeros.pull a env)
      (env.trans (caps.reindex a)) (fun j => hk (a j)) (fun j => small (a j))
      (env.trans (rs.reindex a)) (env.trans (ns.reindex a)) (env.trans (circuit.reindex a))
      (fun j => hg (a j)) (fun j => cut (a j)) time (v := fun j => (data j).val) input
      (fun j => (((tbl (a j)).equiv (prog j)).symm (data j)).val)
      (fun j => inv (a j) (prog j) (data j))
  · intro J B _ y a prog V env tape
    exact (listing.pull a env).decode (ops.ext.pull a env) (env.trans (ns.reindex a))
      (env.trans (caps.reindex a)) (u := prog) V tape

#print axioms RowTime.directOrder

end Andreev.Bit
