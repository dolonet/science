import ControlTime
import ConstraintSamples
import ReadoutSamples
import KernelPair

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R B : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (F i)] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (D i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {d : ∀ i, Numbering (D i)} {b : ∀ i, Numbering (B i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {l m : I → ℕ} {a : ∀ i, F i ≃ₗ[Bit] (Fin (m i) → Bit)}
  {π : ∀ i, B i ↪ R i × Fin (m i)}

/-- Select the external checks and switches, and compute the invertible
shift on the specified bits. The proof uses the generating family of all
monomials with arbitrary coefficients over the larger field. -/
theorem RowTime.independent (h : RowTime x e z f k S) (fs : SizeTime x f) (ops : FieldTime x k)
    (ls : WordTime x (fun i => marks (l i))) (ms : WordTime x (fun i => marks (m i)))
    (ds : SizeTime x d) (bs : SizeTime x b) (num : Numbering Bit)
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num) (fun i v j => a i v j))
    (data : MapTime x d e (fun i j => (S i).site (.inl j)))
    (whereBit : MapTime x b (fun i => (e i).prod (Numbering.fin (m i)))
      (fun i j => ((S i).site (.inr (π i j).1), (π i j).2)))
    (card : ∀ i, (T i).card = 2 * l i) (room : ∀ i, 2 * (T i).card ≤ 2 ^ m i)
    (hf : ∀ i, Fintype.card (F i) = 2 ^ m i) (hk : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i))
    (M : ∀ i, (X i → F i) →ₗ[F i] (X i → F i))
    (hd : ∀ i v y, M i v ((S i).site (.inl y)) = 0)
    (ht : ∀ i, (S i).TransferProperty (l i) (M i)) :
    ∃ c : ∀ i, ControlData (S i) (l i) (hk i) (M i) (a i) (π i), ControlTime x k b num c := by
  classical
  letI : ∀ i, Module.Finite Bit (K i) := fun i =>
    ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  letI : ∀ i, Module.Finite Bit (Poly (K i) (3 * l i)) := fun i =>
    Module.Finite.equiv ((Polynomial.degreeLTEquiv (K i) (3 * l i)).restrictScalars Bit).symm
  letI : ∀ i, Fintype (Outside (T i)) := fun i => Fintype.ofFinite _
  have ns : WordTime x (fun i => marks (3 * l i)) := (WordTime.fixed x (marks 3)).mul ls
  have fld : FieldTime x (fun _ => num) := FieldTime.fixedField num
  have coordSize := SizeTime.fin ms
  have zs := (h.xs.prod coordSize).sum ((h.ys.prod coordSize).sum (ds.prod coordSize))
  have cols := (SizeTime.fin ns).prod ops.size
  have outs := h.outsideSet ops.size
  have rows := outs.sizeSubtype ops.size
  have con := h.constraintsTable fs ops ns ms ds num bits data
  have chk := h.checksTable ops ns ms hk num
  have obs := h.readoutTable fs ops ns ms bs num bits whereBit
  have surj (i : I) := (S i).readout_on_kernel_surj (3 * l i)
    (by have := card i; omega) (a i) (π i)
  obtain ⟨L,J,p,Φ,tL,tJ,tΦ,spec⟩ := MatrixTime.kernelPair
    (fun i => allMono (K i) (3 * l i)) (fun i => allMono_span (K i) (3 * l i))
    (fun i => (S i).constraints (3 * l i))
    (fun i => readingBits (X i) (Y i) (D i) (a i))
    (fun i => readingBits_injective (X i) (Y i) (D i) (a i))
    (fun i (r : Outside (T i)) => check (hk i) (l i) (T i) r.val)
    (fun i => checks_separate (S i) (card i) (room i) (hk i) (M i) (ht i))
    (fun i => (S i).readout (3 * l i) (a i) (π i)) surj
    con chk obs zs rows cols bs fld
  exact ⟨fun i => chosenControls (S i) (card i) (hf i) (hk i) (M i) (hd i) (ht i)
    (a i) (π i) (L i) (J i) (p i) (Φ i) (spec i).2.2.1 (spec i).2.2.2
    (spec i).1 (spec i).2.1, ⟨outs,tL,tJ,tΦ⟩⟩

#print axioms RowTime.independent

end Andreev.Bit
