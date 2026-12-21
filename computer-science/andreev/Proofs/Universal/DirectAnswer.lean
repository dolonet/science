import DirectTable
import GeneralSynthesis

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls Polynomial

/-- All coefficients are available, so the sum over degrees already
uses only scalar one from the smaller field. -/
theorem allMono_span_over (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) :
    Submodule.span F (Set.range (allMono K n)) = ⊤ := by
  refine top_unique fun p _ => ?_
  have h : (∑ i, allMono K n (i, degreeLTEquiv K n p i)) = p := by
    refine Eq.trans ?_ ((degreeLTEquiv K n).symm_apply_apply p)
    apply Subtype.val_injective
    rw [Submodule.coe_sum]
    rfl
  rw [← h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span ⟨(i, degreeLTEquiv K n p i), rfl⟩

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {l : I → ℕ}

theorem RowTime.directAnswer (h : RowTime x e z f k S) (base : FieldTime x f)
    (ops : FieldTime x k) (emb : MapTime x f k (fun i => algebraMap (F i) (K i)))
    (ls : WordTime x (fun i => marks (l i)))
    {M : ∀ i, (X i → F i) →ₗ[F i] (X i → F i)}
    (ht : ∀ i, (S i).TransferProperty (l i) (M i))
    {v : ∀ i, X i → F i} (hv : MapTime x e f v) :
    ∃ Z : ∀ i, Poly (K i) (l i),
      MapTime x (fun i => Numbering.fin (l i)) k (fun i j => (Z i).val.coeff j.val) ∧
      ∀ i, (S i).polyAuxiliary (Z i).val = 0 ∧ (S i).polyFirst (Z i).val = v i ∧
        (S i).polySecond (Z i).val = M i (v i) ∧
        ∀ W : Poly (K i) (l i), (S i).polyAuxiliary W.val = 0 →
          (S i).polyFirst W.val = v i → W = Z i := by
  letI : ∀ i, Fintype (X i ⊕ Y i) := fun i =>
    Fintype.ofEquiv _ ((e i).sum (z i)).elem
  choose Z hz using fun i => direct_solution (S i) (ht i) (v i)
  obtain ⟨w,hw,eq⟩ := MatrixTime.solvePolynomial (fun i => directEquations (S i) (l i))
    base (fun i => allMono_span_over (F i) (K i) (l i)) (h.xs.sum h.ys) ops.size ls
    (h.directTable base.size ops ls) (b := fun i => Sum.elim (v i) 0)
    (MapTime.joinRows h.xs h.ys base.size hv (MapTime.zeroRows h.ys base)) Z
    (fun i => (hz i).2)
  refine ⟨Z,?_,?_⟩
  · simpa only [eq] using ops.generalSynthesis ls base.size emb hw
  intro i
  obtain ⟨W,aux,first,second,unique⟩ := ht i (v i)
  have he : W = Z i := by
    apply ((hz i).2 W).mp
    funext r
    cases r with
    | inl a => exact congrFun first a
    | inr a => exact congrFun aux a
  rw [← he]
  exact ⟨aux,first,second,unique⟩

#print axioms allMono_span_over
#print axioms RowTime.directAnswer

end Andreev.Bit
