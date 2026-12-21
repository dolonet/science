import RowTime
import ImageRows

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}

theorem RowTime.addressSet (h : RowTime x e z f k S) (ks : SizeTime x k) :
    TestTime x k (fun i a => a ∈ T i) := by
  classical
  letI : ∀ i, Fintype (X i ⊕ Y i) := fun i =>
    Fintype.ofEquiv _ ((e i).sum (z i)).elem
  have image (i : I) :
      Finset.univ.image (fun p => ((S i).address p).val) = T i := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      exact ((S i).address p).property
    · intro ha
      refine ⟨(S i).address.symm ⟨a, ha⟩, ?_⟩
      exact congrArg Subtype.val ((S i).address.apply_symm_apply ⟨a, ha⟩)
  simpa only [image] using h.address.imageSet (h.xs.sum h.ys) ks

theorem RowTime.siteAddress (h : RowTime x e z f k S) (ks : SizeTime x k) :
    MapTime x e k (fun i => (S i).siteAddress) := by
  refine MapTime.build _ h.xs ks ?_
  intro J B _ y s a env ha
  exact (h.address.pull s env).apply (ks.pull s env) ha.inl

theorem RowTime.auxAddress (h : RowTime x e z f k S) (ks : SizeTime x k) :
    MapTime x z k (fun i => (S i).auxAddress) := by
  refine MapTime.build _ h.ys ks ?_
  intro J B _ y s a env ha
  exact (h.address.pull s env).apply (ks.pull s env) (ha.inr (h.xs.pull s env))

#print axioms Andreev.Bit.RowTime.addressSet
#print axioms Andreev.Bit.RowTime.siteAddress
#print axioms Andreev.Bit.RowTime.auxAddress

end Andreev.Bit
