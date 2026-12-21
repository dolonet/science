import TimedFactors
import SolveTime

namespace Andreev.Bit

open Andreev.Two Matrix
open scoped BigOperators

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K R C : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (R i)} {z : ∀ i, Numbering (C i)}
  {q : ∀ i, SquareField (F i) (K i)}

theorem QuadraticTime.solveTrace (h : QuadraticTime x f k q)
    (rows : SizeTime x e) (cols : SizeTime x z)
    {α : ∀ i, K i} (ha : ValueTime x k α)
    {M : ∀ i, Matrix (R i) (C i) (K i)} (hm : MatrixTime x e z k M)
    {b : ∀ i, R i → F i} (hb : MapTime x e f b)
    (ok : ∀ i, ∃ w : C i → F i,
      ∀ a, (∑ c, (q i).tr ((α i + algebraMap (F i) (K i) (w c)) * M i a c)) = b i a) :
    ∃ w : ∀ i, C i → F i, MapTime x z f w ∧
      ∀ i a, (∑ c, (q i).tr ((α i + algebraMap (F i) (K i) (w i c)) * M i a c)) =
        b i a := by
  let T : ∀ i, Matrix (R i) (C i) (F i) := fun i a c => (q i).tr (M i a c)
  let offset (i : I) (a : R i) := ∑ c, (q i).tr (α i * M i a c)
  let rhs (i : I) (a : R i) := b i a - offset i a
  have ht : MatrixTime x e z f T := by
    refine MatrixTime.build T rows cols h.base.size ?_
    intro J B _ y s a c env hA hC
    have d := h.pull s env
    exact d.trace ((hm.pull s env).apply (cols.pull s env) d.ext.size hA hC)
  have hr : MapTime x e f rhs := by
    refine MapTime.build rhs rows h.base.size ?_
    intro J B _ y s a env hA
    have d := h.pull s env
    have width := cols.pull s env
    have hoff : ValueTime y (fun j => f (s j)) (fun j => offset (s j) (a j)) := by
      refine d.base.sum width (fun j c => (q (s j)).tr (α (s j) * M (s j) (a j) c)) ?_
      intro L B' _ y' t c env' hC
      have d' := d.pull t env'
      have entry := ((hm.pull s env).pull t env').apply
        (width.pull t env') d'.ext.size (hA.pull t env') hC
      exact d'.trace (d'.ext.mul ((ha.pull s env).pull t env') entry)
    exact d.base.sub ((hb.pull s env).apply d.base.size hA) hoff
  have equiv (i : I) (w : C i → F i) (a : R i) :
      (∑ c, (q i).tr ((α i + algebraMap (F i) (K i) (w c)) * M i a c)) = b i a ↔
        (T i *ᵥ w) a = rhs i a := by
    have expand (c : C i) :
        (q i).tr ((α i + algebraMap (F i) (K i) (w c)) * M i a c) =
          (q i).tr (α i * M i a c) + T i a c * w c := by
      rw [add_mul, map_add, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm (w c)]
    simp only [expand, Finset.sum_add_distrib]
    change offset i a + (T i *ᵥ w) a = b i a ↔ (T i *ᵥ w) a = b i a - offset i a
    rw [add_comm, eq_sub_iff_add_eq]
  refine ⟨fun i => pivotMatrix (e i) (z i) (T i) *ᵥ rhs i,
    ht.solution rows cols h.base hr, ?_⟩
  intro i a
  obtain ⟨w, hw⟩ := ok i
  have existsSol : ∃ w, T i *ᵥ w = rhs i := ⟨w, funext fun a => (equiv i w a).mp (hw a)⟩
  exact (equiv i _ a).mpr (congrFun ((pivot_iff _ _ _ _).mp existsSol) a)

#print axioms Andreev.Bit.QuadraticTime.solveTrace

end Andreev.Bit
