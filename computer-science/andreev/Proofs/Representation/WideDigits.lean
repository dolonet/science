import WideChoice

namespace Andreev.Bit

open Polynomial Matrix
open scoped BigOperators

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T F : I → Type} [∀ i, Field (K i)] [∀ i, Field (F i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (T i)]
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (F i)}
  {t : ∀ i, Numbering (T i)} {y : ∀ i, T i → K i}
  {u : I → ℕ} {ℓ : ∀ i, K i →ₗ[F i] (Fin (u i) → F i)}
  {U : ∀ i, Submodule (F i) (T i → Fin (u i) → F i)}
  {B : ∀ i, WideData (y i) (ℓ i) (U i)}

/-- Recover the basis coordinates by solving the system on all components of each row. -/
theorem WideFractionTime.digits (h : WideFractionTime x z B) (field : FieldTime x z)
    (prime : FieldTime x f) (rows : SizeTime x t) (addr : MapTime x t z y)
    (width : SizeTime x (fun i => Numbering.fin (u i)))
    (read : MatrixTime x z (fun i => Numbering.fin (u i)) f (fun i a k => ℓ i a k))
    (δ : ∀ i, ↥(U i)) (data : MatrixTime x t (fun i => Numbering.fin (u i)) f (fun i r k => (δ i).val r k)) :
    MapTime x (fun i => Numbering.fin (B i).n) f (fun i => (B i).expand.symm (δ i)) := by
  let M (i : I) : Matrix (T i × Fin (u i)) (Fin (B i).n) (F i) :=
    fun r j => ℓ i (((B i).W j).eval (y i r.1) / ((B i).Q j).eval (y i r.1)) r.2
  let rhs (i : I) (r : T i × Fin (u i)) := (δ i).val r.1 r.2
  have cols : SizeTime x (fun i => Numbering.fin (B i).n) := h.count
  have pairRows := rows.prod width
  have matrix : MatrixTime x (fun i => (t i).prod (Numbering.fin (u i)))
      (fun i => Numbering.fin (B i).n) f M := by
    refine MatrixTime.build M pairRows cols prime.size ?_
    intro J G _ w s r j env hr hj
    have fld := field.pull s env
    have size := prime.size.pull s env
    have a := (addr.pull s env).apply fld.size (hr.fst (width.pull s env))
    have den := (h.den.pull s env).apply fld.size fld.size hj a
    have num := (h.num.pull s env).apply fld.size fld.size hj a
    have wd := width.pull s env
    exact (read.pull s env).apply wd size (fld.div num den) (hr.snd wd)
  have rhsTime : MapTime x (fun i => (t i).prod (Numbering.fin (u i))) f rhs := by
    refine MapTime.build rhs pairRows prime.size ?_
    intro J G _ w s r env hr
    have size := prime.size.pull s env
    have wd := width.pull s env
    exact (data.pull s env).apply wd size (hr.fst wd) (hr.snd wd)
  refine matrix.uniqueSolution pairRows cols prime rhsTime ?_
  intro i c
  have eval (r : T i × Fin (u i)) : (M i *ᵥ c) r = ((B i).expand c).val r.1 r.2 := by
    rw [(B i).formula c]
    simp only [Matrix.mulVec, dotProduct, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  constructor
  · intro hc
    apply (B i).expand.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    funext a k
    exact (eval (a, k)).symm.trans (congrFun hc (a, k))
  · rintro rfl
    funext r
    rw [eval, Equiv.apply_symm_apply]

#print axioms WideFractionTime.digits

end Andreev.Bit
