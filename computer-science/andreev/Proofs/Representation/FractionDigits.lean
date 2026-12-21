import ChooseFractions

namespace Andreev.Bit

open Polynomial Matrix
open scoped BigOperators

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T F : I → Type} [∀ i, Field (K i)] [∀ i, Field (F i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (T i)]
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (F i)}
  {t : ∀ i, Numbering (T i)} {y : ∀ i, T i → K i}
  {ℓ : ∀ i, K i →ₗ[F i] (Fin 2 → F i)}
  {U : ∀ i, Submodule (F i) (T i → Fin 2 → F i)}
  {B : ∀ i, FractionData (y i) (ℓ i) (U i)}

/-- Recover the basis coordinates by solving the system on the two components of each row. -/
theorem FractionTime.digits (h : FractionTime x z B) (field : FieldTime x z)
    (prime : FieldTime x f) (rows : SizeTime x t) (addr : MapTime x t z y)
    (read : MapTime x z (fun i => (f i).two) (fun i a => ℓ i a))
    (δ : ∀ i, ↥(U i)) (data : MapTime x t (fun i => (f i).two) (fun i => (δ i).val)) :
    MapTime x (fun i => Numbering.fin (B i).n) f (fun i => (B i).expand.symm (δ i)) := by
  let M (i : I) : Matrix (T i × Fin 2) (Fin (B i).n) (F i) :=
    fun r j => ℓ i (((B i).W j).eval (y i r.1) / ((B i).Q j).eval (y i r.1)) r.2
  let rhs (i : I) (r : T i × Fin 2) := (δ i).val r.1 r.2
  have cols : SizeTime x (fun i => Numbering.fin (B i).n) := h.count
  have pairRows := rows.prod (SizeTime.constFin 2)
  have matrix : MatrixTime x (fun i => (t i).prod (Numbering.fin 2))
      (fun i => Numbering.fin (B i).n) f M := by
    refine MatrixTime.build M pairRows cols prime.size ?_
    intro J G _ w s r j env hr hj
    have fld := field.pull s env
    have size := prime.size.pull s env
    have a := (addr.pull s env).apply fld.size (hr.fst (SizeTime.constFin 2))
    have den := (h.den.pull s env).apply fld.size fld.size hj a
    have num := (h.num.pull s env).apply fld.size fld.size hj a
    have label := (read.pull s env).apply size.two (fld.div num den)
    exact label.atTwo size (hr.snd (SizeTime.constFin 2))
  have rhsTime : MapTime x (fun i => (t i).prod (Numbering.fin 2)) f rhs := by
    refine MapTime.build rhs pairRows prime.size ?_
    intro J G _ w s r env hr
    have size := prime.size.pull s env
    have label := (data.pull s env).apply size.two (hr.fst (SizeTime.constFin 2))
    exact label.atTwo size (hr.snd (SizeTime.constFin 2))
  refine matrix.uniqueSolution pairRows cols prime rhsTime ?_
  intro i c
  have eval (r : T i × Fin 2) : (M i *ᵥ c) r = ((B i).expand c).val r.1 r.2 := by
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

#print axioms FractionTime.digits

end Andreev.Bit
