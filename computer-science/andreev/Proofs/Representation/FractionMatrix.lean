import FractionValues
import SameDenominator

namespace Andreev.Bit

open Polynomial Andreev.Trace Andreev.CubicFiber

def vectorRows (F T : Type) [Field F] : (T → Fin 2 → F) ≃ₗ[F] (T × Fin 2 → F) where
  toFun g a := g a.1 a.2
  invFun v t j := v (t, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K T F : I → Type} [∀ i, Field (K i)] [∀ i, Field (F i)]
  [∀ i, Algebra (F i) (K i)] {z : ∀ i, Numbering (K i)}
  {f : ∀ i, Numbering (F i)} {t : ∀ i, Numbering (T i)}
  {a b : ∀ i, K i} {y : ∀ i, T i → K i}
  {ℓ : ∀ i, K i →ₗ[F i] (Fin 2 → F i)}

theorem FieldTime.fractionMatrix (field : FieldTime x z) (prime : FieldTime x f)
    (rows : SizeTime x t) (addr : MapTime x t z y)
    (read : MapTime x z (fun i => (f i).two) (fun i r => ℓ i r))
    (ha : ValueTime x z a) (hb : ValueTime x z b) :
    MatrixTime x (fun i => (t i).prod (Numbering.fin 2))
      (fun i => fractionNum (z i) (a i) (b i)) f
      (fun i r c => vectorRows (F i) (T i) (fractionColumn (a i) (b i) (y i) (ℓ i) c) r) := by
  obtain ⟨cols, den, num⟩ := field.fractionValues ha hb
  refine MatrixTime.build _ (rows.prod (SizeTime.constFin 2)) cols prime.size ?_
  intro J B _ w s r c env hr hc
  have fld := field.pull s env
  have sz := prime.size.pull s env
  have u := (addr.pull s env).apply fld.size (hr.fst (SizeTime.constFin 2))
  have p := (num.pull s env).apply fld.size fld.size hc u
  have q := (den.pull s env).apply fld.size fld.size hc u
  have v := (read.pull s env).apply sz.two (fld.div p q)
  exact v.atTwo sz (hr.snd (SizeTime.constFin 2))

theorem fractionDen_degree {L : Type} [Field L] (a b : L) (i : FractionIndex a b) :
    (fractionDen a b i).natDegree = 3 :=
  natDegree_eq_of_degree_eq_some (cubicPool_spec a b i.1).2

#print axioms vectorRows
#print axioms FieldTime.fractionMatrix
#print axioms fractionDen_degree

end Andreev.Bit
