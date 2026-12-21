import FractionMatrix

namespace Andreev.Bit

open Polynomial Andreev.Trace Andreev.CubicFiber

def wideRows (u : ℕ) (F T : Type) [Field F] : (T → Fin u → F) ≃ₗ[F] (T × Fin u → F) where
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
  {u : I → ℕ} {ℓ : ∀ i, K i →ₗ[F i] (Fin (u i) → F i)}

theorem FieldTime.wideMatrix (field : FieldTime x z) (prime : FieldTime x f)
    (rows : SizeTime x t) (addr : MapTime x t z y)
    (width : SizeTime x (fun i => Numbering.fin (u i)))
    (read : MatrixTime x z (fun i => Numbering.fin (u i)) f (fun i a k => ℓ i a k))
    (ha : ValueTime x z a) (hb : ValueTime x z b) :
    MatrixTime x (fun i => (t i).prod (Numbering.fin (u i)))
      (fun i => fractionNum (z i) (a i) (b i)) f
      (fun i r c => wideRows (u i) (F i) (T i) (fractionColumn (a i) (b i) (y i) (ℓ i) c) r) := by
  obtain ⟨cols, den, num⟩ := field.fractionValues ha hb
  refine MatrixTime.build _ (rows.prod width) cols prime.size ?_
  intro J B _ w s r c env hr hc
  have fld := field.pull s env
  have sz := prime.size.pull s env
  have u := (addr.pull s env).apply fld.size (hr.fst (width.pull s env))
  have p := (num.pull s env).apply fld.size fld.size hc u
  have q := (den.pull s env).apply fld.size fld.size hc u
  have wsize := width.pull s env
  exact (read.pull s env).apply wsize sz (fld.div p q) (hr.snd wsize)

#print axioms wideRows
#print axioms FieldTime.wideMatrix

end Andreev.Bit
