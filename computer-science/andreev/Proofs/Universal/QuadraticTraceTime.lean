import QuadraticTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)} {a : ∀ i, F i} {b : ∀ i, K i}

theorem QuadraticTime.descend (h : QuadraticTime x f k q)
    (ha : ValueTime x k (fun i => algebraMap (F i) (K i) (a i))) :
    ValueTime x f a :=
  h.emb.preimage h.base.size h.ext.size (fun i => (algebraMap (F i) (K i)).injective) ha

theorem QuadraticTime.trace (h : QuadraticTime x f k q) (hb : ValueTime x k b) :
    ValueTime x f (fun i => (q i).tr (b i)) := by
  apply h.descend
  simp only [SquareField.tr_eq]
  exact h.ext.add hb (h.conj hb)

#print axioms QuadraticTime.descend
#print axioms QuadraticTime.trace

end Andreev.Bit
