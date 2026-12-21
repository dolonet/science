import FieldArithmetic
import RelativeSum
import TwoCoordinatesBasis
import TruthTime

namespace Andreev.Bit

open Andreev.Two

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)}

structure QuadraticTime (x : I → List A) (f : ∀ i, Numbering (F i))
    (k : ∀ i, Numbering (K i)) (q : ∀ i, SquareField (F i) (K i)) : Prop where
  base : FieldTime x f
  ext : FieldTime x k
  emb : MapTime x f k (fun i => algebraMap (F i) (K i))

variable [Fintype A] {a : ∀ i, F i} {b : ∀ i, K i}

theorem QuadraticTime.pull (h : QuadraticTime x f k q) (s : J → I)
    (env : WordTime y (fun j => x (s j))) :
    QuadraticTime y (fun j => f (s j)) (fun j => k (s j)) (fun j => q (s j)) :=
  ⟨h.base.pull s env, h.ext.pull s env, h.emb.pull s env⟩

theorem QuadraticTime.lift (h : QuadraticTime x f k q) (ha : ValueTime x f a) :
    ValueTime x k (fun i => algebraMap (F i) (K i) (a i)) :=
  h.emb.apply h.ext.size ha

theorem QuadraticTime.conj (h : QuadraticTime x f k q) (hb : ValueTime x k b) :
    ValueTime x k (fun i => (q i).σ (b i)) := by
  have dims : WordTime x (fun i => marks (Fintype.card (F i))) := by
    refine WordTime.congr h.base.size (fun _ => rfl) ?_
    intro i
    rw [Fintype.card_congr (f i).elem.symm, Fintype.card_fin]
  unfold ValueTime
  simp only [SquareField.frob]
  exact h.ext.pow hb dims

#print axioms QuadraticTime
#print axioms QuadraticTime.pull
#print axioms QuadraticTime.lift
#print axioms QuadraticTime.conj

end Andreev.Bit
