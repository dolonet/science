import ReflectionTime
import QuadraticTime

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)} {r : ∀ i, Reflection (F i)}

theorem QuadraticTime.pool (h : QuadraticTime x f k q) (hr : ReflectionTime x f r) :
    TestTime x k (fun i a => a ∈ (q i).pool (r i)) := by
  refine TestTime.build _ h.ext.size ?_
  intro J B _ y s t env ht
  have quad := h.pull s env
  have refl := hr.pull s env
  have a := quad.lift refl.a
  have b := quad.lift refl.b
  have c := quad.lift refl.c
  have partner := quad.conj ht
  have left := quad.ext.add (quad.ext.mul a ht) b
  have right := quad.ext.mul (quad.ext.sub (quad.ext.mul c ht) a) partner
  refine ((left.eq right).truthAnd (partner.eq ht).truthNot).congr (fun _ => rfl) ?_
  intro j
  simp only [SquareField.pool, Finset.mem_filter, Finset.mem_univ, true_and,
    Reflection.hits, Reflection.map]

end Andreev.Bit

#print axioms Andreev.Bit.QuadraticTime.pool
