import TraceLength
import ImageNumber
import InheritField

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)} {m : I → ℕ}

/-- The numbering is determined by the order of the fixed points in the
extension table. No encoding of the abstract base field is supplied. -/
theorem FieldTime.numberBase (h : FieldTime x k) (q : ∀ i, SquareField (F i) (K i))
    (hf : ∀ i, Fintype.card (F i) = 2 ^ m i) :
    ∃ f : ∀ i, Numbering (F i), QuadraticTime x f k q := by
  have hk (i : I) : Fintype.card (K i) = 2 ^ (2 * m i) := by
    rw [(q i).card, hf i, ← pow_mul, Nat.mul_comm]
  have size : WordTime x (fun i => marks (Fintype.card (F i))) := by
    have ms := h.size.squareExponent hk
    have ks : WordTime x (fun i => marks ((k i).size)) := h.size
    refine ((WordTime.fixed x (marks 2)).cappedPow ms ks).congr (fun _ => rfl) ?_
    intro i
    have eq : (k i).size = Fintype.card (K i) := by
      simpa using Fintype.card_congr (k i).elem
    rw [eq, hk, hf, min_eq_right]
    exact Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  have test : TestTime x k (fun i y => ∃ v, algebraMap (F i) (K i) v = y) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y r v env arg
    have res := ((h.pull r env).pow arg (env.trans (size.reindex r))).eq arg
    simpa only [← SquareField.fixed (q _), SquareField.frob] using res
  obtain ⟨f,fs,emb⟩ := test.numberImage h.size (fun i => (algebraMap (F i) (K i)).injective)
  exact ⟨f, h.quadratic fs emb q⟩

#print axioms FieldTime.numberBase

end Andreev.Bit
