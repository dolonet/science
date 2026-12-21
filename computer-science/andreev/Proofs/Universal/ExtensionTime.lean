import OrbitSpan
import DistinctColumns
import FieldArithmetic
import ScoreTime
import WordPower

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}

structure ExtensionTime (x : I → List A) (f : ∀ i, Numbering (F i))
    (k : ∀ i, Numbering (K i)) (q : ∀ i, Extension (F i) (K i) (r i)) : Prop where
  base : FieldTime x f
  ext : FieldTime x k
  emb : MapTime x f k (fun i => algebraMap (F i) (K i))
  length : WordTime x (fun i => marks (r i))

variable [Fintype A] {a : ∀ i, F i} {b : ∀ i, K i}

theorem ExtensionTime.pull (h : ExtensionTime x f k q) (s : J → I)
    (env : WordTime y (fun j => x (s j))) :
    ExtensionTime y (fun j => f (s j)) (fun j => k (s j)) (fun j => q (s j)) :=
  ⟨h.base.pull s env, h.ext.pull s env, h.emb.pull s env, env.trans (h.length.reindex s)⟩

theorem ExtensionTime.lift (h : ExtensionTime x f k q) (ha : ValueTime x f a) :
    ValueTime x k (fun i => algebraMap (F i) (K i) (a i)) :=
  h.emb.apply h.ext.size ha

theorem ExtensionTime.conj (h : ExtensionTime x f k q) (hb : ValueTime x k b) :
    ValueTime x k (fun i => (q i).σ (b i)) := by
  simp only [Extension.frob]
  exact h.ext.pow hb h.base.size.order

theorem ExtensionTime.iter (h : ExtensionTime x f k q) (hb : ValueTime x k b)
    {j : ∀ i, Fin (r i)} (hj : ValueTime x (fun i => Numbering.fin (r i)) j) :
    ValueTime x k (fun i => (q i).σ^[(j i).val] (b i)) := by
  obtain ⟨p,bound⟩ := h.ext.size.order.size
  simp only [Extension.iter]
  refine h.ext.pow hb (WordTime.powBounded p h.base.size.order hj (fun _ => Fintype.card_pos) ?_)
  intro i
  have limit := bound i
  rw [marks_length, (q i).card] at limit
  exact (Nat.pow_le_pow_right Fintype.card_pos (j i).isLt.le).trans limit

#print axioms ExtensionTime
#print axioms ExtensionTime.pull
#print axioms ExtensionTime.lift
#print axioms ExtensionTime.conj
#print axioms ExtensionTime.iter

end Andreev.Bit
