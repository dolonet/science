import RoutePredicate
import TableCost
import SearchNumber

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}

theorem WordTime.forallIndex {V : I → Type} {e : ∀ i, Numbering (V i)}
    (p : ∀ i, V i → Prop) (size : SizeTime x e)
    (entry : ∀ (J : Type u) {B : Type} [Fintype B] {w : J → List B} (f : J → I)
      (v : ∀ j, V (f j)), WordTime w (fun j => x (f j)) →
      ValueTime w (fun j => e (f j)) v →
      WordTime w (fun j => [truthBit (p (f j) (v j))])) :
    WordTime x (fun i => [truthBit (∀ v, p i v)]) :=
  (TestTime.build p size entry).all size

theorem WordTime.forallBelow {n : I → ℕ} (p : ∀ i, (k : ℕ) → k < n i → Prop)
    (size : WordTime x (fun i => marks (n i)))
    (entry : ∀ (J : Type u) {B : Type} [Fintype B] {w : J → List B} (f : J → I)
      (k : J → ℕ) (lt : ∀ j, k j < n (f j)), WordTime w (fun j => x (f j)) →
      WordTime w (fun j => marks (k j)) →
      WordTime w (fun j => [truthBit (p (f j) (k j) (lt j))])) :
    WordTime x (fun i => [truthBit (∀ k ht, p i k ht)]) := by
  have test : TestTime x (fun i => Numbering.fin (n i)) (fun i j => p i j.val j.isLt) := by
    refine TestTime.build _ size ?_
    intro J B _ w f k env hk
    exact entry J f (fun j => (k j).val) (fun j => (k j).isLt) env hk
  simpa only [Fin.forall_iff] using test.all size

theorem WordTime.implies {p q : I → Prop}
    (hp : WordTime x (fun i => [truthBit (p i)]))
    (hq : WordTime x (fun i => [truthBit (q i)])) :
    WordTime x (fun i => [truthBit (p i → q i)]) := by
  simpa only [imp_iff_not_or] using hp.truthNot.truthOr hq

theorem WordTime.forallBool (p : I → Bool → Prop)
    (entry : ∀ b, WordTime x (fun i => [truthBit (p i b)])) :
    WordTime x (fun i => [truthBit (∀ b, p i b)]) := by
  simpa only [Bool.forall_bool] using (entry false).truthAnd (entry true)

theorem WordTime.sameBit {a b : I → Bool}
    (ha : WordTime x (fun i => [a i])) (hb : WordTime x (fun i => [b i])) :
    WordTime x (fun i => [truthBit (a i = b i)]) :=
  ha.two hb (fun a b => truthBit (a = b))

#print axioms WordTime.forallIndex
#print axioms WordTime.forallBelow
#print axioms WordTime.implies
#print axioms WordTime.forallBool
#print axioms WordTime.sameBit

end Andreev.Bit
