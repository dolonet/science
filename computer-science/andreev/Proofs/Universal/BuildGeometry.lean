import GeometryTime
import PairClock
import RationalTime

namespace Andreev.Bit

open Andreev.Two

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)}

theorem SizeTime.twoLength (xs : SizeTime x e) (js : SizeTime x j) :
    WordTime x (fun i => marks (lengthBound (Fintype.card (J i)) (Fintype.card (X i)))) := by
  have n : WordTime x (fun i => marks (Fintype.card (X i))) := by
    simpa only [SizeTime, Numbering.size_card] using xs
  have m : WordTime x (fun i => marks (Fintype.card (J i))) := by
    simpa only [SizeTime, Numbering.size_card] using js
  exact (((WordTime.fixed x (marks 4)).mul m).add (WordTime.fixed x (marks 2))).mul n

/-- The addresses and the chart depend on the sites and the involutions,
and can be computed without receiving any target weights. -/
theorem QuadraticTime.geometry [∀ i, DecidableEq (F i)]
    (h : QuadraticTime x f k q) (xs : SizeTime x e) (js : SizeTime x j)
    (hu : MapTime x e (fun i => (f i).option) (fun i a => u i a))
    (hr : ReflectionList x j f r)
    (room : ∀ i, 4 * lengthBound (Fintype.card (J i)) (Fintype.card (X i)) ≤
      Fintype.card (F i)) :
    ∃ g : ∀ i, Geometry (q i) (u i) (r i), GeometryTime x e j f k g := by
  have avoid (i : I) : (Fintype.card (J i) + 1) * Fintype.card (X i) ≤ Fintype.card (F i) := by
    have low := room i
    unfold lengthBound at low
    rw [Nat.add_mul, Nat.mul_assoc] at low
    rw [Nat.add_mul,one_mul]
    have nonneg := Nat.zero_le (Fintype.card (J i) * Fintype.card (X i))
    omega
  obtain ⟨c,hc⟩ := h.base.chooseChart xs js hu hr avoid
  have small (i : I) : 2 * Fintype.card (X i) ≤ lengthBound (Fintype.card (J i))
      (Fintype.card (X i)) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨S,v,hs,hv,size,sites,outside⟩ :=
    rational_time (s := fun i => (c i).site) xs h.base.size hc.site (xs.twoLength js) small room
  have bound (i : I) : 2 * Fintype.card (J i × Batch (X i)) + 2 ≤ Fintype.card (F i) := by
    have low := room i
    have two : 2 ≤ Fintype.card (F i) := Fintype.one_lt_card
    unfold lengthBound at low
    rw [Nat.add_mul, Nat.mul_assoc] at low
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_left_comm (Fintype.card (J i))]
    omega
  have prs := js.prod xs.batch
  have flips : ReflectionList x (fun i => pairNumber (X i) (j i)) f
      (fun i p => (c i).flip p.1) := by
    refine ReflectionList.build _ prs h.base.size ?_
    intro T B _ y s p env hp
    exact (hc.flip.pull s env).apply (h.base.size.pull s env) (hp.fst (xs.batch.pull s env))
  obtain ⟨t,ht,chosen,disj⟩ := h.pairs prs flips bound
  let g (i : I) : Geometry (q i) (u i) (r i) :=
    ⟨c i,S i,v i,t i,size i,sites i,outside i,chosen i,disj i⟩
  exact ⟨g,h,xs,js,hc,hs,hv,ht⟩

#print axioms SizeTime.twoLength
#print axioms QuadraticTime.geometry

end Andreev.Bit
