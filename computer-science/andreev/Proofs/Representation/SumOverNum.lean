import TimedWords
import WordSum

open scoped BigOperators

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {V : I → Type} {e : ∀ i, Numbering (V i)}

/-- Evaluate one unary summand at each numbered element, in numbering order. -/
theorem SizeTime.sumNat [∀ i, Fintype (V i)] (n : SizeTime x e)
    (f : ∀ i, V i → ℕ)
    (h : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (a : ∀ j, V (s j)), WordTime y (fun j => x (s j)) →
      ValueTime y (fun j => e (s j)) a → WordTime y (fun j => marks (f (s j) (a j)))) :
    WordTime x (fun i => marks (∑ a, f i a)) := by
  let J := (i : I) × Fin (e i).size
  let z : J → List (A ⊕ Unit) := fun j => wordPair (x j.1) (marks j.2.val)
  have rank : ValueTime z (fun j => e j.1) (fun j => (e j.1).elem j.2) := by
    simpa only [ValueTime, Numbering.rank, Equiv.symm_apply_apply] using
      (WordTime.snd (fun j : J => x j.1) (fun j => marks j.2.val))
  have env : WordTime z (fun j => x j.1) :=
    WordTime.fst (fun j : J => x j.1) (fun j => marks j.2.val)
  refine (WordTime.sumFin (fun i j => f i ((e i).elem j)) n
    (h J Sigma.fst (fun j => (e j.1).elem j.2) env rank)).congr (fun _ => rfl) ?_
  intro i
  exact congrArg marks ((e i).elem.sum_comp (f i))

/-- Count members of a finite set from its numbered membership table. -/
theorem TestTime.cardSet {S : ∀ i, Finset (V i)}
    (h : TestTime x e (fun i a => a ∈ S i)) (n : SizeTime x e) :
    WordTime x (fun i => marks (S i).card) := by
  classical
  letI : ∀ i, Fintype (V i) := fun i => Fintype.ofEquiv _ (e i).elem
  let f (i : I) (a : V i) : ℕ := if a ∈ S i then 1 else 0
  have eval (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (a : ∀ j, V (s j)) (env : WordTime y (fun j => x (s j)))
      (rank : ValueTime y (fun j => e (s j)) a) :
      WordTime y (fun j => marks (f (s j) (a j))) := by
    refine (((h.pull s env).apply rank).trans
      (WordTime.symbol _ (fun b => marks (if b then 1 else 0)))).congr (fun _ => rfl) ?_
    intro j
    simp [f]
  refine (n.sumNat f eval).congr (fun _ => rfl) ?_
  intro i
  apply congrArg marks
  have filter_eq : Finset.univ.filter (fun a => a ∈ S i) = S i := by
    ext a
    simp
  simpa only [f, Nat.cast_id, filter_eq] using
    (Finset.sum_boole (s := (Finset.univ : Finset (V i))) (fun a => a ∈ S i) :
      (∑ a : V i, (if a ∈ S i then 1 else 0 : ℕ)) = ((Finset.univ.filter (fun a => a ∈ S i)).card : ℕ))

#print axioms SizeTime.sumNat
#print axioms TestTime.cardSet

end Andreev.Bit
