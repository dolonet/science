import LiteralRows
import ParityInputs

namespace Andreev.Modular

open Andreev.Projection

variable {K : Type} [Field K] {n k : ℕ}

def Holds (T : K × K → Literal n) (z : Fin n → Bool) (f : BoundedPolynomial K k) :=
  ∀ x, look z (T (x,f.val.eval x)) = true

def TestsEven (T : K × K → Literal n) (k : ℕ) :=
  ∀ z, ExistsGraph K k (fun j => look z (T j)) ↔ (∑ i, flag 2 (z i)) = 0

/-- A fitting graph must inspect every sensitive input coordinate. -/
theorem active_bit {T : K × K → Literal n} {z : Fin n → Bool} {f : BoundedPolynomial K k}
    (pass : Holds T z f) (j : Fin n)
    (miss : ¬ExistsGraph K k (fun u => look (Function.update z j (!z j)) (T u))) :
    ∃ x, T (x,f.val.eval x) = .inr (j,z j) := by
  by_contra! h
  apply miss
  refine ⟨f,fun x => ?_⟩
  have hp := pass x
  change look (Function.update z j (!z j)) (T (x,f.val.eval x)) = true
  cases hT : T (x,f.val.eval x) with
  | inl a => rw [hT] at hp; exact hp
  | inr l =>
    obtain ⟨i,a⟩ := l
    rw [hT] at hp
    have ha : z i = a := of_decide_eq_true hp
    have hij : i ≠ j := by
      intro hi
      subst i
      exact h x (by rw [hT,ha])
    simp [look, Function.update_noteq hij, ha]

abbrev EvenInput (n : ℕ) := {z : Fin n → Bool // (∑ i, flag 2 (z i)) = 0}

theorem even_choice {T : K × K → Literal n} (test : TestsEven T k) :
    ∃ (f : EvenInput n ↪ BoundedPolynomial K k) (row : EvenInput n → Fin n → K),
      (∀ z, Function.Injective (row z)) ∧
        ∀ z i, T (row z i,(f z).val.eval (row z i)) = .inr (i,z.val i) := by
  have pick (z : EvenInput n) : ∃ f : BoundedPolynomial K k, Holds T z.val f :=
    (test z.val).mpr z.property
  choose f hf using pick
  have mark (z : EvenInput n) (i : Fin n) :=
    active_bit (hf z) i (fun h => parity_flip z.val z.property i ((test _).mp h))
  choose row hr using mark
  have hi : Function.Injective f := by
    intro z w he
    apply Subtype.ext
    funext i
    have h := hf w (row z i)
    rw [← he,hr] at h
    exact (of_decide_eq_true h : w.val i = z.val i).symm
  refine ⟨⟨f,hi⟩,row,?_,hr⟩
  intro z i j h
  have he := hr z i
  rw [h,hr] at he
  exact (Prod.mk.inj (Sum.inr.inj he)).1.symm

#print axioms active_bit
#print axioms even_choice

end Andreev.Modular
