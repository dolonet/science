import OrbitWord

namespace Andreev.Word

open Finset
open scoped Classical
noncomputable section

variable {A B U : Type} [Fintype A] [DecidableEq B]

def mass (f : A → B) : ℕ := ∑ i, (univ.filter fun j => f j = f i).card

/-- Count ordered pairs in each fiber and apply Cauchy--Schwarz. -/
theorem square_le (f : A → B) :
    (Fintype.card A)^2 ≤ (univ.image f).card * mass f := by
  let c (b : B) := (univ.filter fun i => f i = b).card
  have hm : ∀ i ∈ (univ : Finset A), f i ∈ univ.image f :=
    fun i hi => mem_image_of_mem f hi
  have ht : ∑ b ∈ univ.image f, c b = Fintype.card A :=
    (card_eq_sum_card_fiberwise hm).symm.trans card_univ
  have hs : ∑ b ∈ univ.image f, (c b)^2 = mass f := by
    unfold mass
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun b _ => ?_
    change (c b)^2 = ∑ i ∈ univ.filter (fun j => f j = b), c (f i)
    simp_rw [sq]
    calc
      _ = ∑ _i ∈ univ.filter (fun j => f j = b), c b := by simp [c]
      _ = _ := sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simpa only [one_mul, one_pow, ht, hs, sum_const, smul_eq_mul, mul_one]
    using sum_mul_sq_le_sq_mul_sq (univ.image f) (fun _ => 1) c

theorem mass_bound (f : U → A → B) (S : Finset U) (d : ℕ)
    (h : ∀ i j, i ≠ j → (S.filter fun u => f u j = f u i).card ≤ d) :
    ∑ u ∈ S, mass (f u) ≤ Fintype.card A * (S.card + Fintype.card A * d) := by
  simp only [mass, card_filter]
  rw [sum_comm]
  have hr : Fintype.card A * (S.card + Fintype.card A * d) =
      ∑ _i : A, (S.card + Fintype.card A * d) := by simp
  rw [hr]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ j : A, ((if j = i then S.card else 0) + d) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · simp [hj]
      · rw [if_neg hj, zero_add, ← card_filter]
        exact h i j (Ne.symm hj)
    _ = _ := by simp [sum_add_distrib]

#print axioms square_le
#print axioms mass_bound

end
end Andreev.Word
