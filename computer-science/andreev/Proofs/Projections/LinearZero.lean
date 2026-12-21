import CubeDegree

namespace Andreev.Modular

open scoped BigOperators Classical

private theorem linear_fiber_bound {J K : Type} [Field K] [Fintype K] [Fintype J]
    [DecidableEq J] (w : J → K) (i : J) (hi : w i ≠ 0) :
    Fintype.card K *
      (Finset.univ.filter (fun c : J → K => ∑ j, c j * w j = 0)).card ≤
        Fintype.card (J → K) := by
  let A := Finset.univ.filter (fun c : J → K => ∑ j, c j * w j = 0)
  -- The zero equation recovers the overwritten coordinate.
  let overwrite : (J → K) × K → (J → K) := fun p => Function.update p.1 i p.2
  have h := Finset.card_le_card_of_inj_on
    (s := A ×ˢ (Finset.univ : Finset K)) (t := Finset.univ)
    overwrite (fun _ _ => Finset.mem_univ _)
    (by
      intro p hp q hq he
      have hp0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hq0 := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
      have hoff (j : J) (hj : j ≠ i) : p.1 j = q.1 j := by
        simpa [overwrite, Function.update_noteq hj] using congrFun he j
      have hsum : (∑ j in Finset.univ.erase i, p.1 j * w j) =
          ∑ j in Finset.univ.erase i, q.1 j * w j :=
        Finset.sum_congr rfl fun j hj => by rw [hoff j (Finset.mem_erase.mp hj).1]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hp0 hq0
      have hi' : p.1 i = q.1 i := by
        apply mul_right_cancel₀ hi
        rw [hsum] at hp0
        exact add_left_cancel (hp0.trans hq0.symm)
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hj : j = i
        · simpa [hj] using hi'
        · exact hoff j hj
      · simpa [overwrite] using congrFun he i)
  simpa [A, Finset.card_product, Nat.mul_comm] using h

theorem linear_zero {X J K : Type} [Field K] [Fintype K] [Fintype J]
    [DecidableEq J] (S : Finset X) (v : X → J → K)
    (hn : ∀ x ∈ S, ∃ i, v x i ≠ 0) :
    ∃ c : J → K,
      Fintype.card K * (S.filter (fun x => ∑ i, c i * v x i = 0)).card ≤ S.card := by
  -- Count the vanishing pairs by coefficients and by rows.
  have hcount :
      (∑ c : J → K, Fintype.card K * (S.filter (fun x => ∑ i, c i * v x i = 0)).card) =
      ∑ x in S, Fintype.card K *
        (Finset.univ.filter (fun c : J → K => ∑ i, c i * v x i = 0)).card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_comm
  have hbound :
      (∑ x in S, Fintype.card K *
        (Finset.univ.filter (fun c : J → K => ∑ i, c i * v x i = 0)).card) ≤
          Fintype.card (J → K) * S.card := by
    rw [Nat.mul_comm, ← Finset.sum_const_nat (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨i, hi⟩ := hn x hx
    exact linear_fiber_bound (v x) i hi
  by_contra! h
  have hstrict : (∑ _c : J → K, S.card) <
      ∑ c : J → K, Fintype.card K * (S.filter (fun x => ∑ i, c i * v x i = 0)).card := by
    exact Finset.sum_lt_sum_of_nonempty ⟨fun _ => 0, Finset.mem_univ _⟩ (fun c _ => h c)
  rw [hcount, Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ] at hstrict
  exact (not_lt_of_ge hbound) hstrict

#print axioms Andreev.Modular.linear_zero

end Andreev.Modular
