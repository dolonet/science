import CitySum
import TargetSum

namespace Andreev.Direct

theorem city_bag {d M : ℕ} (size : M ≤ 2^d) (path : Fin M ↪ Position d) (v : Fin M → Fin M) :
    SameBag (2^d) (asNat (cityWord path v)) (cityTarget d M) ↔ Function.Bijective v := by
  simp only [SameBag, city_sum, target_sum size, Nat.add_left_cancel_iff]
  constructor
  · intro test
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
    intro k
    by_contra hn
    have miss : ∀ j, (v j).val + 1 ≠ k.val + 1 :=
      fun j h => hn ⟨j,Fin.ext (Nat.succ.inj h)⟩
    have same := test (fun i => if i = k.val + 1 then 1 else 0)
    have iff (j : Fin M) : j.val + 1 = k.val + 1 ↔ j = k := by simp [Fin.ext_iff]
    simp only [miss, if_false, iff, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Nat.zero_ne_one] at same
  · intro bij f
    exact (Equiv.ofBijective v bij).sum_comp (fun j => f (j.val+1))

#print axioms city_bag

end Andreev.Direct
