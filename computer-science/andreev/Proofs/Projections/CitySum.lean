import CityWords

namespace Andreev.Direct

theorem city_sum {d M : ℕ} (path : Fin M ↪ Position d) (v : Fin M → Fin M) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (2^d), f (asNat (cityWord path v) i)) =
      (2^d-M)*f 0 + ∑ j : Fin M, f ((v j).val+1) := by
  let sites := Finset.univ.map path
  rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_compl_add_sum sites]
  congr 1
  · have off (i : Position d) (hi : i ∈ sitesᶜ) : ¬∃ j, path j = i := by
      rintro ⟨j, hj⟩
      exact Finset.mem_compl.mp hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
    calc
      (∑ i ∈ sitesᶜ, f (asNat (cityWord path v) i.val)) = sitesᶜ.card * f 0 := by
        apply Finset.sum_const_nat
        intro i hi
        rw [as_nat_at, city_off path v i (off i hi), Fin.val_zero]
      _ = (2^d-M)*f 0 := by
        simp [sites, Finset.card_compl, Position]
  · change (∑ i ∈ Finset.univ.map path, f (asNat (cityWord path v) i.val)) = _
    rw [Finset.sum_map]
    simp only [as_nat_at, city_at, Fin.val_succ]

#print axioms Andreev.Direct.city_sum

end Andreev.Direct
