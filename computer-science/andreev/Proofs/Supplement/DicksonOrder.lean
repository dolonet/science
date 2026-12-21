import DicksonGroup

namespace Andreev.Dickson

private theorem exists_unit_order {E : Type} [Field E] [Fintype E] {n : ℕ}
    (dvd : n ∣ Nat.card Eˣ) : ∃ w : Eˣ, orderOf w = n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  rw [← hg] at dvd
  exact ⟨g ^ (orderOf g / n), orderOf_pow_orderOf_div (orderOf_pos g).ne' dvd⟩

theorem roots_count {E : Type} [Field E] [Fintype E] [DecidableEq E] {n : ℕ}
    (hn : 0 < n) (dvd : n ∣ Fintype.card Eˣ) :
    (Finset.univ.filter (fun u : Eˣ => u ^ n = 1)).card = n := by
  refine le_antisymm (IsCyclic.card_pow_eq_one_le (α := Eˣ) hn) ?_
  obtain ⟨w, hw⟩ := exists_unit_order (E := E) (n := n)
    (by simpa only [Nat.card_eq_fintype_card] using dvd)
  have hw_pow : w ^ n = 1 := hw ▸ pow_orderOf_eq_one w
  have hinj : Set.InjOn (fun i : ℕ => w ^ i) (Finset.range n) := by
    intro i hi j hj hij
    change i ∈ Finset.range n at hi
    change j ∈ Finset.range n at hj
    have hmod := pow_inj_mod.mp hij
    rwa [hw, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hmod
  calc
    n = ((Finset.range n).image (fun i => w ^ i)).card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card ?_
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hw_pow, one_pow]⟩

theorem third_unit {E : Type} [Field E] [Fintype E]
    (dvd : 3 ∣ @Fintype.card Eˣ (by classical infer_instance)) :
    ∃ w : Eˣ, w ^ 3 = 1 ∧ w ≠ 1 := by
  classical
  obtain ⟨w, hw⟩ := exists_unit_order (E := E) (n := 3)
    (by simpa only [Nat.card_eq_fintype_card] using dvd)
  refine ⟨w, hw ▸ pow_orderOf_eq_one w, ?_⟩
  intro h
  have : (3 : ℕ) = 1 := hw.symm.trans (orderOf_eq_one_iff.mpr h)
  exact (by decide : (3 : ℕ) ≠ 1) this

#print axioms Andreev.Dickson.roots_count
#print axioms Andreev.Dickson.third_unit

end Andreev.Dickson
