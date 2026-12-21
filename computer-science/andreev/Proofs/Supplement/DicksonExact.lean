import DicksonWeight
import DicksonUpper
import DicksonSum

namespace Andreev.Dickson

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]
    {tw : Bool} {χ : Eˣ →* Multiplicative (ZMod 3)}

theorem Mode.sizes (mode : Mode (Fintype.card K) (Fintype.card E) tw)
    (e : K →+* E) (ker : Kernel χ) (h2 : (2 : K) ≠ 0) :
    (rows e tw χ false).card = order (Fintype.card K) tw / 6 + 1 ∧
    (rows e tw χ true).card = order (Fintype.card K) tw / 3 ∧
    (rows e tw χ true).card + 2 = 2 * (rows e tw χ false).card := by
  obtain ⟨cube,rest⟩ := mode.part_card Fintype.one_lt_card ker
  have left := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun z _ => weight e tw ker false z)
  have right := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun z _ => weight e tw ker true z)
  simp only [Bool.false_eq_true,if_false,if_true,Finset.sum_add_distrib,over_sum,add_zero,
    ← Finset.mul_sum,mark_sum,ends_card h2] at left right
  omega

theorem Mode.exact_count (mode : Mode (Fintype.card K) (Fintype.card E) tw)
    (e : K →+* E) (ker : Kernel χ) (h2 : (2 : K) ≠ 0) (z : K) :
    (fiber z).card + mark (rows e tw χ true) z + mark (ends K) z =
      1 + 2 * mark (rows e tw χ false) z := by
  have h := (mode.sizes e ker h2).2.2
  have le := fun z (_ : z ∈ Finset.univ) => mode.upper e ker z
  refine (Finset.sum_eq_sum_iff_of_le le).mp ?_ z (Finset.mem_univ _)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, total, mark_sum, mark_sum, ends_card h2,
    Finset.sum_add_distrib, ← Finset.mul_sum, mark_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  omega

theorem Mode.inside (mode : Mode (Fintype.card K) (Fintype.card E) tw)
    (e : K →+* E) (ker : Kernel χ) (h2 : (2 : K) ≠ 0) (z : K) :
    (z ∈ rows e tw χ false ↔ 2 ≤ (fiber z).card) ∧
    (z ∈ rows e tw χ true ↔ (fiber z).card = 0) := by
  have h := mode.exact_count e ker h2 z
  by_cases a : z ∈ rows e tw χ false
  · have b := separate e tw χ a
    rw [mark_in a,mark_out b] at h
    have low : 2 ≤ (fiber z).card := by
      by_cases endpt : z ∈ ends K
      · rw [mark_in endpt] at h
        omega
      · rw [mark_out endpt] at h
        omega
    exact ⟨iff_of_true a low,iff_of_false b (by omega)⟩
  · have n : z ∉ ends K := fun h => a (special_mem e tw ker (mem_ends.mp h))
    rw [mark_out n,mark_out a] at h
    by_cases b : z ∈ rows e tw χ true
    · rw [mark_in b] at h
      exact ⟨iff_of_false a (by omega),iff_of_true b (by omega)⟩
    · rw [mark_out b] at h
      exact ⟨iff_of_false a (by omega),iff_of_false b (by omega)⟩

#print axioms Mode.sizes
#print axioms Mode.exact_count
#print axioms Mode.inside

end Andreev.Dickson
