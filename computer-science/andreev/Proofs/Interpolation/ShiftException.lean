import PresentField
import PowerTest

namespace Andreev.Signs

open Polynomial

theorem shift_exception {K : Type} [Field K] [Fintype K] (H P : K[X])
    (hne : H ≠ 0) (hp : Irreducible P) :
    ∃ E : Finset K, E.card ≤ H.natDegree ∧
      ∀ a : K, a ∉ E → ¬ P ∣ H.comp (X + C a) := by
  classical
  letI : Fact (Irreducible P) := ⟨hp⟩
  let ι := AdjoinRoot.of P
  let α := AdjoinRoot.root P
  let shift (a : K) := α + ι a
  let E := Finset.univ.filter fun a : K => P ∣ H.comp (X + C a)
  have hshift : Function.Injective shift := fun _ _ hab =>
    ι.injective (add_left_cancel hab)
  have hsubset : E.image shift ⊆ (H.map ι).roots.toFinset := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hdvd : P ∣ H.comp (X + C a) := (Finset.mem_filter.mp ha).2
    have hzero :=
      eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι α hdvd (AdjoinRoot.eval₂_root P)
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hne), IsRoot, eval_map]
    simpa [eval₂_comp, shift, α, ι] using hzero
  refine ⟨E, ?_, ?_⟩
  · rw [← Finset.card_image_of_injective E hshift]
    calc
      (E.image shift).card ≤ (H.map ι).roots.toFinset.card := Finset.card_le_card hsubset
      _ ≤ Multiset.card (H.map ι).roots := Multiset.toFinset_card_le _
      _ ≤ H.natDegree := (card_roots' _).trans (natDegree_map_le _ _)
  · intro a ha hdvd
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩)

#print axioms Andreev.Signs.shift_exception

end Andreev.Signs
