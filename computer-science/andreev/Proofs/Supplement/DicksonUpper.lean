import DicksonLists
import DicksonUnit
import DicksonMatch

namespace Andreev.Dickson

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]

theorem separate (e : K →+* E) (tw : Bool) (χ : Eˣ →* Multiplicative (ZMod 3))
    {z : K} (h : z ∈ rows e tw χ false) : z ∉ rows e tw χ true := by
  obtain ⟨u, _, hu, huz⟩ := mem_rows.mp h
  have hu₁ := hu.mpr rfl
  intro hn
  obtain ⟨v, _, hv, hvz⟩ := mem_rows.mp hn
  have hv₁ : χ v = 1 := by
    rcases J_eq.mp (hvz.trans huz.symm) with rfl | rfl
    · exact hu₁
    · rw [map_inv, hu₁, inv_one]
  exact Bool.noConfusion (hv.mp hv₁)

theorem Mode.upper {tw : Bool}
    (mode : Mode (Fintype.card K) (Fintype.card E) tw) (e : K →+* E)
    {χ : Eˣ →* Multiplicative (ZMod 3)} (ker : Kernel χ) (z : K) :
    (fiber z).card + mark (rows e tw χ true) z + mark (ends K) z ≤
      1 + 2 * mark (rows e tw χ false) z := by
  classical
  have pair_mem (h : 1 < (fiber z).card) : z ∈ rows e tw χ false := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
    obtain ⟨v, hv, hvx⟩ := mode.match_pair e hxy
      ((mem_fiber.mp hx).trans (mem_fiber.mp hy).symm)
    refine mem_rows.mpr ⟨v^3, hv.pow 3, ?_, ?_⟩
    · exact ⟨fun _ => rfl, fun _ => (ker _).mpr ⟨v, rfl⟩⟩
    · rw [← D_J, hvx, ← D_map, mem_fiber.mp hx]
  have no_roots (h : z ∈ rows e tw χ true) : (fiber z).card = 0 := by
    by_contra hn
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨u, _, hu, huz⟩ := mem_rows.mp h
    have hc : D (e x) = J u := by rw [← D_map, mem_fiber.mp hx, huz]
    exact Bool.noConfusion (hu.mp ((ker _).mpr (cube_of_preimage hc)))
  by_cases hs : z ∈ ends K
  · have hz := mem_ends.mp hs
    obtain ⟨u, hu, hc, huz⟩ := special_unit e tw ker hz
    have h : z ∈ rows e tw χ false :=
      mem_rows.mpr ⟨u, hu, ⟨fun _ => rfl, fun _ => hc⟩, huz⟩
    rw [mark_in hs, mark_in h, mark_out (separate e tw χ h)]
    have hb := special_bound hz
    omega
  · rw [mark_out hs]
    by_cases h : z ∈ rows e tw χ false
    · rw [mark_in h, mark_out (separate e tw χ h)]
      have hb := at_most_three z
      omega
    · rw [mark_out h]
      by_cases hn : z ∈ rows e tw χ true
      · rw [mark_in hn, no_roots hn]
      · rw [mark_out hn]
        have hb : (fiber z).card ≤ 1 := le_of_not_gt (fun hl => h (pair_mem hl))
        omega

#print axioms Andreev.Dickson.separate
#print axioms Andreev.Dickson.Mode.upper

end Andreev.Dickson
