import Grid.WhiteBase

namespace Grid.White
open Finset

variable {G : Type} [LinearOrderedAddCommGroup G] {X B T : Finset G}

theorem separated (h : Valid X ∅ B T) (hi : Stable X B T) : Separated B T := by
  classical
  intro u₀ hu₀ v₀ hv₀ huv₀
  by_contra h₀
  -- Pick the least shift whose placement meets another placement.
  let R := T.filter fun u => ∃ v ∈ T, u ≠ v ∧ ¬Disjoint (shift B u) (shift B v)
  have hR : R.Nonempty := ⟨u₀, mem_filter.mpr ⟨hu₀, v₀, hv₀, huv₀, h₀⟩⟩
  let u := R.min' hR
  have huR : u ∈ R := min'_mem R hR
  obtain ⟨hu, v, hv, huv, hov⟩ := mem_filter.mp huR
  obtain ⟨a, hau, hav⟩ := not_disjoint_iff.mp hov
  have hB : B.Nonempty := by simpa using h.mask
  let b := B.max' hB
  have hb : b ∈ B := max'_mem B hB
  let c := a - v
  have hc : c ∈ B := mem_shift.mp hav
  have fits (d : G) (hd : d ∈ B) : shift (T.erase u) d ⊆ X := by
    intro x hx
    have hw := (mem_erase.mp (mem_shift.mp hx)).2
    exact h.white hw (mem_shift.mpr (by simpa using hd))
  have avoids : Disjoint (shift B u) (shift (T.erase u) b) := by
    apply disjoint_left.mpr
    intro x hxB hxE
    let w := x - b
    have hw : w ≠ u ∧ w ∈ T := mem_erase.mp (mem_shift.mp hxE)
    have hxbw : x = b + w := by
      change x = b + (x - b)
      rw [add_comm b, sub_add_cancel]
    have hxBw : x ∈ shift B w := by rw [hxbw]; exact shifted hb w
    rcases lt_or_gt_of_ne hw.1 with hwu | huw
    · have hwR : w ∈ R := mem_filter.mpr
        ⟨hw.2, u, hu, hw.1, fun hdis => disjoint_left.mp hdis hxBw hxB⟩
      exact (not_lt_of_ge (min'_le R w hwR)) hwu
    · have hle : x ≤ b + u := by
        have bound := le_max' B (x - u) (mem_shift.mp hxB)
        simpa using add_le_add_right bound u
      exact (not_le_of_gt (by rw [hxbw]; exact add_lt_add_left huw b)) hle
  have accepted : shift (T.erase u) b ∈ table X ∅ B T :=
    mem_table.mpr ⟨fits b hb, u, hu, by simp [Matches, avoids]⟩
  have moved : shift (shift (T.erase u) b) (c - b) = shift (T.erase u) c := by
    rw [shift_shift, add_comm b, sub_add_cancel]
  have accepted' : shift (T.erase u) c ∈ table X ∅ B T := by
    rw [← moved]
    exact hi _ accepted _ (by rw [moved]; exact fits c hc)
  -- The translated support hits every placement, contradicting acceptance.
  obtain ⟨w, hw, _, hd⟩ := (mem_table.mp accepted').2
  by_cases hwu : w = u
  · subst w
    have hac : a - c = v := by simp [c]
    exact disjoint_left.mp hd hau (mem_shift.mpr (by
      rw [hac]
      exact mem_erase.mpr ⟨huv.symm, hv⟩))
  · have hcw : c + w ∈ shift (T.erase u) c := by
      rw [add_comm c w]
      exact shifted (mem_erase.mpr ⟨hwu, hw⟩) c
    exact disjoint_left.mp hd (shifted hc w) hcw

end Grid.White
