import DicksonLists

namespace Andreev.Dickson

variable {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]

private theorem over_pair {e : K →+* E} {tw b : Bool}
    {χ : Eˣ →* Multiplicative (ZMod 3)} {z : K} {u : Eˣ}
    (hu : u ∈ over e tw χ b z) [DecidableEq Eˣ] :
    over e tw χ b z = {u, u⁻¹} := by
  obtain ⟨hp, hj⟩ := mem_over.mp hu
  obtain ⟨ha, hc⟩ := mem_part.mp hp
  ext v
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hv
    exact J_eq.mp ((mem_over.mp hv).2.trans hj.symm)
  · rintro (rfl | rfl)
    · exact hu
    · exact mem_over.mpr ⟨mem_part.mpr ⟨ha.inv, by simpa [map_inv] using hc⟩,
        (J_inv u).trans hj⟩

private theorem rows_nonempty {e : K →+* E} {tw b : Bool}
    {χ : Eˣ →* Multiplicative (ZMod 3)} {z : K} :
    z ∈ rows e tw χ b ↔ (over e tw χ b z).Nonempty := by
  classical
  simp [rows]

theorem special_mem (e : K →+* E) (tw : Bool) {χ : Eˣ →* Multiplicative (ZMod 3)}
    (ker : Kernel χ) {z : K} (h : Special z) : z ∈ rows e tw χ false := by
  obtain ⟨u, ha, hc, hj⟩ := special_unit e tw ker h
  exact mem_rows.mpr ⟨u, ha, by simp [hc], hj⟩

theorem weight (e : K →+* E) (tw : Bool) {χ : Eˣ →* Multiplicative (ZMod 3)}
    (ker : Kernel χ) (b : Bool) (z : K) :
    (over e tw χ b z).card + (if b then 0 else mark (ends K) z) =
      2 * mark (rows e tw χ b) z := by
  classical
  by_cases hs : Special z
  · have hend := mark_in (mem_ends.mpr hs)
    cases b
    · have hrow := special_mem e tw ker hs
      obtain ⟨u, hu⟩ := rows_nonempty.mp hrow
      have hself := (special_iff e (mem_over.mp hu).2).mp hs
      have hp := over_pair hu
      rw [← hself, Finset.pair_eq_singleton] at hp
      simp [hp, hend, mark_in hrow]
    · obtain ⟨u, _, hc, hj⟩ := special_unit e tw ker hs
      have hnone : ¬ (over e tw χ true z).Nonempty := by
        rintro ⟨v, hv⟩
        obtain ⟨hp, hjv⟩ := mem_over.mp hv
        have hne : χ v ≠ 1 := fun h => Bool.noConfusion ((mem_part.mp hp).2.mp h)
        rcases J_eq.mp (hjv.trans hj.symm) with rfl | rfl
        · exact hne hc
        · exact hne (by simp [hc])
      simp [Finset.not_nonempty_iff_eq_empty.mp hnone, mark_out (hnone ∘ rows_nonempty.mp)]
  · have hend := mark_out (fun h => hs (mem_ends.mp h))
    by_cases hrow : z ∈ rows e tw χ b
    · obtain ⟨u, hu⟩ := rows_nonempty.mp hrow
      have hne := mt (special_iff e (mem_over.mp hu).2).mpr hs
      simp [over_pair hu, Finset.card_pair hne, hend, mark_in hrow]
    · have hnone := Finset.not_nonempty_iff_eq_empty.mp (hrow ∘ rows_nonempty.mpr)
      simp [hnone, hend, mark_out hrow]

#print axioms Andreev.Dickson.special_mem
#print axioms Andreev.Dickson.weight

end Andreev.Dickson
