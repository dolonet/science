import DicksonCube
import DicksonGamma

namespace Andreev.Dickson

open scoped BigOperators

theorem Mode.count_cube {E : Type} [Field E] [Fintype E] {q : ℕ} {tw : Bool}
    (mode : Mode q (Fintype.card E) tw) (hq : 2 ≤ q)
    {χ : Eˣ →* Multiplicative (ZMod 3)} (ker : Kernel χ) :
    3 * ((group E q tw).filter (fun u => χ u = 1)).card = order q tw := by
  classical
  let G := group E q tw
  let A := G.filter (fun u => χ u = 1)
  let roots := Finset.univ.filter (fun w : Eˣ => w ^ 3 = 1)
  have count_roots : roots.card = 3 := by
    obtain ⟨_, d, e⟩ := mode.divides hq
    apply roots_count (by decide)
    rw [Fintype.card_units]
    exact d.trans e
  have maps : ∀ v ∈ G, v ^ 3 ∈ A := by
    intro v hv
    exact Finset.mem_filter.mpr
      ⟨mem_group.mpr ((mem_group.mp hv).pow 3), (ker _).mpr ⟨v, rfl⟩⟩
  have count_fiber : ∀ a ∈ A, (G.filter (fun v => v ^ 3 = a)).card = 3 := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ :=
      (mode.cube_label hq ker (mem_group.mp (Finset.mem_filter.mp ha).1)).mp
        (Finset.mem_filter.mp ha).2
    calc
      (G.filter (fun v => v ^ 3 = u ^ 3)).card = roots.card := by
        refine Finset.card_bij' (fun v _ => u⁻¹ * v) (fun w _ => u * w) ?_ ?_ ?_ ?_
        · intro v hv
          have hvpow := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [mul_pow, inv_pow, hvpow]⟩
        · intro w hw
          have hwpow := (Finset.mem_filter.mp hw).2
          have hwpow_act : Act q tw (w ^ 3) := by simp [hwpow, Act]
          exact Finset.mem_filter.mpr
            ⟨mem_group.mpr (hu.mul (mode.cube hq hwpow_act)), by rw [mul_pow, hwpow, mul_one]⟩
        · intro v _
          simp
        · intro w _
          simp
      _ = 3 := count_roots
  change 3 * A.card = order q tw
  calc
    3 * A.card = ∑ a ∈ A, (G.filter (fun v => v ^ 3 = a)).card :=
      (Nat.mul_comm _ _).trans (Finset.sum_const_nat count_fiber).symm
    _ = G.card := (Finset.card_eq_sum_card_fiberwise maps).symm
    _ = order q tw := mode.card_group hq

#print axioms Andreev.Dickson.Mode.count_cube

end Andreev.Dickson
