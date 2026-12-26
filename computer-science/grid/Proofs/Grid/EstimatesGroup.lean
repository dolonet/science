import Grid.EstimatesMultiple
import Grid.Failure

/-! # Section 4. The per-group inequality and its equality case -/

namespace Grid.Estimates
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X A : Finset G} {o : Anchor G}

theorem group_factor (ha : A ∈ shapes o X) (hl : 1 < (fits X A).card) :
    (1+(fits X A).card * 2^(X.card-(fits X (fits X A)).card)) *
      (whites X A (fits X A)).card =
    (whites X A (fits X A)).card + (fits X A).card * 2^(X.card-A.card) := by
  have hb : BoundaryBound X 0 := fun _ _ => by
    rw [zero_add]; exact card_le_card (inter_subset_left ..)
  have hu := boundary_loss hb hl
  have hv := card_le_card ((dual_subset (mem_shapes.mp ha).2.2 (mem_shapes.mp ha).1).mp
    (Subset.rfl : fits X A ⊆ fits X A))
  rw [card_whites ha (full_choice ha),add_mul,one_mul,mul_assoc,← pow_add,
    show X.card-(fits X (fits X A)).card + ((fits X (fits X A)).card - A.card) =
      X.card - A.card by omega]

theorem group_probability (ha : A ∈ shapes o X) (hl : 1 < (fits X A).card) :
    let r := ((groupOf X A).card:ℚ)
    let g := ((whites X A (fits X A)).card:ℚ)
    let p := 1 + ((fits X A).card:ℚ) * 2^(X.card-(fits X (fits X A)).card)
    0 < r ∧ g/r ≤ 1/p ∧ ((fits X A).card = 2 → g/r = 1/p) := by
  let R := (groupOf X A).card
  let G₀ := (whites X A (fits X A)).card
  let P := 1 + (fits X A).card * 2^(X.card-(fits X (fits X A)).card)
  have hb : P * G₀ ≤ R := (group_factor ha hl).le.trans (group_lower ha hl)
  have hg : 0 < G₀ := by
    dsimp only [G₀]
    rw [card_whites ha (full_choice ha)]
    positivity
  have hp : 0 < P := by dsimp only [P]; positivity
  have hr : 0 < (R:ℚ) := Nat.cast_pos.mpr ((Nat.mul_pos hp hg).trans_le hb)
  have he : (P:ℚ) = 1 + ((fits X A).card:ℚ) * 2^(X.card-(fits X (fits X A)).card) :=
    by dsimp only [P]; push_cast; rfl
  dsimp only
  rw [← he]
  change 0 < (R:ℚ) ∧ (G₀:ℚ)/R ≤ 1/P ∧ ((fits X A).card = 2 → (G₀:ℚ)/R = 1/P)
  rw [div_le_div_iff hr (Nat.cast_pos.mpr hp),one_mul,mul_comm (G₀:ℚ)]
  refine ⟨hr,by exact_mod_cast hb,?_⟩
  intro hc
  rw [div_eq_div_iff hr.ne' (Nat.cast_ne_zero.mpr hp.ne'),one_mul,mul_comm (G₀:ℚ)]
  have he' : P*G₀ = R := by
    dsimp only [P,G₀,R]
    rw [group_factor ha hl,two_start_equality ha hc]
  exact_mod_cast he'

end Grid.Estimates
