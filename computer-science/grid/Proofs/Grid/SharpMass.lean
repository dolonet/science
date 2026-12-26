import Grid.SharpPairs

namespace Grid.SharpLine
open Finset
variable {X : Finset ℤ}

private theorem choose_two (b : ℕ) :
    (((b+2).choose 2:ℕ):ℚ) = (b+2:ℚ)*(b+1)/2 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [show b.succ + 2 = (b+2).succ by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private theorem fixed {k b : ℕ} (hn : X.card = b+2) (hk : k ≤ 2)
    (S : Finset (Finset ℤ)) (hs : S ⊆ X.powersetCard k) :
    (∑ A ∈ S, weight 1 2 (3^X.card) X A) =
      S.card * (2:ℚ)^(2-k)/9 * (2/3:ℚ)^b := by
  have he : ∀ A ∈ S, weight 1 2 (3^X.card) X A =
      (2:ℚ)^(2-k)/9 * (2/3:ℚ)^b := by
    intro A ha
    rw [weight,(mem_powersetCard.mp (hs ha)).2,hn,one_pow,one_mul,
      show b+2-k = b+(2-k) by omega,pow_add,pow_add,div_pow]
    ring
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  ring

private theorem total {k b : ℕ} (hn : X.card = b+2) (hk : k ≤ 2) :
    (∑ A ∈ X.powersetCard k, weight 1 2 (3^X.card) X A) =
      ((b+2).choose k:ℚ) * (2:ℚ)^(2-k)/9 * (2/3:ℚ)^b := by
  rw [fixed hn hk _ Subset.rfl,card_powersetCard,hn]

theorem signed_mass {b m : ℕ} (hn : (signed m).card = b+2) :
    let X := signed m
    let V := ∑ A ∈ badBlack X, weight 1 2 (3^X.card) X A
    ((b:ℚ)^2 + b - 2)/18*(2/3:ℚ)^b ≤ V ∧
      V ≤ ((b:ℚ)^2+7*b+18)/18*(2/3:ℚ)^b := by
  intro X V
  let w := weight 1 2 (3^X.card) X
  have hw : ∀ A, 0 ≤ w A := wt_nonneg (by norm_num) (by norm_num) (by positivity) _
  constructor
  · let Q := X.image (fun x => ({x,-x} : Finset ℤ))
    let S := X.powersetCard 2 \ Q
    have hc : (X.card.choose 2) ≤ S.card + X.card := by
      rw [← card_powersetCard]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
    have h₁ : ∑ A ∈ S, w A ≤ V :=
      sum_le_sum_of_subset_of_nonneg (signed_bulk m) (fun i _ _ => hw i)
    have ht : ((b:ℚ)^2+b-2)/18 ≤ (S.card:ℚ)/9 := by
      rw [show X.card = b+2 from hn] at hc
      have hh : (((b+2).choose 2):ℚ) ≤ S.card+(b:ℚ)+2 := by
        rw [add_assoc]
        exact_mod_cast hc
      rw [choose_two b] at hh
      linarith
    refine le_trans ?_ h₁
    dsimp only [w]
    rw [fixed hn (by decide : 2 ≤ 2) S (sdiff_subset ..),Nat.sub_self,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  · have join (U V : Finset (Finset ℤ)) :
        ∑ A ∈ U ∪ V, w A ≤ ∑ A ∈ U, w A + ∑ A ∈ V, w A := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (signed_sparse m) (fun i _ _ => hw i)) ?_
    refine le_trans (join _ _) (le_trans (add_le_add_right (join (X.powersetCard 2) (X.powersetCard 1)) _) ?_)
    dsimp only [w,X]
    rw [total hn (by decide : 2 ≤ 2),total hn (by decide : 1 ≤ 2),total hn (by decide : 0 ≤ 2),
      choose_two b,Nat.choose_one_right,Nat.choose_zero_right]
    push_cast
    ring_nf
    exact le_rfl

end Grid.SharpLine
