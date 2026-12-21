import CubeLower
import CentralMass

namespace Andreev.Modular

private theorem bottom_half {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (hi : Fintype.card I = 2 * m + 1) :
    2 * Fintype.card (Bottom I m) = 2 ^ (2 * m + 1) := by
  let all : Finset (Finset I) := Finset.univ
  have split := Finset.filter_card_add_filter_neg_card_eq_card
    (s := all) (fun s => s.card ≤ m)
  have halves : (all.filter fun s => s.card ≤ m).card =
      (all.filter fun s => ¬ s.card ≤ m).card := by
    refine Finset.card_bij (fun s _ => sᶜ) ?_ ?_ ?_
    · intro s hs
      simp only [all, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [Finset.card_compl, hi]
      omega
    · intro a _ b _ hab
      simpa only [compl_compl] using congrArg (fun s : Finset I => sᶜ) hab
    · intro s hs
      refine ⟨sᶜ, ?_, compl_compl s⟩
      simp only [all, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [Finset.card_compl, hi]
      omega
  rw [Fintype.card_subtype, two_mul]
  change (all.filter fun s => s.card ≤ m).card + _ = _
  calc
    _ = all.card := by rwa [← halves] at split
    _ = _ := by simp [all, Fintype.card_finset, hi]

private theorem bottom_succ {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) :
    Fintype.card (Bottom I (k + 1)) =
      Fintype.card (Bottom I k) + Nat.choose (Fintype.card I) (k + 1) := by
  let all : Finset (Finset I) := Finset.univ
  have split := Finset.filter_card_add_filter_neg_card_eq_card
    (s := all.filter fun s => s.card ≤ k + 1) (fun s => s.card ≤ k)
  have low : (all.filter fun s => s.card ≤ k + 1).filter (fun s => s.card ≤ k) =
      all.filter (fun s => s.card ≤ k) := by
    ext s
    simp only [all, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have layer : (all.filter fun s => s.card ≤ k + 1).filter (fun s => ¬ s.card ≤ k) =
      Finset.univ.powersetCard (k + 1) := by
    ext s
    simp only [all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    omega
  rw [low, layer, Finset.card_powersetCard, Finset.card_univ] at split
  simp only [Fintype.card_subtype]
  exact split.symm

private theorem bottom_band {I : Type} [Fintype I] [DecidableEq I] {m k : ℕ}
    (hi : Fintype.card I = 2 * m + 1) (width : ℕ) :
    Fintype.card (Bottom I (k + width)) ≤
      Fintype.card (Bottom I k) + width * Nat.choose (2 * m + 1) m := by
  induction width with
  | zero => simp
  | succ width ih =>
    have middle := Nat.choose_le_middle (k + width + 1) (2 * m + 1)
    have half : (2 * m + 1) / 2 = m := by omega
    rw [half] at middle
    rw [Nat.add_succ, bottom_succ, hi, Nat.succ_mul width]
    omega

theorem bottom_count {I : Type} [Fintype I] [DecidableEq I] {m d : ℕ}
    (hi : Fintype.card I = 2 * m + 1) (room : 16 * (d + 1)^2 ≤ m + 1) :
    2 ^ (2 * m + 1) ≤ 4 * Fintype.card (Bottom I (m - d)) := by
  have dsq : d + 1 ≤ (d + 1)^2 := Nat.le_self_pow (by decide) _
  have dm : d ≤ m := by omega
  have band := bottom_band (k := m - d) hi d
  rw [Nat.sub_add_cancel dm] at band
  have half := bottom_half hi
  have central := odd_band m d m room
  rw [Nat.mul_assoc 4 d] at central
  omega

end Andreev.Modular

#print axioms Andreev.Modular.bottom_count
