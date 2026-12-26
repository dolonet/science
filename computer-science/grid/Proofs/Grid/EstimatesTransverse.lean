import Grid.Estimates

/-!
# Appendix C.1. Contributions of boxes with shortened transverse sides

A side with h occupied positions and p admissible starts has h+p−1
cells. Products across axes count volume and admissible placements.
-/

namespace Grid.Estimates
open Finset

/-- Adding an axis preserves the inequality volume + placements ≤ cells + 1. -/
theorem append_axis {B P n a b : ℕ} (hB : 1 ≤ B) (hP : 1 ≤ P)
    (h : B+P ≤ n+1) :
    B*(a+1) + P*(b+1) ≤ n*(a+b+1)+1 := by
  have ba : B*a ≤ n*a := Nat.mul_le_mul_right _ (by omega)
  have pb : P*b ≤ n*b := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem volume_placements (s : List (ℕ × ℕ)) :
    (s.map (fun v => v.1+1)).prod + (s.map (fun v => v.2+1)).prod
      ≤ (s.map (fun v => v.1+v.2+1)).prod+1 := by
  induction s with
  | nil => simp
  | cons p l ih =>
    have hp : ∀ f : ℕ × ℕ → ℕ, 1 ≤ (l.map (fun v => f v+1)).prod := by
      intro f
      clear ih
      induction l with
      | nil => simp
      | cons a l ih' =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    simp only [List.map_cons, List.prod_cons]
    rw [mul_comm (p.1+1), mul_comm (p.2+1), mul_comm (p.1+p.2+1)]
    exact append_axis (hp Prod.fst) (hp Prod.snd) ih

theorem search_box {δ p : ℕ} (hp : p ≤ δ+1) :
    (2:ℚ)^p / 3^δ ≤ 2*beta^δ := by
  unfold beta
  rw [div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right (by norm_num) hp

theorem patch_box (δ : ℕ) : (1/2:ℚ)^δ ≤ 2*beta^δ := by
  have h := pow_le_pow_left (by norm_num : (0:ℚ) ≤ 1/2)
    (by norm_num [beta] : (1/2:ℚ) ≤ beta) δ
  linarith [pow_nonneg betaPos.le δ]

/-- If one transverse side of length L' is shortened, the volume loss
is at least t/L for the longest transverse length L. -/
theorem transverse_loss {L L' m m' a : ℕ}
    (hL : 0 < L) (hl : L' ≤ L) (ht : L*m = L'*m') (h : m' ≤ a) : m ≤ a := by
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [ht]
  exact Nat.mul_le_mul hl h

/-- A transverse shape of volume t−a combined with a first axis shortened
by j has lost at least Na+j cells. -/
theorem delta_lower {N t a j : ℕ} (ht : a < t) (hj : j ≤ N) :
    N*a+j ≤ N*t-(N-j)*(t-a) := by
  have hj' : j ≤ j*(t-a) := by
    simpa using Nat.mul_le_mul_left j (show 1 ≤ t-a by omega)
  have h : N*t = N*a + (N-j)*(t-a) + j*(t-a) := by
    rw [add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hj, ← Nat.mul_add, Nat.add_sub_of_le ht.le]
  omega

/-- One finite sum per transverse deficit (a+1) and first-axis deficit j.
The entries may count all patches or just some of the searches on that box.
The hypotheses record only the combinatorial multiplicity and mass bounds. -/
structure Transverse (N t : ℕ) where
  count : ℕ → ℕ
  mass : ℕ → ℕ → ℕ → ℚ
  multiplicity : ∀ a, count a ≤ a+1
  nonneg : ∀ a j i, i < count a → 0 ≤ mass a j i
  bound : ∀ a j i, a < t-1 → j < N → i < count a →
    let δ := N*t-(N-j)*(t-(a+1))
    mass a j i ≤ (1/2:ℚ)^δ ∨ ∃ p : ℕ, p ≤ δ+1 ∧ mass a j i ≤ 2^p / 3^δ

namespace Transverse
variable {N t : ℕ}

def total (s : Transverse N t) : ℚ :=
  ∑ a ∈ range (t-1), ∑ j ∈ range N, ∑ i ∈ range (s.count a), s.mass a j i

theorem row (s : Transverse N 1) : total s = 0 := by simp [total]

theorem nonnegative (s : Transverse N t) : 0 ≤ total s :=
  sum_nonneg fun a _ => sum_nonneg fun j _ =>
    sum_nonneg fun i hi => s.nonneg a j i (mem_range.mp hi)

theorem upper (s : Transverse N t) (hN : 2 ≤ N) : total s < 20*beta^N := by
  apply lt_of_le_of_lt _ (transverse_sum hN (t-1))
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro j hj
  rw [mem_range] at ha hj
  let δ := N*t-(N-j)*(t-(a+1))
  have hd : N*(a+1)+j ≤ δ := delta_lower (by omega) hj.le
  have ub : ∀ i ∈ range (s.count a), s.mass a j i ≤ 2*beta^(N*(a+1)+j) := by
    intro i hi
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one betaPos.le betaLt.le hd) (by norm_num))
    rcases s.bound a j i ha hj (mem_range.mp hi) with h | ⟨p,hp,h⟩
    · exact h.trans (patch_box _)
    · exact h.trans (search_box hp)
  apply le_trans (sum_le_card_nsmul _ _ _ ub)
  rw [card_range, nsmul_eq_mul]
  have hc : (s.count a : ℚ) ≤ (a:ℚ)+1 := by exact_mod_cast s.multiplicity a
  calc
    _ ≤ ((a:ℚ)+1)*(2*beta^(N*(a+1)+j)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (pow_nonneg betaPos.le _))
    _ = _ := by ring

end Transverse

end Grid.Estimates
