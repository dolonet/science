import Grid.UniformLimitsTallCount
import Grid.Decay

/-! A common exponential rate in one quarter of the cross-section.
The rate is dictated by the large total-span range. -/
namespace Grid.Estimates
open Finset
def spanRate : ℚ := 2048/2187

theorem spanRate_pos : 0 < spanRate := by norm_num [spanRate]
theorem spanRate_lt : spanRate < 1 := by norm_num [spanRate]

theorem width_poly_rate (k : ℕ) (hk : 0 < k) (t : ℕ) {z : ℚ}
    (hz : 0 ≤ z) (hz₁ : z ≤ (3/4:ℚ)^k) :
    (t:ℚ)^k*z^(t/4) ≤ 260^k*spanRate^(t/4) := by
  let m := t/4
  have ht : (t:ℚ) ≤ 4*((m:ℚ)+1) := by
    exact_mod_cast (show t ≤ 4*(m+1) by dsimp [m]; omega)
  have he : ((m:ℚ)+1)*(3/4:ℚ)^m ≤ 65*(6/7:ℚ)^m := by
    have hu := Cube.poly_decay m
    have hv := pow_le_pow_left (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num : (3/4:ℚ) ≤ 6/7) m
    linarith only [hu,hv]
  have hbase : (6/7:ℚ)^k ≤ spanRate :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 6/7) (by norm_num) hk).trans
      (by norm_num [spanRate])
  change (t:ℚ)^k*z^m ≤ 260^k*spanRate^m
  calc
    _ ≤ (4*((m:ℚ)+1))^k*((3/4:ℚ)^k)^m :=
      mul_le_mul (pow_le_pow_left (by positivity) ht _) (pow_le_pow_left hz hz₁ _)
        (pow_nonneg hz _) (by positivity)
    _ = (4*(((m:ℚ)+1)*(3/4:ℚ)^m))^k := by
      rw [← pow_mul,mul_comm k m,pow_mul,← mul_pow]; ring
    _ ≤ (260*(6/7:ℚ)^m)^k := by
      apply pow_le_pow_left (by positivity)
      linarith only [he]
    _ ≤ _ := by
      rw [mul_pow,← pow_mul,mul_comm m k,pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left (pow_nonneg (by norm_num) _) hbase _) (by positivity)

theorem span_rate_limit {t : ℕ → ℕ} (ht : Grows t) {f : ℕ → ℚ} {q K : ℚ} (hK : 0 < K)
    (bound : ∀ j, |f j-q| ≤ K*spanRate^(t j/4)) : Converges f q := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hK) spanRate_lt
  obtain ⟨m,hm⟩ := ht (4*k)
  refine ⟨m,fun j hj => ?_⟩
  apply lt_of_le_of_lt (bound j)
  rw [mul_comm,← lt_div_iff hK]
  exact ((pow_le_pow_of_le_one spanRate_pos.le spanRate_lt.le
    (show k ≤ t j/4 by have := hm j hj; omega))).trans_lt hk

theorem equivalent_of_span_rate {t : ℕ → ℕ} (ht : Grows t) {f g : ℕ → ℚ} {K : ℚ}
    (hK : 0 < K) (hg : ∀ j, 0 < g j)
    (bound : ∀ j, |f j-g j| ≤ K*spanRate^(t j/4)*g j) :
    Equivalent f g := by
  apply span_rate_limit ht hK
  intro j
  rw [div_sub_one (hg j).ne',abs_div,abs_of_pos (hg j),div_le_iff (hg j)]
  exact bound j

theorem high_span_rate (t : ℕ) :
    4*beta^((11*t+3)/4) ≤ 108*spanRate^(t/4)*mu t := by
  let m := t/4
  have hm : 11*m ≤ (11*t+3)/4 := by dsimp [m]; omega
  have hμ : mu (4*m) ≤ 27*mu t := by
    have ht : t ≤ 4*m+3 := by dsimp [m]; omega
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num) ht
    rw [pow_add] at hh
    rw [show (1/3:ℚ)^3 = 1/27 by norm_num] at hh
    unfold mu
    linarith only [hh]
  calc
    _ ≤ 4*beta^(11*m) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one betaPos.le betaLt.le hm) (by norm_num)
    _ = 4*spanRate^m*mu (4*m) := by
      unfold mu
      rw [pow_mul beta,pow_mul (1/3:ℚ),show beta^11 = spanRate*(1/3:ℚ)^4 by norm_num [beta,spanRate],
        mul_pow]
      ring
    _ ≤ _ := by
      change _ ≤ 108*spanRate^m*mu t
      have hh := mul_le_mul_of_nonneg_left hμ
        (show 0 ≤ 4*spanRate^m from mul_nonneg (by norm_num) (pow_nonneg spanRate_pos.le _))
      convert hh using 1
      ring

end Grid.Estimates
