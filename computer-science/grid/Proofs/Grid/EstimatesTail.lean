import Grid.EstimatesTransverse

/-!
# Appendix C.3. Face exponents and the contribution from multiple deletions

Use natural exponents. The integer 2t − ⌊t/N⌋ is the ceiling of the paper's
real exponent. We split at max kᵢ = 6 instead of Σ kᵢ = 6d. The geometric
majorant then factors into a product of d elementary sums.
-/

namespace Grid.Estimates
open Finset
def exponent (N t : ℕ) := 2*t - t/N

theorem exponent_range {N t : ℕ} (h : 2 ≤ N) :
    t+t/2 ≤ exponent N t ∧ exponent N t ≤ 2*t := by
  have hx : t/N ≤ t/2 := Nat.div_le_div_left h (by decide)
  unfold exponent
  exact ⟨le_trans (show t+t/2 ≤ 2*t-t/2 by omega) (Nat.sub_le_sub_left hx _), Nat.sub_le _ _⟩

/-- Two distinct axes have lengths u+1, v+1. m is the product of the
other lengths. The union of the two faces has (u+v+1)m cells. -/
theorem intersecting_faces {N t u v m : ℕ}
    (hu : u+1 ≤ N) (hv : v+1 ≤ N) (hvol : N*t=(u+1)*(v+1)*m) :
    exponent N t ≤ (u+v+1)*m := by
  have hn : 0 < N := by omega
  have h₁ := Nat.mul_le_mul_right (N*v) hu
  have h₂ := Nat.mul_le_mul_right ((u+1)*(N-1)) hv
  have h : 2*N*((u+1)*(v+1)) ≤ N*N*(u+v+1)+(u+1)*(v+1) := by
    obtain ⟨N',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel] at *
    nlinarith only [h₁,h₂]
  have h' : (2*t)*N ≤ ((u+v+1)*m)*N + t := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = 2*N*(N*t) := by ring
      _ = 2*N*((u+1)*(v+1))*m := by rw [hvol]; ring
      _ ≤ (N*N*(u+v+1)+(u+1)*(v+1))*m := Nat.mul_le_mul_right _ h
      _ = N*(((u+v+1)*m)*N+t) := by rw [add_mul, mul_add N (_*N) t, hvol]; ring
  apply Nat.sub_le_iff_le_add.mpr
  rw [add_comm, ← Nat.sub_le_iff_le_add, Nat.le_div_iff_mul_le hn,
      Nat.mul_sub_right_distrib]
  omega

theorem opposite_faces {N t f : ℕ} (hf : t ≤ f) : exponent N t ≤ 2*f := by
  unfold exponent
  exact le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left 2 hf)

theorem miss_binary {N t : ℕ} :
    (1/3:ℚ)^t ≤ beta ^ exponent N t := by
  calc
    _ ≤ (beta^2)^t := pow_le_pow_left (by norm_num) (by norm_num [beta]) t
    _ = beta^(2*t) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one betaPos.le betaLt.le (Nat.sub_le _ _)

def excess {d : ℕ} (k : Fin d → ℕ) : ℕ := ∑ i, (k i - 6)

theorem excess_zero {d : ℕ} {k : Fin d → ℕ} (hk : ∀ i, k i ≤ 6) : excess k = 0 :=
  sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hk i)

theorem excess_bound {d t δ : ℕ} {k : Fin d → ℕ} (ht : d ≤ t)
    (hδ : ∀ i, k i * t ≤ δ) (hk : ¬ ∀ i, k i ≤ 6) : 6*t + excess k ≤ δ := by
  push_neg at hk
  obtain ⟨i,hi⟩ := hk
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ k ⟨i,mem_univ i⟩
  have hj' := hj i (mem_univ i)
  have he : excess k ≤ d*(k j-6) := by
    have hu := sum_le_card_nsmul univ (fun i => k i-6) (k j-6)
      (fun i hi => Nat.sub_le_sub_right (hj i hi) 6)
    simpa [excess] using hu
  apply le_trans _ (hδ j)
  calc
    _ ≤ 6*t + d*(k j-6) := Nat.add_le_add_left he _
    _ ≤ 6*t + t*(k j-6) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    _ = k j*t := by rw [mul_comm t, ← add_mul, Nat.add_sub_of_le (by omega)]

def weight (k : ℕ) : ℚ := beta^(k-6)

theorem weight_sum (N : ℕ) : (∑ k ∈ range N, weight k) ≤ 9 := by
  have hs : (∑ k ∈ range 6, weight k) = 6 := by
    calc
      _ = ∑ _k ∈ range 6, (1:ℚ) := by
        apply sum_congr rfl
        intro k hk
        simp [weight, Nat.sub_eq_zero_of_le (mem_range.mp hk).le]
      _ = 6 := by simp
  calc
    _ ≤ ∑ k ∈ range (6+N), weight k :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => pow_nonneg betaPos.le _
    _ ≤ 9 := by
      rw [sum_range_add, hs]
      simp only [weight,Nat.add_sub_cancel_left]
      linarith only [layers_le N]

theorem weight_product (d N : ℕ) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin d => range N), beta^(excess k)) ≤ 9^d := by
  have h := pow_le_pow_left
    (sum_nonneg (fun k (_ : k ∈ range N) => show 0 ≤ weight k from pow_nonneg betaPos.le _))
    (weight_sum N) d
  rw [Finset.sum_pow'] at h
  simp only [weight, prod_pow_eq_pow_sum] at h
  exact h

def tailConstant (d : ℕ) : ℚ := (2:ℚ)^(7^d)*9^d

/-- The probability mass for a box is zero at total deficits 0 and 1
in this tail. For the other boxes the two estimates come from the number
of shift sets and the per-box majorant in C.1, respectively. -/
def MultiMass {d : ℕ} (t E : ℕ) (k : Fin d → ℕ) (x : ℚ) : Prop :=
  x = 0 ∨ ∃ δ : ℕ, E ≤ δ ∧ (∀ i, k i*t ≤ δ) ∧
    x ≤ 2^(∏ i, (k i+1)) * (1/3:ℚ)^δ ∧ x ≤ 2*beta^δ

theorem multi_box {d t E : ℕ} {k : Fin d → ℕ} {x : ℚ}
    (ht : d ≤ t) (hE : E ≤ 2*t) (hx : MultiMass t E k x) :
    x ≤ 2^(7^d)*(1/3:ℚ)^E * beta^(excess k) := by
  have hb := betaPos
  rcases hx with rfl | ⟨δ,hδ,hl,ha,hb'⟩
  · positivity
  by_cases hk : ∀ i, k i ≤ 6
  · rw [excess_zero hk,pow_zero,mul_one]
    have hp : (∏ i, (k i+1)) ≤ 7^d := by
      have hh := prod_le_prod (s:=univ) (f:=fun i => k i+1) (g:=fun _ => 7)
        (fun _ _ => Nat.zero_le _) (fun i _ => by change k i + 1 ≤ 7; have := hk i; omega)
      simpa using hh
    exact ha.trans (mul_le_mul (pow_le_pow_right (by norm_num) hp)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ) (by positivity) (by positivity))
  · have hβ : beta^(6*t) ≤ (1/3:ℚ)^E := by
      calc
        _ = (beta^6)^t := pow_mul _ _ _
        _ ≤ ((1/3:ℚ)^2)^t := pow_le_pow_left (by positivity) (by norm_num [beta]) _
        _ = (1/3:ℚ)^(2*t) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hE
    have h2 : (2:ℚ) ≤ 2^(7^d) := by
      simpa using pow_le_pow_right (by norm_num : (1:ℚ) ≤ 2)
        (show 1 ≤ 7^d from Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [mul_assoc]
    apply hb'.trans
    apply mul_le_mul h2 _ (by positivity) (by positivity)
    apply le_trans (pow_le_pow_of_le_one hb.le betaLt.le (excess_bound ht hl hk))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hβ (by positivity)

theorem multi_tail {d t N E : ℕ} {x : (Fin d → ℕ) → ℚ} (ht : d ≤ t) (hE : E ≤ 2*t)
    (hx : ∀ k ∈ Fintype.piFinset (fun _ : Fin d => range N), MultiMass t E k (x k)) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin d => range N), x k)
      ≤ tailConstant d*(1/3:ℚ)^E := by
  apply le_trans (sum_le_sum (fun k hk => multi_box ht hE (hx k hk)))
  rw [← mul_sum, tailConstant, mul_right_comm ((2:ℚ)^(7^d)) _ (∑ k ∈ _, _)]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (weight_product d N)
    (by positivity)) (by positivity)

end Grid.Estimates
