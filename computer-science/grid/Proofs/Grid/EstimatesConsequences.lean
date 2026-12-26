import Grid.EstimatesGrowing

/-!
# Appendix C.2. Growing cross-sections, including bounded longest sides

The sequence of rectangles may have a different dimension at every index.
The only asymptotic hypothesis is that its transverse area tends to infinity.
-/

namespace Grid.Estimates
open Finset

theorem poly_geometric (t : ℕ) :
    23*(t:ℚ)^2*rho t ≤ (23*81^2)*(27/32:ℚ)^t := by
  let z : ℚ := 8/9
  have hp : 0 < z := by norm_num [z]
  have hu : (t:ℚ)*z^t ≤ 81 := by
    have hs := single_le_sum (s:=range (t+1)) (f:=fun i : ℕ => ((i:ℚ)+1)*z^i)
      (fun i _ => by positivity) (show t ∈ range (t+1) by simp)
    have h := hs.trans (triangular_le hp.le (by norm_num [z]) _)
    have hz : (1:ℚ)/(1-z)^2 = 81 := by norm_num [z]
    rw [hz] at h
    dsimp only at h
    linarith only [h,pow_nonneg hp.le t]
  have he : beta = z^2*(27/32) := by norm_num [z,beta]
  calc
    _ = 23*((t:ℚ)*z^t)^2*(27/32:ℚ)^t := by
      rw [rho,he,mul_pow,← pow_mul,mul_comm 2 t,pow_mul,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left (by positivity) hu _) (by norm_num))
      (by positivity)

/-- If every side has length one then every face has one cell. -/
theorem long_of_area {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}
    (hn : ∀ i, 1 ≤ n i) (l : ι) (hl : ∀ i, n i ≤ n l)
    (ht : 2 ≤ area n l) : 2 ≤ (n l).toNat := by
  by_contra hf
  have hu : ∀ i, (n i).toNat = 1 := by
    intro i
    have := Int.toNat_le_toNat (hl i)
    have := toNat_pos (hn i)
    omega
  have : area n l = 1 := prod_eq_one (fun i _ => hu i)
  omega

variable {d : ℕ → ℕ} (n : ∀ k, Fin (d k) → ℤ) (l : ∀ k, Fin (d k))
    (hn : ∀ k i, 1 ≤ n k i) (hl : ∀ k i, n k i ≤ n k (l k))
    (ht : ∀ M : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, M ≤ area (n k) (l k))

theorem growing_one (f : Counts → ℚ) (hf : ∀ c b, Close c b → |f c - 1| ≤ b) :
    Converges (fun k => f (counts (n k))) 1 := by
  intro ε hε
  have hp : (0:ℚ) < 23*81^2 := by norm_num
  have hz : (27/32:ℚ) < 1 := by norm_num
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hp) hz
  obtain ⟨k₀,h₀⟩ := ht (max m 2)
  refine ⟨k₀,fun k hk => ?_⟩
  have ha := h₀ k hk
  have hN := long_of_area (n:=n k) (hn k) (l k) (hl k) (by omega)
  apply lt_of_le_of_lt (hf _ _ (close_rectangle (n:=n k) (hn k) (l k) (hl k) hN))
  apply lt_of_le_of_lt (poly_geometric _)
  rw [mul_comm,← lt_div_iff hp]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) hz.le (by omega)) hm

theorem growing_counts :
    Converges (fun k => (counts (n k)).v) 1 ∧
    Converges (fun k => (counts (n k)).i) 1 ∧
    Converges (fun k => (counts (n k)).a) 1 ∧
    Converges (fun k => (counts (n k)).r) 1 ∧
    Converges (fun k => (counts (n k)).g) 1 :=
  ⟨growing_one n l hn hl ht Counts.v (fun _ _ h => h.v),
   growing_one n l hn hl ht Counts.i (fun _ _ h => h.i),
   growing_one n l hn hl ht Counts.a (fun _ _ h => h.a),
   growing_one n l hn hl ht Counts.r (fun _ _ h => h.r),
   growing_one n l hn hl ht Counts.g (fun _ _ h => h.g)⟩

theorem representable_limit :
    Converges (fun k => (good (screen (n k))).card / ((searches (screen (n k))).card:ℚ)) 1 := by
  obtain ⟨_,_,_,hr,hg⟩ := growing_counts n l hn hl ht
  have h := quotient_limit hg hr
  simpa only [counts,div_div_div_cancel_right _ (by positivity : (3:ℚ)^volume (n _) ≠ 0)] using h

end Grid.Estimates
