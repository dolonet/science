import Grid.EstimatesSamples

/-!
# Limits of the section 6 ratios

The epsilon definitions quantify over all positive rational accuracies.
All sequences of finite counts and all reference quantities are rational.
-/
namespace Grid.Estimates

def Converges (f : ℕ → ℚ) (a : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ m : ℕ, ∀ n ≥ m, |f n-a| < ε

def Equivalent (f g : ℕ → ℚ) := Converges (fun n => f n/g n) 1

theorem geometric_limit {f : ℕ → ℚ} {a z K : ℚ} {n₀ : ℕ}
    (hK : 0 < K) (hz : 0 ≤ z) (hz' : z < 1)
    (h : ∀ n ≥ n₀, |f n-a| ≤ K*z^(n/2)) : Converges f a := by
  intro ε he
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos he hK) hz'
  refine ⟨max (2*m) n₀,fun n hn => ?_⟩
  apply lt_of_le_of_lt (h n (by omega))
  rw [mul_comm, ← lt_div_iff hK]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one hz hz'.le (by omega)) hm

theorem geometric_limit_full {f : ℕ → ℚ} {a z K : ℚ} {n₀ : ℕ}
    (hK : 0 < K) (hz : 0 ≤ z) (hz' : z < 1)
    (h : ∀ n ≥ n₀, |f n-a| ≤ K*z^n) : Converges f a :=
  geometric_limit hK hz hz' (n₀:=n₀) fun n hn =>
    (h n hn).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz hz'.le (by omega)) hK.le)

theorem rel_limit {f g : ℕ → ℚ} {K : ℚ} {n₀ : ℕ}
    (hK : 0 < K) (hg : ∀ n ≥ n₀, 0 < g n)
    (h : ∀ n ≥ n₀, |f n-g n| ≤ K*(rho (n/2)*g n)) : Equivalent f g := by
  apply geometric_limit hK betaPos.le betaLt (n₀:=n₀)
  intro n hn
  specialize hg n hn
  rw [div_sub_one hg.ne', abs_div, abs_of_pos hg, div_le_iff hg, mul_assoc]
  exact h n hn

theorem quotient_limit {f g : ℕ → ℚ} (hf : Converges f 1) (hg : Converges g 1) :
    Converges (fun n => f n / g n) 1 := by
  intro ε hε
  obtain ⟨m,hm⟩ := hf (ε/4) (by linarith)
  obtain ⟨k,hk⟩ := hg (min (1/2) (ε/4)) (by apply lt_min <;> linarith)
  refine ⟨max m k, fun n hn => ?_⟩
  specialize hm n (by omega)
  obtain ⟨hb,hk'⟩ := lt_min_iff.mp (hk n (by omega))
  have h : 1/2 < g n := by linarith only [(abs_lt.mp hb).1]
  have hp : 0 < g n := by linarith only [h]
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_lt_iff hp]
  have hu := abs_sub_le (f n) 1 (g n)
  rw [abs_sub_comm 1] at hu
  linarith only [hu, hm, hk', mul_lt_mul_of_pos_left h hε]

theorem quotient_equivalent {f g u v : ℕ → ℚ}
    (hf : Equivalent f u) (hg : Equivalent g v) :
    Equivalent (fun n => f n /g n) (fun n => u n /v n) := by
  unfold Equivalent
  have h := quotient_limit hf hg
  simp only [div_div_div_comm (f _) (g _) (u _) (v _)]
  exact h

theorem quotient_same {f g u : ℕ → ℚ}
    (hf : Equivalent f u) (hg : Equivalent g u) :
    Converges (fun n => f n/g n) 1 := by
  intro ε hε
  obtain ⟨m,hm⟩ := quotient_limit hf hg ε hε
  obtain ⟨k,hk⟩ := hf 1 (by norm_num)
  refine ⟨max m k, fun n hn => ?_⟩
  have hu : u n ≠ 0 := by
    intro he
    specialize hk n (by omega)
    simp [he] at hk
  specialize hm n (by omega)
  dsimp only at hm
  rwa [← div_div_div_comm, div_self hu, div_one] at hm

/-- Uniform in the width, even though only fixed-width limits are needed. -/
theorem strips_limit {t : ℕ} {c : ℕ → Counts} (h : ∀ n ≥ 2, Strips n t (c n)) :
    Converges (fun n => ((c n).r-(c n).a)/(c n).r) (2*mu t) ∧
    Converges (fun n => noBlack n t (c n)/(c n).r) 0 ∧
    Converges (fun n => ((c n).a-(c n).g-noBlack n t (c n))/(c n).r) (1-2*mu t-gamma t) ∧
    Converges (fun n => (c n).g/(c n).r) (gamma t) ∧
    Converges (fun n => (c n).g/(c n).a) (ratioFull t) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact geometric_limit_full (by norm_num : (0:ℚ) < 32) betaPos.le betaLt
      (n₀:=2) fun n hn => (h n hn).partials
  · apply geometric_limit_full (by norm_num : (0:ℚ) < 2) betaPos.le betaLt (n₀:=2)
    intro n hn
    rw [sub_zero]
    exact (h n hn).white
  · exact geometric_limit_full (by norm_num : (0:ℚ) < 67) betaPos.le betaLt
      (n₀:=2) fun n hn => (h n hn).unequal
  · exact geometric_limit_full (by norm_num : (0:ℚ) < 33) betaPos.le betaLt
      (n₀:=2) fun n hn => (h n hn).admitted
  · exact geometric_limit_full (by norm_num : (0:ℚ) < 5) betaPos.le betaLt
      (n₀:=2) fun n hn => (h n hn).admittedFull

/-- A family with fixed dimension and arbitrary side lengths indexed
by the cross-section. Finitely many missing widths can be ignored. -/
structure Family (d : ℕ) where
  start : ℕ
  longest : ℕ → ℕ
  faces : ℕ → Fin d → ℕ
  c : ℕ → Counts
  gx : ℕ → ℚ
  data : ∀ t ≥ start, FaceData (longest t) t (faces t) (c t) (gx t)
  short : ∀ t ≥ start, ShortFaces (longest t) t (faces t) (c t) (gx t)

namespace Family
variable {d : ℕ} (A : Family d)

def numerator (t : ℕ) := (A.c t).g-A.gx t
def movable (t : ℕ) := (A.c t).r-A.gx t-mu (A.longest t*t)
def many (t : ℕ) := (A.c t).r-1+mu (A.longest t*t)
def S (t : ℕ) := faceSum (A.faces t) (1/3)
def B (t : ℕ) := faceSum (A.faces t) beta

theorem S_pos {t : ℕ} (ht : A.start ≤ t) : 0 < A.S t :=
  lt_of_lt_of_le (pow_pos (by norm_num : (0:ℚ) < 1/3) _)
    (faceSum_range (A.data t ht).faces (A.data t ht).oneFace (by norm_num) (by norm_num)).1

theorem B_pos {t : ℕ} (ht : A.start ≤ t) : 0 < A.B t :=
  lt_of_lt_of_le (pow_pos betaPos _)
    (faceSum_range (A.data t ht).faces (A.data t ht).oneFace betaPos.le betaLt.le).1

theorem samples : Equivalent A.numerator A.S ∧
    Equivalent A.movable (fun t => 2*A.B t) ∧ Equivalent A.many A.S := by
  refine ⟨?_,?_,?_⟩
  · exact rel_limit (samplesK_pos d) (n₀:=A.start) (fun _ ht => A.S_pos ht)
      (fun t ht => Grid.Estimates.numerator (A.data t ht) (A.short t ht))
  · exact rel_limit (samplesK_pos d) (n₀:=A.start)
      (fun _ ht => mul_pos (by norm_num) (A.B_pos ht))
      (fun t ht => Grid.Estimates.movable (A.data t ht))
  · exact rel_limit (samplesK_pos d) (n₀:=A.start) (fun _ ht => A.S_pos ht)
      (fun t ht => many_placements (A.data t ht))

theorem conditional_equivalent :
    Equivalent (fun t => A.numerator t/A.movable t) (fun t => A.S t/(2*A.B t)) :=
  quotient_equivalent A.samples.1 A.samples.2.1

theorem many_limit : Converges (fun t => A.numerator t / A.many t) 1 :=
  quotient_same A.samples.1 A.samples.2.2

theorem movable_limit : Converges (fun t => A.numerator t / A.movable t) 0 := by
  intro ε hε
  obtain ⟨m,hm⟩ := A.conditional_equivalent 1 (by norm_num)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℚ) < 1)
  refine ⟨max A.start (max m k),fun t ht => ?_⟩
  have h0 : A.start ≤ t := by omega
  have hs := A.S_pos h0
  have hb := A.B_pos h0
  have hh : 0 < A.S t / (2*A.B t) := by positivity
  have he : A.S t ≤ lam t * A.B t := compare_faces (A.data t h0).faces
  obtain ⟨hl,hu⟩ := abs_lt.mp (hm t (by omega))
  dsimp only at hl hu
  have hh' : A.numerator t/A.movable t/(A.S t/(2*A.B t)) < 2 := by linarith only [hu]
  have hh'' : 0 < A.numerator t/A.movable t/(A.S t/(2*A.B t)) := by linarith only [hl]
  have hpos : 0 < A.numerator t/A.movable t :=
    (pos_of_mul_pos_left (show 0 < A.numerator t/A.movable t * (A.S t/(2*A.B t))⁻¹ by
      rwa [← div_eq_mul_inv]) (inv_nonneg.mpr hh.le))
  rw [sub_zero, abs_of_pos hpos]
  calc
    _ < 2*(A.S t/(2*A.B t)) := (div_lt_iff hh).mp hh'
    _ ≤ lam t := by rw [← mul_div_assoc,div_le_iff (by positivity)]; linarith only [he]
    _ < ε := lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show k ≤ t by omega)) hk

end Family
end Grid.Estimates
