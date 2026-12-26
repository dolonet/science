import Grid.EstimatesUniform

/-!
# Section 6. Explicit error constants for the four strip proportions

The constants are independent of the width. The quotient bound is also
used to control changes of denominator in the first corrections.
-/

namespace Grid.Estimates

/-- Stable division when the denominator is at least 2/3 and the target
ratio belongs to [0,1]. -/
theorem quotient_bound {x y z a b ex ey : ℚ}
    (hy : 2/3 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) (hab : a = z*b)
    (hx : |x-a| ≤ ex) (hyb : |y-b| ≤ ey) :
    |x/y - z| ≤ (ex+ey)*(3/2) := by
  have yp : 0 < y := by linarith
  have he := (abs_nonneg _).trans hx
  have he' := (abs_nonneg _).trans hyb
  have h : |x-z*y| ≤ ex+ey := by
    rw [show x-z*y = x-a + z*(b-y) by rw [hab]; ring]
    apply (abs_add _ _).trans
    apply add_le_add hx
    rw [abs_mul, abs_of_nonneg hz, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz').trans hyb
  rw [div_sub' _ _ _ yp.ne', abs_div, abs_of_pos yp, div_le_iff yp]
  rw [mul_assoc]
  have hy2 : 1 ≤ (3/2)*y := by linarith
  simpa only [mul_comm y z] using h.trans (le_mul_of_one_le_right (add_nonneg he he') hy2)

def rMain (t : ℕ) : ℚ := (1-mu t)/(1-2*mu t)
def gMain (t : ℕ) : ℚ := (1-rho t)^2/(1-mu t)
def gamma (t : ℕ) : ℚ := (1-rho t)^2 * (1-2*mu t) / (1-mu t)^2
def ratioFull (t : ℕ) : ℚ := ((1-rho t)/(1-mu t))^2

theorem r_bounds {t : ℕ} (ht : 1 ≤ t) : 1 ≤ rMain t ∧ rMain t ≤ 2 := by
  obtain ⟨hm,hm'⟩ := muBounds ht
  have h : 0 < 1-2*mu t := by linarith
  rw [rMain, le_div_iff h, div_le_iff h]
  constructor <;> linarith

theorem g_bounds {t : ℕ} (ht : 1 ≤ t) : 0 ≤ gMain t ∧ gMain t ≤ 1-mu t := by
  obtain ⟨_,hm'⟩ := muBounds ht
  obtain ⟨hr,hr'⟩ := rhoBounds ht
  have h : 0 < 1-mu t := by linarith
  have hr1 := hr'.trans_lt betaLt
  rw [gMain, div_le_iff h, ← sq]
  exact ⟨div_nonneg (sq_nonneg _) h.le,
    pow_le_pow_left (by linarith) (by linarith) _⟩

theorem er_main {N t : ℕ} {c : Counts} {Ei Er : ℚ} (ht : 1 ≤ t)
    (h : Uniform N t c Ei Er) : |c.r - rMain t| ≤ 20*beta^N := by
  obtain ⟨hm,hm'⟩ := muBounds ht
  obtain ⟨hr,hr'⟩ := r_bounds ht
  have hp := pow_le_pow_left (show 0 ≤ 2*mu t by positivity)
    (show 2*mu t ≤ beta by unfold beta; linarith) N
  have hh : c.r = rMain t - rMain t * (2*mu t)^N + Er := by
    rw [h.searches, rMain, ← mul_div_right_comm, ← sub_div]
    ring
  have hp' := mul_le_mul hr' hp (by positivity) (by norm_num)
  have hl := mul_nonneg (by linarith : 0 ≤ rMain t) (pow_nonneg (by positivity : 0 ≤ 2*mu t) N)
  rw [hh, abs_le]
  constructor <;> linarith only [h.searchError.1,h.searchError.2,hp',hl,pow_nonneg betaPos.le N]

theorem ea_main {N t : ℕ} {c : Counts} {Ei Er : ℚ}
    (h : Uniform N t c Ei Er) : |c.a - (1-mu t)| ≤ beta^N := by
  have hp := pow_le_pow_left (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num [beta] : (1/3:ℚ) ≤ beta) N
  rw [abs_le]
  constructor <;> linarith only [h.full.1,h.full.2,hp,pow_nonneg betaPos.le N]

/-- Class v has binary normalization. Its proportion among the searches
on Nt cells also includes the factor (2/3)^(Nt). -/
def noBlack (N t : ℕ) (c : Counts) : ℚ := c.v*beta^(N*t)

structure Strips (N t : ℕ) (c : Counts) : Prop where
  partials : |(c.r-c.a)/c.r - 2*mu t| ≤ 32*beta^N
  white : |noBlack N t c/c.r| ≤ 2*beta^N
  unequal : |(c.a-c.g-noBlack N t c)/c.r - (1-2*mu t-gamma t)| ≤ 67*beta^N
  admitted : |c.g/c.r-gamma t| ≤ 33*beta^N
  admittedFull : |c.g/c.a-ratioFull t| ≤ 5*beta^N

theorem strips {N t : ℕ} {c : Counts} {Ei Er : ℚ}
    (ht : 1 ≤ t) (h : Uniform N t c Ei Er)
    (ha : 2/3 ≤ c.a) (hr : c.a ≤ c.r) (hv : 0 ≤ c.v) : Strips N t c := by
  obtain ⟨hm,hm'⟩ := muBounds ht
  obtain ⟨hg,hg'⟩ := g_bounds ht
  obtain ⟨hrm,_⟩ := r_bounds ht
  have hrt : 2/3 ≤ c.r := ha.trans hr
  have yr : 0 < c.r := by linarith
  have u : 0 < 1-mu t := by linarith
  have w : 0 < 1-2*mu t := by linarith
  have eb := pow_nonneg betaPos.le N
  have hga : gMain t = gamma t*rMain t := by
    unfold gMain gamma rMain
    field_simp [w.ne',u.ne']
    ring
  have hgf : gMain t = ratioFull t*(1-mu t) := by
    unfold gMain ratioFull
    field_simp [u.ne']
    ring
  have gp : 0 ≤ gamma t := nonneg_of_mul_nonneg_left (hga ▸ hg) (by linarith : 0 < rMain t)
  have gf : 0 ≤ ratioFull t := sq_nonneg _
  have g1 : gamma t ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < rMain t by linarith)
    rw [← hga, one_mul]
    linarith
  have f1 : ratioFull t ≤ 1 := by
    apply le_of_mul_le_mul_right _ u
    rw [← hgf, one_mul]
    exact hg'
  have p := quotient_bound hrt gp g1 hga h.represented (er_main ht h)
  have q := quotient_bound ha gf f1 hgf h.represented (ea_main h)
  have ar : 1-mu t = (1-2*mu t)*rMain t := by
    rw [rMain, mul_div_cancel₀ _ w.ne']
  have aa := quotient_bound hrt w.le (by linarith) ar (ea_main h) (er_main ht h)
  have hv1 : c.v ≤ 1 := by
    have := (lamBounds ht).1
    linarith only [this,h.figures.2]
  have v0 : 0 ≤ noBlack N t c := mul_nonneg hv (pow_nonneg betaPos.le _)
  have vv : noBlack N t c ≤ beta^N := by
    apply (mul_le_of_le_one_left (pow_nonneg betaPos.le _) hv1).trans
    apply pow_le_pow_of_le_one betaPos.le betaLt.le
    simpa using Nat.mul_le_mul_left N ht
  have vw : |noBlack N t c/c.r| ≤ 2*beta^N := by
    rw [abs_of_nonneg (div_nonneg v0 yr.le), div_le_iff yr]
    nlinarith only [vv, eb, hrt]
  constructor
  · rw [sub_div, div_self yr.ne', show (1:ℚ)-c.a/c.r-2*mu t =
        -(c.a/c.r-(1-2*mu t)) by ring, abs_neg]
    linarith only [aa,eb]
  · exact vw
  · rw [sub_div, sub_div, abs_le]
    constructor <;> linarith only [(abs_le.mp aa).1,(abs_le.mp aa).2,
      (abs_le.mp p).1,(abs_le.mp p).2,(abs_le.mp vw).1,(abs_le.mp vw).2,eb]
  · linarith only [p]
  · linarith only [q,eb]

theorem row_constants :
    2*mu 1 = 2/3 ∧ 1-2*mu 1-gamma 1 = 1/4 ∧ gamma 1 = 1/12 ∧ ratioFull 1 = 1/4 := by
  norm_num [mu,rho,beta,gamma,ratioFull]

theorem width_two :
    2*mu 2 = 2/9 ∧ 1-2*mu 2-gamma 2 = 91/192 := by
  norm_num [mu,rho,beta,gamma]

end Grid.Estimates
