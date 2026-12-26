import Grid.EstimatesFaces
import Grid.EstimatesStrips

/-!
# Appendix C.3 and Corollary 13

The finite error inequalities here use explicit constants depending only
on the dimension. Counts use the normalization from EstimatesUniform.
-/

namespace Grid.Estimates
open Finset

def errPartial (d : ℕ) : ℚ := 4*(d:ℚ)^2 + tailConstant d
def pBound (d : ℕ) : ℚ := 2*d + errPartial d
def rBound (d : ℕ) : ℚ := d + pBound d
def gBound (d : ℕ) : ℚ := 4*(d:ℚ)^2+d
def errG (d : ℕ) : ℚ := gBound d + rBound d
def errP (d : ℕ) : ℚ := 2*pBound d*rBound d + errPartial d

/-- First two inclusion-exclusion bounds, valid for weighted supports as
well as uniform labelled samples. -/
structure EventBounds (m E : ℕ) (z S U : ℚ) : Prop where
  positive : 0 ≤ U
  bounds : 0 ≤ z → z ≤ 1 → 0 ≤ S-U ∧ S-U ≤ (m:ℚ)^2*z^E

theorem Events.asBounds {m E : ℕ} {z S U : ℚ} (e : Events m E z S U) :
    EventBounds m E z S U where
  positive := by rw [← e.total]; exact div_nonneg (Nat.cast_nonneg _) e.pos.le
  bounds := e.bounds

/-- Inputs of the first correction argument. The two event families list
lower faces missing any occupied colour and all faces missing black.
The array tail uses zero on inadmissible deficits and on deficits 0 and 1. -/
structure FaceData {d : ℕ} (N t : ℕ) (f : Fin d → ℕ) (c : Counts) (gx : ℚ) where
  longest : 2 ≤ N
  width : d ≤ t
  faces : ∀ i, t ≤ f i
  oneFace : ∃ i, f i = t
  lower : EventBounds d (exponent N t) (1/3) (faceSum f (1/3)) (1-c.a)
  black : EventBounds (2*d) (exponent N t) beta (2*faceSum f beta) (1-gx)
  upperFree : 0 ≤ c.g-gx ∧ c.g-gx ≤ d * mu t
  single : Fin d → ℚ
  remove : ∀ i, Shortening d (exponent N t) (1/3) ((1/3:ℚ)^(f i)) (single i)
  tail : (Fin d → ℕ) → ℚ
  mass : ∀ k ∈ Fintype.piFinset (fun _ : Fin d => range N),
    0 ≤ tail k ∧ MultiMass t (exponent N t) k (tail k)
  partialCount : c.r-c.a = 2*(∑ i, single i) +
    ∑ k ∈ Fintype.piFinset (fun _ : Fin d => range N), tail k
  corner : 2/3 ≤ c.a
  classes : 0 ≤ c.g ∧ c.g ≤ c.a ∧ c.a ≤ c.r

variable {d N t : ℕ} {f : Fin d → ℕ} {c : Counts} {gx : ℚ}

theorem mu_exponent (hN : 2 ≤ N) (t : ℕ) :
    mu t * mu t ≤ mu (exponent N t) ∧ mu (exponent N t) ≤ mu t := by
  obtain ⟨hl,hu⟩ := exponent_range (t:=t) hN
  unfold mu
  rw [← pow_add, ← two_mul]
  exact ⟨pow_le_pow_of_le_one (by norm_num) (by norm_num) hu,
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)⟩

namespace FaceData

theorem aError (D : FaceData N t f c gx) :
    0 ≤ faceSum f (1/3) - (1-c.a) ∧
    faceSum f (1/3) - (1-c.a) ≤ (d:ℚ)^2*mu (exponent N t) :=
  D.lower.bounds (by norm_num) (by norm_num)

theorem partialError (D : FaceData N t f c gx) :
    |c.r-c.a-2*faceSum f (1/3)| ≤ errPartial d * mu (exponent N t) := by
  obtain ⟨h₁,h₂⟩ := shortening_sum (by norm_num : (0:ℚ) ≤ 1/3)
    (by norm_num) D.remove
  have h₃ := multi_tail D.width (exponent_range D.longest).2
    (x:=D.tail) (N:=N) (fun k hk => (D.mass k hk).2)
  have h₄ := sum_nonneg (s:=Fintype.piFinset (fun _ : Fin d => range N))
    (f:=D.tail) (fun k hk => (D.mass k hk).1)
  unfold errPartial mu
  have h₅ : 0 ≤ (d:ℚ)^2*(1/3:ℚ)^(exponent N t) := by positivity
  rw [D.partialCount,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

theorem partialBound (D : FaceData N t f c gx) : c.r-c.a ≤ pBound d * mu t := by
  have hm := (mu_exponent D.longest t).2
  have hb : 0 ≤ errPartial d := by unfold errPartial tailConstant; positivity
  have hu := (faceSum_range D.faces D.oneFace (by norm_num : (0:ℚ) ≤ 1/3)
    (by norm_num)).2
  change faceSum f (1/3) ≤ (d:ℚ)*mu t at hu
  unfold pBound
  linarith only [hu,(abs_le.mp D.partialError).2, mul_le_mul_of_nonneg_left hm hb]

theorem denBound (D : FaceData N t f c gx) {y : ℚ} (h : c.a ≤ y) (h' : y ≤ c.r) :
    |y-1| ≤ rBound d * mu t := by
  have hu := (faceSum_range D.faces D.oneFace (by norm_num : (0:ℚ) ≤ 1/3)
    (by norm_num)).2
  change faceSum f (1/3) ≤ (d:ℚ)*mu t at hu
  have ha := D.aError
  have hb := D.partialBound
  have hx : c.a ≤ 1 := sub_nonneg.mp D.lower.positive
  have hw : 0 ≤ (d:ℚ)*mu t := by unfold mu; positivity
  have hz : 0 ≤ pBound d*mu t := by unfold pBound errPartial tailConstant mu; positivity
  rw [abs_le,rBound]
  constructor <;> linarith only [ha.1,hb,hu,h,h',hx,hw,hz]

theorem gError (D : FaceData N t f c gx) :
    |1-c.g-2*faceSum f beta| ≤ gBound d * rho (exponent N t) := by
  obtain ⟨h₁,h₂⟩ := D.black.bounds betaPos.le betaLt.le
  push_cast at h₂
  have h₃ : (d:ℚ)*mu t ≤ d*beta^(exponent N t) :=
    mul_le_mul_of_nonneg_left miss_binary (by positivity)
  have h₄ : 0 ≤ d*beta^(exponent N t) := by
    have := betaPos
    positivity
  rw [abs_le,gBound,rho]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,D.upperFree.1,D.upperFree.2]

end FaceData

/-- Replacing the ternary normalization by y. The multiplier g/y lies
in [0,1] and hence the change costs at most |y−1|. -/
theorem normalization {g y : ℚ} (hg : 0 ≤ g) (hy : 0 < y) (h : g ≤ y) :
    |g-g/y| ≤ |y-1| := by
  have hh : g-g/y = (g/y)*(y-1) := by rw [mul_sub, div_mul_cancel₀ g hy.ne',mul_one]
  rw [hh,abs_mul,abs_of_nonneg (div_nonneg hg hy.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hy).mpr h)

/-- First formula of Corollary 13, uniformly for the entire interval a ≤ y ≤ r. -/
theorem first_correction (D : FaceData N t f c gx) {y : ℚ} (ha : c.a ≤ y)
    (hr : y ≤ c.r) : |1-c.g/y-2*faceSum f beta| ≤ errG d * rho (exponent N t) := by
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) (D.corner.trans ha)
  have h := normalization D.classes.1 hy (D.classes.2.1.trans ha)
  have hp : 0 ≤ rBound d := by unfold rBound pBound errPartial tailConstant; positivity
  have h' := (h.trans (D.denBound ha hr)).trans
    (mul_le_mul_of_nonneg_left (show mu t ≤ rho (exponent N t) from miss_binary) hp)
  rw [errG,add_mul,add_comm]
  apply le_trans _ (add_le_add h' D.gError)
  rw [show (1:ℚ)-c.g/y-2*faceSum f beta =
      c.g-c.g/y + (1-c.g-2*faceSum f beta) by ring]
  exact abs_add _ _

/-- Second formula of Corollary 13. Both factors in the correction for
the denominator are of order 3⁻ᵗ, giving order 3⁻²ᵗ. -/
theorem partial_correction (D : FaceData N t f c gx) :
    |(c.r-c.a)/c.r - 2*faceSum f (1/3)| ≤ errP d * mu (exponent N t) := by
  have hc := D.corner.trans D.classes.2.2
  have hp : 0 < c.r := by linarith only [hc]
  have hx : 0 ≤ c.r-c.a := sub_nonneg.mpr D.classes.2.2
  have hy : (c.r-c.a)/c.r ≤ 2*pBound d * mu t := by
    rw [div_le_iff hp]
    have hw := D.partialBound
    nlinarith only [hc,hw,hx]
  apply le_trans (abs_sub_le _ (c.r-c.a) _)
  rw [errP,add_mul]
  apply add_le_add _ D.partialError
  rw [abs_sub_comm, show c.r-c.a-(c.r-c.a)/c.r =
    ((c.r-c.a)/c.r)*(c.r-1) by rw [mul_sub,div_mul_cancel₀ _ hp.ne',mul_one],
    abs_mul,abs_of_nonneg (div_nonneg hx hp.le)]
  apply le_trans (mul_le_mul hy (D.denBound D.classes.2.2 le_rfl) (abs_nonneg _)
      ((div_nonneg hx hp.le).trans hy))
  have hr : 0 ≤ 2*pBound d*rBound d := by
    unfold rBound pBound errPartial tailConstant
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (mu_exponent D.longest t).1 hr)
  exact le_of_eq (by ring)

end Grid.Estimates
