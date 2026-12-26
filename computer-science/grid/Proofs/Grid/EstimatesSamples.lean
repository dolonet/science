import Grid.EstimatesCorrections

/-!
# Corollary 14. Quantitative bounds for the three masses in fixed dimension

The two restrictions have a common numerator. Its lower estimate uses
the sum of single-layer contributions restricted to the non-unit axes.
-/

namespace Grid.Estimates
open Finset

def samplesK (d : ℕ) : ℚ := (d:ℚ)^2 + errPartial d + rBound d + 4*(d:ℚ)^2 + 3*d + 1
theorem samplesK_pos (d : ℕ) : 0 < samplesK d := by
  unfold samplesK errPartial rBound pBound errPartial tailConstant
  positivity

variable {d N t : ℕ} {f : Fin d → ℕ} {c : Counts} {gx : ℚ}

theorem mu_volume (h : 2 ≤ N) (t : ℕ) : mu (N*t) ≤ mu (exponent N t) :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num)
    ((exponent_range h).2.trans (Nat.mul_le_mul_right _ h))

theorem face_scale {z : ℚ} (hz : 0 ≤ z) (hz' : z ≤ beta)
    (D : FaceData N t f c gx) : z^(exponent N t) ≤ rho (t/2)*faceSum f z := by
  apply le_trans (pow_le_pow_of_le_one hz (hz'.trans betaLt.le) (exponent_range D.longest).1)
  rw [pow_add,mul_comm]
  exact mul_le_mul (pow_le_pow_left hz hz' _) (faceSum_range D.faces D.oneFace hz
    (hz'.trans betaLt.le)).1 (pow_nonneg hz _) (pow_nonneg betaPos.le _)

/-- Fixed-dimension specialization of the last mass in Corollary 14. -/
theorem many_placements (D : FaceData N t f c gx) :
    |c.r-1+mu (N*t)-faceSum f (1/3)| ≤
      samplesK d * (rho (t/2)*faceSum f (1/3)) := by
  have he := @face_scale _ _ _ _ _ _ (1/3) (by norm_num) (by norm_num [beta]) D
  have hk : (d:ℚ)^2+errPartial d+1 ≤ samplesK d := by
    have hu : 0 ≤ rBound d := by unfold rBound pBound errPartial tailConstant; positivity
    unfold samplesK
    nlinarith only [hu,Nat.cast_nonneg (α:=ℚ) d]
  apply le_trans _ (mul_le_mul hk he (pow_nonneg (by norm_num) _) (samplesK_pos d).le)
  have h₁ := D.aError
  have h₂ := abs_le.mp D.partialError
  have h₃ := mu_volume D.longest t
  have h₄ : 0 ≤ mu (N*t) := by unfold mu; positivity
  have h₅ : 0 ≤ (d:ℚ)^2 * mu (exponent N t) := by unfold mu; positivity
  change _ ≤ _ * mu (exponent N t)
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,h₅]

theorem movable (D : FaceData N t f c gx) :
    |c.r-gx-mu (N*t)-2*faceSum f beta| ≤
      samplesK d * (rho (t/2)*(2*faceSum f beta)) := by
  have he := face_scale betaPos.le le_rfl D
  have h₁ := (samplesK_pos d).le
  have hr : 0 ≤ rBound d := by unfold rBound pBound errPartial tailConstant; positivity
  have hx : 0 ≤ errPartial d := by unfold errPartial tailConstant; positivity
  have hk : rBound d + 4*(d:ℚ)^2 + 1 ≤ 2*samplesK d := by
    unfold samplesK
    nlinarith only [hr,hx,Nat.cast_nonneg (α:=ℚ) d]
  rw [show samplesK d*(rho (t/2)*(2*faceSum f beta)) =
          2*samplesK d*(rho (t/2)*faceSum f beta) by ring]
  apply le_trans _ (mul_le_mul hk he (pow_nonneg betaPos.le _) (by positivity))
  obtain ⟨hl,hu⟩ := D.black.bounds betaPos.le betaLt.le
  push_cast at hu
  have hden := abs_le.mp ((D.denBound D.classes.2.2 le_rfl).trans
    (mul_le_mul_of_nonneg_left (show mu t ≤ beta^(exponent N t) from miss_binary) hr))
  have hμ : mu (N*t) ≤ beta^(exponent N t) :=
    (mu_volume D.longest t).trans (((mu_exponent D.longest t).2).trans miss_binary)
  have hv : 0 ≤ mu (N*t) := by unfold mu; positivity
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hden.1,hden.2,hμ,hv]

/-- Shortened faces. The parameter omitted is the sum of terms for the
unit axes. Each of those terms is exactly 3^(-Nt). -/
structure ShortFaces (N t : ℕ) (f : Fin d → ℕ) (c : Counts) (gx : ℚ) where
  omitted : ℚ
  unitAxes : 0 ≤ omitted ∧ omitted ≤ d * mu (N*t)
  shortened : (1-2*d*rho (t/2))*(faceSum f (1/3)-omitted) ≤ c.g-gx
  include : c.g-gx ≤ c.r-1+mu (N*t)

theorem numerator (D : FaceData N t f c gx) (L : ShortFaces N t f c gx) :
    |c.g-gx-faceSum f (1/3)| ≤ samplesK d * (rho (t/2)*faceSum f (1/3)) := by
  obtain ⟨hl,hu⟩ := L.unitAxes
  have hb : 0 ≤ rho (t/2) := pow_nonneg betaPos.le _
  have hx : 0 ≤ mu (N*t) := by unfold mu; positivity
  have he : mu (N*t) ≤ rho (t/2)*faceSum f (1/3) := (mu_volume D.longest t).trans
    (face_scale (by norm_num : (0:ℚ) ≤ 1/3) (by norm_num [beta]) D)
  have he' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) d)
  have hdo : 0 ≤ (d:ℚ)*rho (t/2)*L.omitted := by positivity
  have hk : 3*(d:ℚ) ≤ samplesK d := by
    unfold samplesK rBound pBound errPartial tailConstant
    have : 0 ≤ (d:ℚ)^2 + (4*(d:ℚ)^2 + (2:ℚ)^(7^d)*9^d) +
        (d+(2*d+(4*d^2+(2:ℚ)^(7^d)*9^d))) + 4*d^2 := by positivity
    linarith only [this]
  have hupper := (abs_le.mp (many_placements D)).2
  rw [abs_le]
  constructor
  · have hh := mul_le_mul_of_nonneg_right hk (hx.trans he)
    linarith only [hh,hu,he',L.shortened,hdo]
  · linarith only [hupper,L.include]

end Grid.Estimates
